// The program in LiteSVM (Agave's runtime): cargo run --release --manifest-path tests/Cargo.toml -- build/<name>.so
//
// Hand-picked cases from risk.rs's own tests, then a differential test: random positions run through the compiled
// program and through Hedgehog's Rust (`reference.rs`, copied from risk.rs), which must agree on every one.
mod reference;

use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

struct Env {
    svm: LiteSVM,
    program: Address,
    out: Address,
    payer: Keypair,
}

impl Env {
    /// Runs one instruction; `Some((words, compute units))` on success.
    fn run(&mut self, args: &[u64]) -> Option<([u64; 5], u64)> {
        let data: Vec<u8> = args.iter().flat_map(|w| w.to_le_bytes()).collect();
        let ix = Instruction { program_id: self.program, data, accounts: vec![AccountMeta::new(self.out, false)] };
        let tx = Transaction::new(&[&self.payer], Message::new(&[ix], Some(&self.payer.pubkey())), self.svm.latest_blockhash());
        let res = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        let meta = res.ok()?;
        let d = self.svm.get_account(&self.out).unwrap().data;
        let w = |i: usize| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap());
        Some(([w(0), w(1), w(2), w(3), w(4)], meta.compute_units_consumed))
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn main() {
    let so = std::env::args().nth(1).expect("usage: program-tests <program.so>");
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, &so).unwrap();
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let out = Address::new_unique();
    svm.set_account(out, Account { lamports: 1_000_000_000, data: vec![0; 40], owner: program, executable: false, rent_epoch: 0 })
        .unwrap();
    let mut env = Env { svm, program, out, payer };

    let mut pass = true;
    let mut check = |name: &str, c: bool| {
        println!("{} {name}", if c { "ok  " } else { "FAIL" });
        pass &= c;
    };
    let words = |r: Option<([u64; 5], u64)>| r.map(|(w, _)| w);

    // risk.rs: debt 100, maint 5%, haircut 2%, half sold for 52: liquidatable; bounty 2% of the 50 debt share.
    check("half sold for 52 of 100 debt: liquidated, bounty first",
        words(env.run(&[52_000_000, 50, 100, 100_000_000, 200, 500, 200, 0])) == Some([51_000_000, 1_000_000, 0, 0, 0]));
    check("half sold for 60: healthy, refused", env.run(&[60_000_000, 50, 100, 100_000_000, 200, 500, 200, 0]).is_none());
    check("nothing sold: refused", env.run(&[1, 0, 100, 100, 0, 0, 200, 0]).is_none());
    check("sold more than held: refused", env.run(&[1, 101, 100, 100, 0, 0, 200, 0]).is_none());
    check("no debt: refused", env.run(&[0, 50, 100, 0, 0, 0, 200, 0]).is_none());
    check("haircut over 100%: refused", env.run(&[1, 50, 100, 100, 10_001, 0, 200, 0]).is_none());
    check("last token sold short: insurance, then LPs",
        words(env.run(&[30_000_000, 100, 100, 100_000_000, 200, 500, 200, 25_000_000]))
            == Some([28_000_000, 2_000_000, 0, 25_000_000, 47_000_000]));
    check("settle above debt: owner keeps the rest", words(env.run(&[150, 100, 0])) == Some([100, 50, 0, 0, 0]));
    check("settle short: insurance then LPs", words(env.run(&[60, 100, 25])) == Some([60, 0, 25, 15, 0]));
    check("settle at zero: insurance covers all", words(env.run(&[0, 100, 500])) == Some([0, 0, 100, 0, 0]));
    check("wrong data length: refused", env.run(&[1, 2]).is_none());

    // Differential: realistic sizes (up to 10M USDC, 10^12 tokens), Hedgehog's config ranges, and some edges.
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let (mut agree, mut liquidated, mut bad_debt, mut refused) = (0u32, 0u32, 0u32, 0u32);
    let (mut cu_liq_max, mut cu_settle_max) = (0u64, 0u64);
    let n = 2_000;
    for i in 0..n {
        let total = 1 + rng.below(1_000_000_000_000);
        let sold = match rng.below(4) { 0 => total, 1 => 1 + rng.below(total), _ => 1 + rng.below(total).min(total / 2) };
        let debt = 1 + rng.below(10_000_000_000_000);
        let proceeds = match rng.below(3) { 0 => rng.below(debt), 1 => rng.below(2 * debt), _ => rng.below(10_000_000_000_000) };
        let haircut = rng.below(10_000);
        let maint = rng.below(5_000);
        let bounty = rng.below(1_000);
        let insurance = rng.below(2 * debt);
        let p = [proceeds, sold, total, debt, haircut, maint, bounty, insurance];
        let got = env.run(&p);
        let want = reference::liquidate(&p);
        match (&got, &want) {
            (Some((w, cu)), Some(r)) if w == r => {
                liquidated += 1;
                bad_debt += (w[3] + w[4] > 0) as u32;
                cu_liq_max = cu_liq_max.max(*cu);
                agree += 1;
            }
            (None, None) => {
                refused += 1;
                agree += 1;
            }
            _ => println!("FAIL liquidate #{i} {p:?}: program {got:?}, Rust {want:?}"),
        }
        let s = [rng.below(10_000_000_000_000), 1 + rng.below(10_000_000_000_000), rng.below(10_000_000_000_000)];
        let w = reference::settle_waterfall(s[0], s[1], s[2]);
        let got = env.run(&s);
        let want = [w.repay_from_proceeds, w.to_owner, w.from_insurance, w.socialized, 0];
        match got {
            Some((g, cu)) if g == want => {
                cu_settle_max = cu_settle_max.max(cu);
                agree += 1;
            }
            _ => println!("FAIL settle #{i} {s:?}: program {got:?}, Rust {want:?}"),
        }
    }
    check(&format!("differential: {agree}/{} agree with risk.rs ({liquidated} liquidated, {bad_debt} with bad debt, {refused} refused)", 2 * n),
        agree == 2 * n);
    println!("compute units: liquidate <= {cu_liq_max}, settle <= {cu_settle_max}");
    // Where the units go: the same liquidation with every product under 2^32 (lean-svm's one-instruction fast path)
    // and with products past 2^64 (its 128-bit path: a 64-step divide loop).
    let small = env.run(&[52_000, 50, 100, 100_000, 200, 500, 200, 0]).map(|(_, cu)| cu);
    let large = env.run(&[52_000_000_000, 500_000_000_000, 1_000_000_000_000, 100_000_000_000, 200, 500, 200, 0]).map(|(_, cu)| cu);
    println!("compute units: liquidate with small numbers {small:?}, with large numbers {large:?}");
    std::process::exit(if pass { 0 } else { 1 });
}
