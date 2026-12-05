# hedgehog-lean

[Hedgehog](https://hog.markets) is leverage on pm-AMM prediction markets on Solana. When a leveraged
position goes too far against its owner, a liquidator sells part of it and the proceeds are split between the
liquidator, the vault that lent, and the position. This repository is that split, and the settlement waterfall,
ported from Hedgehog's Rust (`risk.rs`) to Lean 4, proven, and compiled to sBPF with
[lean-solana-kit](https://github.com/MidTermDev/lean-solana-kit) and [lean-svm](https://github.com/aeyakovenko/lean-svm).

Everything is in [`Program.lean`](Program.lean).

## The promises

| In plain English | Theorem |
|---|---|
| The liquidator gets at most `bounty_bps` of the debt share being sold, and never more than the sale raised. | `bounty_bounded` |
| With Hedgehog's config (`bounty_bps < 1000`), that is under 10% of the debt. | `bounty_lt_tenth_of_debt` |
| Bounty, repayment and what stays with the position add up to exactly the proceeds. | `split_conserves` |
| After the bounty, everything goes to the debt before anything stays with the position. | `debt_before_position` |
| A liquidation never repays more than the debt. | `repay_le_debt` |
| Cash stays with the position only once the whole debt is repaid. | `leftover_only_when_repaid` |
| A position that would be healthy if sold in full can never be liquidated by a partial sale, on any curve whose average price falls with size. | `healthy_never_liquidated` |
| At settlement, proceeds go to the vault and the owner with nothing left over, and the debt is met exactly by proceeds, insurance and the LPs' write-off. | `waterfall_conserves` |
| The owner gets `max(proceeds − debt, 0)` and is never charged: a shortfall is met by insurance, then by the vault's LPs. | `owner_never_charged` |
| Insurance never pays more than its balance or the shortfall, and LPs absorb only what insurance could not. | `insurance_bounded` |
| The program's liquidation test is the Rust's `partial_sale_proves_unhealthy`, exactly. | `checkUnhealthy_ok` |
| The program's split is the Rust's `split_liquidation`, exactly: no wrap-around, no rounding but the Rust's. | `splitLiq_ok` |
| The program's waterfall is the Rust's `settle_waterfall`, exactly. | `waterfallW_eq` |
| A successful `liquidate` proved the position unhealthy and wrote exactly the Rust's numbers. | `liquidate_ok` |
| A successful `settle` wrote exactly the Rust's numbers. | `settle_ok` |

18 theorems, 0 `sorry`. Every theorem rests on Lean's three standard axioms only (`lsk prove` prints them).

## What is proven, and what is not

* **The source.** The theorems above are about the Lean program, checked by Lean's kernel on every build.
* **The bytes: tested, not proven yet.** `lsk prove`'s automatic bytecode prover (lean-solana-kit v0.1.1) does not
  finish on this program. It cannot yet follow a read of instruction data that comes after lean-svm's 128-bit
  divide, which `liquidate` does several times. A build with only the `settle` instruction is proven down to the
  bytes in 20 seconds. The deployed `liquidate` bytes are tested in LiteSVM and on devnet, not proven.
* **Inside the model.** Lean's theorems are about the program under lean-svm's model of the machine. Theorems
  about the program assume what they state: enough stack for lean-svm's 128-bit divide, and a result account that
  does not wrap past the end of memory.
* **Not Hedgehog itself.** Hedgehog's deployed program is Anchor/Rust and is not this one. This is its liquidation
  and settlement arithmetic, proven and run on its own; the token transfers, the pm-AMM sale and the account checks
  around it are not covered. Agreement with the Rust is tested, not proven: `tests/` runs 4,000 random positions
  through this program in LiteSVM and through `risk.rs` (copied unchanged into `tests/src/reference.rs`), and they
  agree on every one.
* **"You never lose more than you put in"** needs more than this math. The math proves the owner is never
  charged at settlement. That their loss is at most their margin also depends on how Hedgehog opens positions and
  holds their tokens, which is outside this repository.
* **Where it can differ from the Rust.** The Rust computes the liquidation test in 128 bits; this program refuses
  when a product does not fit in 64, which takes over ~1.8·10¹⁵ raw USDC (1.8 billion dollars). The Rust's own
  128-bit product can overflow too (and revert), further out.
* **The one assumption** of `healthy_never_liquidated`: selling more never raises the average price per token
  (`AvgPriceFalls`). Any concave sale curve through zero, the pm-AMM's included, has it.

## Run it

```sh
git clone https://github.com/MidTermDev/lean-solana-kit && export PATH="$PWD/lean-solana-kit/bin:$PATH"
lsk build     # checks every proof, compiles build/hedgehog_lean.so
lsk test      # LiteSVM: hand-picked cases and the differential test against risk.rs
lsk prove     # the axioms each theorem rests on; its bytecode step does not finish on this program yet
```

## The program

Account 0 is a 40-byte result account owned by the program. Instruction data is little-endian u64 words:

* 64 bytes, `liquidate`: `proceeds, sold, total, debt, haircut_bps, maint_bps, bounty_bps, insurance` →
  `repay, bounty, left, from_insurance, socialized`. Refused (error 1) unless the sale proves the position unhealthy.
* 24 bytes, `settle`: `proceeds, debt, insurance` → `repaid, to_owner, from_insurance, socialized, 0`.

On devnet: program [`6qmNQjUtUJXhr9sk3tF1MvphLtxsTRCr9dhipJQSexg1`](https://explorer.solana.com/address/6qmNQjUtUJXhr9sk3tF1MvphLtxsTRCr9dhipJQSexg1?cluster=devnet),
built from this repository (`build/hedgehog_lean.so`, sha256 `6ecb7142…24ed1d1`). `node scripts/devnet.mjs` runs it.

| | compute units |
|---|---|
| `liquidate`, numbers under 2³² (LiteSVM) | 203 |
| `liquidate`, last token sold with bad debt ([devnet](https://explorer.solana.com/tx/4AdDfU4jU6sFTYV2KrEGHT3FD9rgZVvmMLMRaqgDounP1LWF8w9SVe8Ti4bnrFZ4gDxnc1yHswvgcd3Yun8oJa1v?cluster=devnet)) | 255 |
| `liquidate`, large numbers: lean-svm's 128-bit divide ([devnet](https://explorer.solana.com/tx/5gYRtJLnWSzjUnVTWeC5XRmajwjFVdgzhXWN2jRhNZMxG2TE3PJY1sau8Tob48Zo79jqWdCtX2hZq9Xyn4k3Qjrs?cluster=devnet)) | 2,269 |
| `settle` ([devnet](https://explorer.solana.com/tx/272d9bDkjFboAEBJwr9vgy37rUkDKQcR7Qic4Kq4nL1Bq1BTXy6pWVZWWrSA8kSxj2NwMm4d3ZZtD2TxdiqkSn9C?cluster=devnet)) | 61 |

Educational and research code, not audited. Apache-2.0.
