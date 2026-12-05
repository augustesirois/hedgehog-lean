import Kit

/-!
# Hedgehog's liquidation math as an sBPF program

Hedgehog (leverage on pm-AMM prediction markets) liquidates by selling part of a position and splitting what the
sale raised. This program runs that math, ported from `risk.rs`, and writes the result to an account. It moves no
funds and calls no other program: it is the arithmetic core, on chain, with its proofs.

Accounts: 0 the result account (writable, owned by this program, 40 bytes: five little-endian u64 words).

Instruction data, all little-endian u64:
* 64 bytes, **liquidate**: `proceeds, sold, total, debt, haircut_bps, maint_bps, bounty_bps, insurance`.
  Refused unless the sale proves the position unhealthy. Writes `repay, bounty, left, from_insurance, socialized`
  (the last two are the bad-debt waterfall when the last token was sold and debt remains).
* 24 bytes, **settle**: `proceeds, debt, insurance`. Writes `repaid, to_owner, from_insurance, socialized, 0`.

Errors: `1` the sale does not prove the position unhealthy; `2` an input is out of range; lean-svm's
arithmetic-overflow error when a product does not fit in 64 bits (Hedgehog's Rust computes these in 128 bits, so
this program refuses where the Rust would not, but only past ~1.8·10¹⁵ raw USDC: 1.8 billion dollars).
-/

namespace Program

open LeanSVM Kit

/-! # Part 1. The math, as the Rust computes it

Each definition is a function of Hedgehog's `risk.rs` (copied unchanged in `tests/src/reference.rs`) transcribed
line by line into unbounded natural numbers, so nothing here can wrap. The theorems are the promises, stated about
these definitions. Part 3 proves the program computes exactly these values.

Units: USDC amounts are raw 6-decimal integers, ratios are basis points (`BPS = 10_000` is 100%).
-/

def BPS : Nat := 10000

/-- `split_liquidation`: the bounty comes first (bps of the debt share being liquidated, capped by the proceeds),
the rest repays debt, and only cash beyond the whole debt stays with the position. -/
def split (proceeds debt sold total bountyBps : Nat) : Nat × Nat × Nat :=
  let share := if total = 0 then debt else (debt * sold + total - 1) / total
  let bounty := min (share * bountyBps / BPS) proceeds
  let repay := min (proceeds - bounty) debt
  (repay, bounty, proceeds - bounty - repay)

/-- `partial_sale_proves_unhealthy`: selling `sold` of `total` tokens raised `proceeds`; even if the rest sold at
the same average price, the position would fail the maintenance check. -/
def provesUnhealthy (proceeds sold total debt haircutBps maintBps : Nat) : Bool :=
  if sold = 0 ∨ total < sold ∨ debt = 0 then false
  else decide (proceeds * total * (BPS - haircutBps) < debt * (BPS + maintBps) * sold)

/-- `health_bps`: `value·(1 − haircut)/debt`, saturating at `u64::MAX`. -/
def health (value debt haircutBps : Nat) : Nat :=
  if debt = 0 then 2 ^ 64 - 1 else min (value * (BPS - haircutBps) / debt) (2 ^ 64 - 1)

/-- `settle_waterfall`: who pays what when `proceeds` meet `debt`. Fields: repaid from proceeds, paid to the owner,
covered by insurance, written off against the vault's LPs. -/
def waterfall (proceeds debt insurance : Nat) : Nat × Nat × Nat × Nat :=
  if debt ≤ proceeds then (debt, proceeds - debt, 0, 0)
  else
    let shortfall := debt - proceeds
    let fromInsurance := min shortfall insurance
    (proceeds, 0, fromInsurance, shortfall - fromInsurance)

/-! ## The liquidation split -/

/-- Bounty, repayment and what stays with the position add up to exactly the proceeds. -/
theorem split_conserves (proceeds debt sold total bountyBps : Nat) :
    let (repay, bounty, left) := split proceeds debt sold total bountyBps
    repay + bounty + left = proceeds := by
  simp only [split]; omega

/-- The liquidator gets at most `bountyBps` of the debt share being sold (rounded up), and never more than the
sale raised. -/
theorem bounty_bounded (proceeds debt sold total bountyBps : Nat) (ht : 0 < total) :
    let (_, bounty, _) := split proceeds debt sold total bountyBps
    bounty ≤ proceeds ∧ bounty ≤ (debt * sold + total - 1) / total * bountyBps / BPS := by
  simp only [split, Nat.pos_iff_ne_zero.mp ht, ite_false]; omega

/-- The debt share is never more than the whole debt, so with `bountyBps < 1000` (Hedgehog's config bound) the
liquidator gets under 10% of the debt. -/
theorem bounty_lt_tenth_of_debt (proceeds debt sold total bountyBps : Nat) (hs : sold ≤ total) (ht : 0 < total)
    (hb : bountyBps < 1000) (hd : 0 < debt) :
    let (_, bounty, _) := split proceeds debt sold total bountyBps
    bounty * 10 < debt := by
  simp only [split, Nat.pos_iff_ne_zero.mp ht, ite_false]
  have hsh : (debt * sold + total - 1) / total ≤ debt := by
    have hlt : (debt * sold + total - 1) / total < debt + 1 := by
      apply (Nat.div_lt_iff_lt_mul ht).mpr
      have := Nat.mul_le_mul_left debt hs
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have h1 : (debt * sold + total - 1) / total * bountyBps ≤ debt * bountyBps := Nat.mul_le_mul_right _ hsh
  have h2 : (debt * sold + total - 1) / total * bountyBps / BPS * BPS ≤ debt * bountyBps :=
    Nat.le_trans (Nat.div_mul_le_self _ _) h1
  have h3 : debt * bountyBps < debt * 1000 := Nat.mul_lt_mul_of_pos_left hb hd
  simp only [BPS] at h2 ⊢
  omega

/-- A liquidation never repays more than the debt. -/
theorem repay_le_debt (proceeds debt sold total bountyBps : Nat) :
    (split proceeds debt sold total bountyBps).1 ≤ debt := by
  simp only [split]; omega

/-- Cash stays with the position only once the whole debt is repaid. -/
theorem leftover_only_when_repaid (proceeds debt sold total bountyBps : Nat) :
    let (repay, _, left) := split proceeds debt sold total bountyBps
    0 < left → repay = debt := by
  simp only [split]; omega

/-- After the bounty, everything goes to the debt before anything stays with the position. -/
theorem debt_before_position (proceeds debt sold total bountyBps : Nat) :
    let (repay, bounty, _) := split proceeds debt sold total bountyBps
    repay = min (proceeds - bounty) debt := by
  simp only [split]

/-! ## Only unhealthy positions are liquidated

`AvgPriceFalls f`: selling more never raises the average price per token (`f q` is what selling `q` tokens raises).
Any concave sale curve through `(0, 0)`, the pm-AMM's included, has this property; it is the one assumption. -/

def AvgPriceFalls (f : Nat → Nat) : Prop := ∀ a b, a ≤ b → f b * a ≤ f a * b

/-- A position that is healthy if sold in full (`health ≥ 100% + maint`) can never be liquidated by a partial
sale on a curve whose average price falls with size. -/
theorem healthy_never_liquidated (f : Nat → Nat) (hf : AvgPriceFalls f)
    (total sold debt haircutBps maintBps : Nat) (hs : sold ≤ total)
    (healthy : BPS + maintBps ≤ health (f total) debt haircutBps) :
    provesUnhealthy (f sold) sold total debt haircutBps maintBps = false := by
  unfold provesUnhealthy
  by_cases hz : sold = 0 ∨ total < sold ∨ debt = 0
  · simp [hz]
  · simp only [hz, ite_false, decide_eq_false_iff_not, Nat.not_lt]
    have hd : debt ≠ 0 := by omega
    simp only [health, hd, ite_false] at healthy
    have hq : BPS + maintBps ≤ f total * (BPS - haircutBps) / debt := Nat.le_trans healthy (Nat.min_le_left _ _)
    have hv : (BPS + maintBps) * debt ≤ f total * (BPS - haircutBps) :=
      (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mp hq
    have havg := hf sold total hs
    calc debt * (BPS + maintBps) * sold
        = (BPS + maintBps) * debt * sold := by rw [Nat.mul_comm debt]
      _ ≤ f total * (BPS - haircutBps) * sold := Nat.mul_le_mul_right _ hv
      _ = f total * sold * (BPS - haircutBps) := by rw [Nat.mul_right_comm]
      _ ≤ f sold * total * (BPS - haircutBps) := Nat.mul_le_mul_right _ havg

/-! ## The waterfall -/

/-- Proceeds are split between the vault and the owner with nothing left over, and the debt is met exactly by
proceeds, insurance and the LPs' write-off. -/
theorem waterfall_conserves (proceeds debt insurance : Nat) :
    let (repaid, toOwner, fromInsurance, socialized) := waterfall proceeds debt insurance
    repaid + toOwner = proceeds ∧ repaid + fromInsurance + socialized = debt := by
  by_cases h : debt ≤ proceeds <;> simp [waterfall, h] <;> omega

/-- The owner gets `max(proceeds − debt, 0)` and is never charged: a shortfall is met by insurance and then by the
vault's LPs, and nothing in the waterfall takes from the owner. -/
theorem owner_never_charged (proceeds debt insurance : Nat) :
    let (_, toOwner, fromInsurance, socialized) := waterfall proceeds debt insurance
    toOwner = proceeds - debt ∧ fromInsurance + socialized = debt - proceeds := by
  by_cases h : debt ≤ proceeds <;> simp [waterfall, h] <;> omega

/-- Insurance never pays more than its balance or more than the shortfall, and LPs absorb only what insurance
could not. -/
theorem insurance_bounded (proceeds debt insurance : Nat) :
    let (_, _, fromInsurance, socialized) := waterfall proceeds debt insurance
    fromInsurance ≤ insurance ∧ fromInsurance ≤ debt - proceeds ∧ (0 < socialized → fromInsurance = insurance) := by
  by_cases h : debt ≤ proceeds <;> simp [waterfall, h] <;> omega


/-! # Part 2. The program -/

def errHealthy : UInt64 := 1
def errParam : UInt64 := 2

/-- `partial_sale_proves_unhealthy`, in 64-bit words: `x·total < y·sold` is decided as `⌊x·total/sold⌋ < y`. -/
@[inline] def checkUnhealthy (proceeds sold total debt haircut maint : UInt64) : SolanaM Unit := do
  SolanaM.require (sold != 0 && sold <= total && debt != 0) errHealthy
  SolanaM.require (haircut <= 10000) errParam
  let x ← checkedMul64 proceeds (10000 - haircut)
  let km ← checkedAdd64 10000 maint
  let y ← checkedMul64 debt km
  let q ← LeanSVM.Math.mulDiv64 x total sold
  SolanaM.require (q < y) errHealthy

/-- `split_liquidation`. -/
@[inline] def splitLiq (proceeds debt sold total bountyBps : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let share ← LeanSVM.Math.mulDiv64Ceil debt sold total
  let b ← LeanSVM.Math.mulDiv64 share bountyBps 10000
  let bounty := if b ≤ proceeds then b else proceeds
  let net := proceeds - bounty
  let repay := if net ≤ debt then net else debt
  return (repay, bounty, net - repay)

/-- `settle_waterfall`. -/
@[inline] def waterfallW (proceeds debt insurance : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  if debt ≤ proceeds then (debt, proceeds - debt, 0, 0)
  else
    let shortfall := debt - proceeds
    let fromInsurance := if shortfall ≤ insurance then shortfall else insurance
    (proceeds, 0, fromInsurance, shortfall - fromInsurance)

@[inline] def write5 (out : AccountView) (a b c d e : UInt64) : SolanaM Unit := do
  AccountView.writeDataU64 out 0 a
  AccountView.writeDataU64 out 8 b
  AccountView.writeDataU64 out 16 c
  AccountView.writeDataU64 out 24 d
  AccountView.writeDataU64 out 32 e

/-- The liquidation path of `handle_liquidate`: the test, the split, and the bad-debt waterfall. -/
@[inline] def liquidate (out : AccountView)
    (proceeds sold total debt haircut maint bountyBps insurance : UInt64) : SolanaM Unit := do
  checkUnhealthy proceeds sold total debt haircut maint
  let (repay, bounty, left) ← splitLiq proceeds debt sold total bountyBps
  let remDebt := debt - repay
  if total - sold == 0 && remDebt != 0 then
    let (_, _, fromInsurance, socialized) := waterfallW 0 remDebt insurance
    write5 out repay bounty left fromInsurance socialized
  else
    write5 out repay bounty left 0 0

@[inline] def settle (out : AccountView) (proceeds debt insurance : UInt64) : SolanaM Unit := do
  let (repaid, toOwner, fromInsurance, socialized) := waterfallW proceeds debt insurance
  write5 out repaid toOwner fromInsurance socialized 0

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (out, ix, progId) ← Input.parseStrict1 input
  requireWritable out
  requireOwner out progId Err.illegalOwner
  let len ← AccountView.dataLen out
  SolanaM.require (len == 40) Err.invalidAccountData
  if ix.len == 64 then
    let proceeds ← loadU64 ix.ptr 0
    let sold ← loadU64 ix.ptr 8
    let total ← loadU64 ix.ptr 16
    let debt ← loadU64 ix.ptr 24
    let haircut ← loadU64 ix.ptr 32
    let maint ← loadU64 ix.ptr 40
    let bountyBps ← loadU64 ix.ptr 48
    let insurance ← loadU64 ix.ptr 56
    liquidate out proceeds sold total debt haircut maint bountyBps insurance
  else
    SolanaM.require (ix.len == 24) Err.invalidInstructionData
    let proceeds ← loadU64 ix.ptr 0
    let debt ← loadU64 ix.ptr 8
    let insurance ← loadU64 ix.ptr 16
    settle out proceeds debt insurance


/-! # Part 3. The program computes exactly that

`checkUnhealthy`, `splitLiq` and `waterfallW` return the Rust's values as unbounded integers whenever they succeed,
and `liquidate` / `settle` write exactly those words to the result account. The assumptions are the ones the
machine needs: 24 bytes of stack for lean-svm's 128-bit divide, and a result account that does not wrap past the
end of memory. -/

theorem u64_min (a b : UInt64) : (if a ≤ b then a else b).toNat = min a.toNat b.toNat := by
  by_cases h : a ≤ b
  · simp [h, UInt64.le_iff_toNat_le.mp h]
  · have : ¬ a.toNat ≤ b.toNat := fun h' => h (UInt64.le_iff_toNat_le.mpr h')
    simp [h]; omega

theorem u64_sub {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

/-- The split the program computes is `split`, exactly: no wrap-around, no rounding but the Rust's. -/
theorem splitLiq_ok {proceeds debt sold total bountyBps r b l : UInt64} {s s' : SvmState}
    (n : Nat) (hsp : n ≤ s.stackSp.toNat) (h16 : 16 ≤ n)
    (h : splitLiq proceeds debt sold total bountyBps s = .ok (r, b, l) s') :
    (r.toNat, b.toNat, l.toNat) = split proceeds.toNat debt.toNat sold.toNat total.toNat bountyBps.toNat ∧
      n - 16 ≤ s'.stackSp.toNat := by
  unfold splitLiq at h
  obtain ⟨share, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, hshare, hst1⟩ := mulDiv64Ceil_ok n hsp (by omega) h1
  obtain ⟨b0, s2, h2, h⟩ := bind_ok h
  obtain ⟨_, hb0, hst2, _⟩ := mulDiv64_ok (n - 8) (by omega) (by omega) h2
  obtain ⟨he, hs'⟩ := pure_ok h
  subst hs' 
  simp only [Prod.mk.injEq] at he
  obtain ⟨hr, hb, hl⟩ := he
  subst hr hb hl
  have htn : total.toNat ≠ 0 := by omega
  have hB := u64_min b0 proceeds
  generalize (if b0 ≤ proceeds then b0 else proceeds) = B at *
  have hN : (proceeds - B).toNat = proceeds.toNat - B.toNat := u64_sub (by omega)
  generalize proceeds - B = N at *
  have hR := u64_min N debt
  generalize (if N ≤ debt then N else debt) = R at *
  have hL : (N - R).toNat = N.toNat - R.toNat := u64_sub (by omega)
  simp only [split, htn, ite_false, BPS, Prod.mk.injEq]
  have h10 : (10000 : UInt64).toNat = 10000 := rfl
  rw [h10, hshare] at hb0
  refine ⟨⟨?_, ?_, ?_⟩, by omega⟩ <;> omega

/-- The program refuses a liquidation unless `partial_sale_proves_unhealthy` holds, exactly as in the Rust. -/
theorem checkUnhealthy_ok {P S T D H M : UInt64} {s s' : SvmState} {u : Unit}
    (n : Nat) (hsp : n ≤ s.stackSp.toNat) (h8 : 8 ≤ n)
    (h : checkUnhealthy P S T D H M s = .ok u s') :
    provesUnhealthy P.toNat S.toNat T.toNat D.toNat H.toNat M.toNat = true ∧
      0 < S.toNat ∧ S.toNat ≤ T.toNat ∧ H.toNat ≤ 10000 ∧ n - 8 ≤ s'.stackSp.toNat := by
  unfold checkUnhealthy at h
  obtain ⟨_, t1, e1, g1⟩ := bind_ok h; obtain ⟨c1, q1⟩ := require_ok e1; rw [q1] at g1
  obtain ⟨_, t2, e2, g2⟩ := bind_ok g1; obtain ⟨c2, q2⟩ := require_ok e2; rw [q2] at g2
  obtain ⟨x, t3, e3, g3⟩ := bind_ok g2; obtain ⟨hx, _, q3⟩ := checkedMul64_ok e3; rw [q3] at g3
  obtain ⟨km, t4, e4, g4⟩ := bind_ok g3; obtain ⟨hkm, _, q4⟩ := checkedAdd64_ok e4; rw [q4] at g4
  obtain ⟨y, t5, e5, g5⟩ := bind_ok g4; obtain ⟨hy, _, q5⟩ := checkedMul64_ok e5; rw [q5] at g5
  obtain ⟨q, t6, e6, g6⟩ := bind_ok g5
  obtain ⟨hS, hq, hst, _⟩ := mulDiv64_ok n hsp h8 e6
  obtain ⟨c3, q7⟩ := require_ok g6; subst q7
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at c1
  obtain ⟨⟨hS0, hST⟩, hD0⟩ := c1
  have hH : H.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp (by simpa using c2)
  have hST' : S.toNat ≤ T.toNat := UInt64.le_iff_toNat_le.mp hST
  have hD' : D.toNat ≠ 0 := fun h0 => hD0 (UInt64.toNat_inj.mp (by simpa using h0))
  have hsub : (10000 - H).toNat = 10000 - H.toNat := u64_sub (by simpa using hH)
  have hqy : q.toNat < y.toNat := UInt64.lt_iff_toNat_lt.mp (by simpa using c3)
  rw [hq] at hqy
  have hlt := (Nat.div_lt_iff_lt_mul hS).mp hqy
  rw [hx, hsub, hy, hkm] at hlt
  refine ⟨?_, hS, hST', hH, hst⟩
  unfold provesUnhealthy
  rw [ite_eq_right (by omega)]
  apply decide_eq_true
  simp only [BPS]
  rw [Nat.mul_right_comm]
  simpa using hlt

/-- The program's waterfall is `waterfall`, exactly. -/
theorem waterfallW_eq (p d i : UInt64) :
    ((waterfallW p d i).1.toNat, (waterfallW p d i).2.1.toNat, (waterfallW p d i).2.2.1.toNat,
      (waterfallW p d i).2.2.2.toNat) = waterfall p.toNat d.toNat i.toNat := by
  unfold waterfallW waterfall
  by_cases h : d ≤ p
  · have hn : d.toNat ≤ p.toNat := UInt64.le_iff_toNat_le.mp h
    simp [h, hn, u64_sub hn]
  · have hn : ¬ d.toNat ≤ p.toNat := fun h' => h (UInt64.le_iff_toNat_le.mpr h')
    have hsf : (d - p).toNat = d.toNat - p.toNat := u64_sub (by omega)
    have hm := u64_min (d - p) i
    simp only [h, hn, ite_false, Prod.mk.injEq]
    generalize (if d - p ≤ i then d - p else i) = F at *
    have hF : (d - p - F).toNat = (d - p).toNat - F.toNat := u64_sub (by omega)
    and_intros <;> first | rfl | trivial | (simp only [hF, hm, hsf]; omega) | simp only [hF, hm, hsf]

/-- The `k`-th little-endian word of an account's data. -/
def word (s : SvmState) (out : AccountView) (k : UInt64) : UInt64 := s.readU64 (out + (88 + k))

theorem write5_ok {out : AccountView} {a b c d e : UInt64} {s s' : SvmState} {u : Unit}
    (hout : out.toNat + 128 < 2 ^ 64) (h : write5 out a b c d e s = .ok u s') :
    word s' out 0 = a ∧ word s' out 8 = b ∧ word s' out 16 = c ∧ word s' out 24 = d ∧ word s' out 32 = e := by
  unfold write5 at h
  simp only [AccountView.writeDataU64, bind_apply, rawStoreU64] at h
  cases h
  unfold word
  have hw : ∀ k : UInt64, k.toNat ≤ 32 → (out + (88 + k)).toNat = out.toNat + 88 + k.toNat := by
    intro k hk; simp [UInt64.toNat_add]; omega
  have hd : ∀ i j : UInt64, i.toNat ≤ 32 → j.toNat ≤ 32 → i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat →
      ∀ t : SvmState, ∀ v, (t.writeU64 (out + (88 + i)) v).readU64 (out + (88 + j)) = t.readU64 (out + (88 + j)) := by
    intro i j hi hj hij t v
    apply readU64_writeU64_disjoint
    · rcases hij with h1 | h1
      · left; rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hw i hi, hw j hj]; simp; omega
      · right; rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hw i hi, hw j hj]; simp; omega
    · rw [UInt64.le_iff_toNat_le, hw i hi]; simp; omega
    · rw [UInt64.le_iff_toNat_le, hw j hj]; simp; omega
  have d := fun (i j : UInt64) hi hj hij => hd i j hi hj hij
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d 32 0 (by decide) (by decide) (by decide), d 24 0 (by decide) (by decide) (by decide),
      d 16 0 (by decide) (by decide) (by decide), d 8 0 (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [d 32 8 (by decide) (by decide) (by decide), d 24 8 (by decide) (by decide) (by decide),
      d 16 8 (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [d 32 16 (by decide) (by decide) (by decide), d 24 16 (by decide) (by decide) (by decide),
      readU64_writeU64_same]
  · rw [d 32 24 (by decide) (by decide) (by decide), readU64_writeU64_same]
  · rw [readU64_writeU64_same]

/-- **What a successful `liquidate` did.** The sale proved the position unhealthy (`partial_sale_proves_unhealthy`),
and the five words written are exactly Hedgehog's Rust results: the split, then the bad-debt waterfall when the last
token was sold with debt left (zero otherwise). Nothing wrapped: every word is the unbounded-integer value. -/
theorem liquidate_ok {out : AccountView} {P S T D H M B I : UInt64} {s s' : SvmState} {u : Unit}
    (hsp : 24 ≤ s.stackSp.toNat) (hout : out.toNat + 128 < 2 ^ 64)
    (h : liquidate out P S T D H M B I s = .ok u s') :
    provesUnhealthy P.toNat S.toNat T.toNat D.toNat H.toNat M.toNat = true ∧
    (word s' out 0).toNat = (split P.toNat D.toNat S.toNat T.toNat B.toNat).1 ∧
    (word s' out 8).toNat = (split P.toNat D.toNat S.toNat T.toNat B.toNat).2.1 ∧
    (word s' out 16).toNat = (split P.toNat D.toNat S.toNat T.toNat B.toNat).2.2 ∧
    let rem := D.toNat - (split P.toNat D.toNat S.toNat T.toNat B.toNat).1
    if T.toNat - S.toNat = 0 ∧ rem ≠ 0 then
      (word s' out 24).toNat = (waterfall 0 rem I.toNat).2.2.1 ∧ (word s' out 32).toNat = (waterfall 0 rem I.toNat).2.2.2
    else (word s' out 24).toNat = 0 ∧ (word s' out 32).toNat = 0 := by
  unfold liquidate at h
  obtain ⟨_, t1, e1, g1⟩ := bind_ok h
  obtain ⟨hun, hS, hST, _, hst1⟩ := checkUnhealthy_ok 24 hsp (by omega) e1
  obtain ⟨⟨r, b, l⟩, t2, e2, g2⟩ := bind_ok g1
  obtain ⟨hsplit, _⟩ := splitLiq_ok 16 hst1 (by omega) e2
  have hr : r.toNat = (split P.toNat D.toNat S.toNat T.toNat B.toNat).1 := by rw [← hsplit]
  have hb : b.toNat = (split P.toNat D.toNat S.toNat T.toNat B.toNat).2.1 := by rw [← hsplit]
  have hl : l.toNat = (split P.toNat D.toNat S.toNat T.toNat B.toNat).2.2 := by rw [← hsplit]
  have hrd : r.toNat ≤ D.toNat := hr ▸ repay_le_debt _ _ _ _ _
  have hrem : (D - r).toNat = D.toNat - r.toNat := u64_sub hrd
  have hts : (T - S).toNat = T.toNat - S.toNat := u64_sub hST
  refine ⟨hun, ?_⟩
  simp only [] at g2
  rw [← hr]
  by_cases hc : (T - S == 0 && D - r != 0) = true
  · rw [ite_eq_left hc] at g2
    have hw := waterfallW_eq 0 (D - r) I
    obtain ⟨w0, w8, w16, w24, w32⟩ := write5_ok hout g2
    have hc' : T.toNat - S.toNat = 0 ∧ D.toNat - r.toNat ≠ 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨c1, c2⟩ := hc
      refine ⟨by rw [← hts, c1]; rfl, fun h0 => c2 (UInt64.toNat_inj.mp (by rw [hrem, h0]; rfl))⟩
    rw [ite_eq_left hc', w0, w8, w16, w24, w32, hb, hl]
    rw [hrem] at hw
    exact ⟨rfl, rfl, rfl, congrArg (·.2.2.1) hw, congrArg (·.2.2.2) hw⟩
  · rw [ite_eq_right hc] at g2
    obtain ⟨w0, w8, w16, w24, w32⟩ := write5_ok hout g2
    have hc' : ¬ (T.toNat - S.toNat = 0 ∧ D.toNat - r.toNat ≠ 0) := by
      rintro ⟨c1, c2⟩; apply hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      refine ⟨UInt64.toNat_inj.mp (by rw [hts, c1]; rfl), fun h0 => c2 (by rw [← hrem, h0]; rfl)⟩
    rw [ite_eq_right hc', w0, w8, w16, w24, w32, hb, hl]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **What a successful `settle` did**: the four words written are exactly `settle_waterfall`'s. -/
theorem settle_ok {out : AccountView} {P D I : UInt64} {s s' : SvmState} {u : Unit}
    (hout : out.toNat + 128 < 2 ^ 64) (h : settle out P D I s = .ok u s') :
    ((word s' out 0).toNat, (word s' out 8).toNat, (word s' out 16).toNat, (word s' out 24).toNat) =
      waterfall P.toNat D.toNat I.toNat ∧ word s' out 32 = 0 := by
  unfold settle at h
  obtain ⟨w0, w8, w16, w24, w32⟩ := write5_ok hout h
  rw [w0, w8, w16, w24, w32, ← waterfallW_eq]
  exact ⟨rfl, rfl⟩

end Program
