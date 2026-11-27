import LPBounds.UpperParameters
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! Wealth and correctness of partitions of one fixed, finite four-slot
price tree. Descriptors are proof data for a consistent hypothesis. Their
admissibility may depend on the entire price prefix, including earlier
blocks. Prices, actual returns and gain vectors are fixed before choosing
descriptors. A fresh root starts a separate exact market with unit wealth.
Its caller can use its prices while refunding the caller's child share. -/

namespace LPBounds
noncomputable section
open scoped BigOperators
open FourSlotCandidate

/-- Finite height and finite arities specify the part of the run reachable
from any chosen root. Probe indices outside the arity are never used. -/
structure Block21Run (V S E : Type*) where
  height : V → ℕ
  probes : V → ℕ
  child : V → ℕ → V
  lower : ∀ v j, j < probes v → height (child v j) < height v
  fresh : V → Bool
  admissible : V → S → Prop
  succeeds : V → S → Prop
  heavy : V → S → ℕ → Prop
  weight : V → S → E → ℝ
  gain : V → ℕ → E → ℝ
  wealth : V → ℕ → E → ℝ

variable {V S E : Type*}

def block21Kappa : ℝ := invest / (1 + eta)

def Block21Run.ratio (R : Block21Run V S E) (v : V) (e : E) : ℝ :=
  R.wealth v (R.probes v) e / R.wealth v 0 e

/-- The ratio of a separate market is never booked in its caller. -/
def Block21Run.childRatio (R : Block21Run V S E) (v : V) (j : ℕ) (e : E) : ℝ :=
  if R.fresh (R.child v j) then 1 else R.ratio (R.child v j) e

def block21Bonus (r : ℝ) : ℝ := Real.log (1 + block21Kappa * r)

def Block21Run.charge [Fintype E] (R : Block21Run V S E) (v : V) (s : S) : ℝ :=
  ∑ e, R.weight v s e * block21Bonus (R.ratio v e)

def Block21Run.income [Fintype E] (R : Block21Run V S E) (v : V) (s : S) (j : ℕ) : ℝ :=
  ∑ e, R.weight v s e * Real.log (1 + eta * R.gain v j e)

def Block21Run.credit [Fintype E] (R : Block21Run V S E) (v : V) (s : S) (j : ℕ) : ℝ :=
  ∑ e, R.weight v s e * block21Bonus (R.childRatio v j e)

/-- The executable accounting identities and the market inequality. No
charge bound, individual wealth cap, or success claim occurs in these laws. -/
structure Block21Accounting [Fintype E] (R : Block21Run V S E) : Prop where
  positive : ∀ v j e, j ≤ R.probes v → 0 < R.wealth v j e
  freshInput : ∀ v, R.fresh v = true → ∀ e, R.wealth v 0 e = 1
  childStake : ∀ v j, j < R.probes v → R.fresh (R.child v j) = false →
    ∀ e, R.wealth (R.child v j) 0 e = invest * R.wealth v j e
  gains : ∀ v j, j < R.probes v → ∀ e, -1 ≤ R.gain v j e ∧ R.gain v j e ≤ 1
  market : ∀ v j, j < R.probes v → ∑ e, R.wealth v j e * R.gain v j e ≤ 0
  settle : ∀ v j, j < R.probes v → ∀ e,
    R.wealth v (j+1) e = R.wealth v j e *
      ((1-invest)*(1+eta*R.gain v j e) + invest*R.childRatio v j e)

private theorem block21_constants :
    0 < invest ∧ invest < 1 ∧ 0 < eta ∧ eta < 1 ∧ 0 < block21Kappa ∧
    block21Kappa < 1 ∧ 0 < massBound ∧ 0 < transferBound ∧
    0 < epsilon ∧ 0 < sigma := by
  norm_num [invest, eta, block21Kappa, massBound, transferBound, epsilon, sigma]

private theorem block21_return_pos [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (v : V) (e : E) : 0 < R.ratio v e :=
  div_pos (A.positive _ _ _ le_rfl) (A.positive _ _ _ (Nat.zero_le _))

private theorem block21_child_pos [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (v : V) (j : ℕ) (e : E) : 0 < R.childRatio v j e := by
  unfold Block21Run.childRatio
  split
  · norm_num
  · exact block21_return_pos A _ _

/-- A successful boundary call returns the nominal invested fraction,
independently of the inner market's terminal per-expert balances. -/
theorem block21_fresh_refund [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) {v : V} {j : ℕ} (hj : j < R.probes v)
    (hf : R.fresh (R.child v j) = true) (e : E) :
    R.wealth v (j+1) e =
      (1-invest)*R.wealth v j e*(1+eta*R.gain v j e) + invest*R.wealth v j e := by
  rw [A.settle v j hj e]
  simp [Block21Run.childRatio, hf]
  ring

/-- For an ordinary child, the nominal stake times the credited ratio
is exactly its actual terminal expert wealth. -/
theorem block21_ordinary_return [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) {v : V} {j : ℕ} (hj : j < R.probes v)
    (hf : R.fresh (R.child v j) = false) (e : E) :
    invest * R.wealth v j e * R.childRatio v j e =
      R.wealth (R.child v j) (R.probes (R.child v j)) e := by
  rw [← A.childStake v j hj hf e]
  simp only [Block21Run.childRatio, hf, Bool.false_eq_true, ↓reduceIte, Block21Run.ratio]
  field_simp [(A.positive (R.child v j) 0 e (Nat.zero_le _)).ne']

/-- Each node conserves its budget from above, including parents of an
independent unit-wealth run. This follows from settlement through the
actual finite tree rather than being postulated for its roots. -/
theorem block21_total_wealth [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (v : V) :
    (∑ e, R.wealth v (R.probes v) e) ≤ ∑ e, R.wealth v 0 e := by
  induction v using (measure R.height).wf.induction with
  | h v ih =>
    have partialSum (k : ℕ) (hk : k ≤ R.probes v) :
        (∑ e, R.wealth v k e) ≤ ∑ e, R.wealth v 0 e := by
      induction k with
      | zero => exact le_rfl
      | succ j prev =>
        have hj : j < R.probes v := hk
        have ret : (∑ e, invest * R.wealth v j e * R.childRatio v j e) ≤
            ∑ e, invest * R.wealth v j e := by
          cases hf : R.fresh (R.child v j) with
          | true => simp [Block21Run.childRatio, hf]
          | false =>
            calc
              _ = ∑ e, R.wealth (R.child v j) (R.probes (R.child v j)) e :=
                Finset.sum_congr rfl fun e _ => block21_ordinary_return A hj hf e
              _ ≤ ∑ e, R.wealth (R.child v j) 0 e := ih (R.child v j) (R.lower v j hj)
              _ = _ := Finset.sum_congr rfl fun e _ => A.childStake v j hj hf e
        have scale := mul_nonpos_of_nonneg_of_nonpos
          (show 0 ≤ (1-invest)*eta by norm_num [invest, eta]) (A.market v j hj)
        have pay : (∑ e, (1-invest)*R.wealth v j e*(1+eta*R.gain v j e)) +
            (∑ e, invest*R.wealth v j e) ≤ ∑ e, R.wealth v j e := by
          calc
            _ = (∑ e, R.wealth v j e) + (1-invest)*eta*(∑ e, R.wealth v j e*R.gain v j e) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun e _ => by ring
            _ ≤ _ := add_le_of_nonpos_right scale
        calc
          _ = ∑ e, ((1-invest)*R.wealth v j e*(1+eta*R.gain v j e) +
                    invest*R.wealth v j e*R.childRatio v j e) := by
            exact Finset.sum_congr rfl fun e _ => by rw [A.settle v j hj e]; ring
          _ ≤ ∑ e, R.wealth v j e := by
            rw [Finset.sum_add_distrib]
            linarith only [ret, pay]
          _ ≤ _ := prev hj.le
    exact partialSum _ le_rfl

private theorem block21_step_log {gain child : ℝ} (hg₁ : -1 ≤ gain) (hg₂ : gain ≤ 1)
    (hr : 0 < child) :
    Real.log (1-invest) + Real.log (1+eta*gain) + block21Bonus child ≤
      Real.log ((1-invest)*(1+eta*gain) + invest*child) := by
  have c := block21_constants
  have pay : 0 < 1+eta*gain := by
    nlinarith [mul_nonneg c.2.2.1.le (show 0 ≤ gain+1 by linarith)]
  have cap : (1-invest)*(1+eta*gain)*block21Kappa ≤ invest := by
    have hcap := mul_le_mul_of_nonneg_left hg₂ c.2.2.1.le
    calc
      _ ≤ (1+eta*gain)*block21Kappa := mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg c.1.le pay.le]) c.2.2.2.2.1.le
      _ ≤ (1+eta)*block21Kappa := mul_le_mul_of_nonneg_right
        (by simpa using hcap) c.2.2.2.2.1.le
      _ = invest := by norm_num [block21Kappa, eta, invest]
  have hnew : 0 < 1+block21Kappa*child := by nlinarith [mul_pos c.2.2.2.2.1 hr]
  unfold block21Bonus
  rw [← Real.log_mul (sub_pos.mpr c.2.1).ne' pay.ne',
      ← Real.log_mul (mul_pos (sub_pos.mpr c.2.1) pay).ne' hnew.ne']
  apply Real.log_le_log (mul_pos (mul_pos (sub_pos.mpr c.2.1) pay) hnew)
  nlinarith only [mul_le_mul_of_nonneg_right cap hr.le]

private theorem block21_one_expert [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (v : V) (e : E) :
    Real.log block21Kappa +
      ∑ j ∈ Finset.range (R.probes v), (Real.log (1-invest) +
        Real.log (1+eta*R.gain v j e) + block21Bonus (R.childRatio v j e)) ≤
      block21Bonus (R.ratio v e) := by
  have step (j : ℕ) (hj : j < R.probes v) :
      Real.log (1-invest) + Real.log (1+eta*R.gain v j e) + block21Bonus (R.childRatio v j e)
        ≤ Real.log (R.wealth v (j+1) e) - Real.log (R.wealth v j e) := by
    have hp := A.positive v j e hj.le
    have hn := A.positive v (j+1) e hj
    have hs := A.settle v j hj e
    have heq : (1-invest)*(1+eta*R.gain v j e) + invest*R.childRatio v j e =
        R.wealth v (j+1) e / R.wealth v j e := by
      apply (eq_div_iff hp.ne').mpr
      simpa [mul_comm] using hs.symm
    have lower := block21_step_log (A.gains v j hj e).1 (A.gains v j hj e).2
      (block21_child_pos A v j e)
    rwa [heq, Real.log_div hn.ne' hp.ne'] at lower
  have hsum := Finset.sum_le_sum (s := Finset.range (R.probes v))
    (fun j hj => step j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub (fun j => Real.log (R.wealth v j e))] at hsum
  have hr := block21_return_pos A v e
  have hk := block21_constants.2.2.2.2.1
  have ht : Real.log (R.wealth v (R.probes v) e) - Real.log (R.wealth v 0 e) =
      Real.log (R.ratio v e) := by
    rw [Block21Run.ratio, Real.log_div (A.positive _ _ _ le_rfl).ne'
      (A.positive _ _ _ (Nat.zero_le _)).ne']
  rw [ht] at hsum
  calc
    _ ≤ Real.log block21Kappa + Real.log (R.ratio v e) := by linarith only [hsum]
    _ = Real.log (block21Kappa * R.ratio v e) := (Real.log_mul hk.ne' hr.ne').symm
    _ ≤ _ := Real.log_le_log (mul_pos hk hr) (le_add_of_nonneg_left (by norm_num))

/-- Summing the per-expert telescoping log inequality over the parent's
weights gives the setup loss exactly once for this node. -/
theorem block21_weighted_income [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (v : V) (s : S) (hw : ∀ e, 0 ≤ R.weight v s e) :
    (∑ e, R.weight v s e) * (Real.log block21Kappa + R.probes v * Real.log (1-invest)) +
      (∑ j ∈ Finset.range (R.probes v), (R.income v s j + R.credit v s j)) ≤ R.charge v s := by
  let T := Finset.range (R.probes v)
  have h (e : E) :
      R.weight v s e * (Real.log block21Kappa + R.probes v * Real.log (1-invest)) +
      (∑ j ∈ T, (R.weight v s e * Real.log (1+eta*R.gain v j e) +
        R.weight v s e * block21Bonus (R.childRatio v j e))) ≤
      R.weight v s e * block21Bonus (R.ratio v e) := by
    have h := mul_le_mul_of_nonneg_left (block21_one_expert A v e) (hw e)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_add, Finset.mul_sum, T] at h ⊢
    linarith only [h]
  have total := Finset.sum_le_sum (s := Finset.univ) fun e _ => h e
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm] at total
  simpa only [T, Block21Run.charge, Block21Run.income, Block21Run.credit,
    Finset.sum_add_distrib] using total

/-- The large-probe root still fits the Stage 14 constants with the new
initial balances. Its inherited comparison weights need only the same cap. -/
theorem block21_root_length {n T : ℝ} (hn : 0 ≤ n)
    (hT : rootCoefficient * Real.log (1+n) < T) :
    massBound * Real.log (1+block21Kappa*n) < sigma*T := by
  have H := block21_constants
  have ln := Real.log_nonneg (show 1 ≤ 1+n by linarith)
  have small : Real.log (1+block21Kappa*n) ≤ Real.log (1+n) :=
    Real.log_le_log (by nlinarith only [mul_nonneg H.2.2.2.2.1.le hn])
      (by nlinarith only [mul_le_mul_of_nonneg_right H.2.2.2.2.2.1.le hn])
  calc
    _ ≤ massBound * Real.log (1+n) := mul_le_mul_of_nonneg_left small (by norm_num [massBound])
    _ ≤ (sigma*rootCoefficient) * Real.log (1+n) :=
      mul_le_mul_of_nonneg_right fourSlot_payments.2.2.2.le ln
    _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hT (by norm_num [sigma])

private theorem block21_fee {T : ℝ} (hT : (branching : ℝ) ≤ T) :
    sigma*T ≤ massBound*(Real.log block21Kappa + T*Real.log (1-invest)) + epsilon*T/2 := by
  have hb : 0 < (branching : ℝ) := by norm_num [branching]
  have hinv : Real.log ((1+eta)/invest) = - Real.log block21Kappa := by
    rw [show (1+eta)/invest = block21Kappa⁻¹ by simp [block21Kappa], Real.log_inv]
  have h := fourSlot_payments.2.2.1
  rw [hinv] at h
  have logNeg := Real.log_nonpos block21_constants.2.2.2.2.1.le
    block21_constants.2.2.2.2.2.1.le
  have m : 0 ≤ massBound := by norm_num [massBound]
  have offset : 0 ≤ massBound * (-Real.log block21Kappa) / branching :=
    div_nonneg (mul_nonneg m (neg_nonneg.mpr logNeg)) hb.le
  have hlarge := mul_le_mul_of_nonneg_left hT offset
  have hcancel : massBound * (-Real.log block21Kappa) / branching * branching =
      massBound * (-Real.log block21Kappa) := div_mul_cancel₀ _ hb.ne'
  rw [hcancel] at hlarge
  have hparent := mul_le_mul_of_nonneg_right h.le (hb.le.trans hT)
  linarith only [hparent, hlarge]

private theorem block21_success_mass (n : ℕ) (w : ℕ → ℝ) (good : ℕ → Prop)
    [DecidablePred good] {cut : ℝ} (hcut : 0 ≤ cut) (hw : ∀ k < n, 0 ≤ w k)
    (hgood : ∀ k < n, good k → (∑ j ∈ Finset.range (k+1), w j) ≤ cut) :
    (∑ j ∈ Finset.range n, if good j then w j else 0) ≤ cut := by
  induction n with
  | zero => simpa using hcut
  | succ n ih =>
    by_cases h : good n
    · calc
        _ ≤ ∑ j ∈ Finset.range (n+1), w j := by
          apply Finset.sum_le_sum
          intro j hj
          split
          · rfl
          · exact hw j (Finset.mem_range.mp hj)
        _ ≤ cut := hgood n (by omega) h
    · rw [Finset.sum_range_succ, ite_eq_right h, add_zero]
      exact ih (fun j hj => hw j (by omega)) (fun j hj => hgood j (by omega))

/-- The incoming descriptors for one heavy probe, in increasing quantile
order. Their widths are normalized by the full top-quantile interval.
Transfer is requested only when the child actually trades the parent stake. -/
structure Block21Quantiles [Fintype E] (R : Block21Run V S E) (v : V) (s : S) (j : ℕ) where
  count : ℕ
  width : ℕ → ℝ
  assigned : ℕ → S
  nonneg : ∀ k < count, 0 ≤ width k
  unit : ∑ k ∈ Finset.range count, width k = 1
  valid : ∀ k < count, R.admissible (R.child v j) (assigned k)
  /-- The four-slot hit chord at the right end of each successful pivot interval. -/
  chord : ∀ k < count, R.succeeds (R.child v j) (assigned k) →
    Real.log (1-eta) + (epsilon-Real.log (1-eta)) *
      (∑ i ∈ Finset.range (k+1), width i) ≤ R.income v s j
  transfer : R.fresh (R.child v j) = false →
    (∑ k ∈ Finset.range count, width k * R.charge (R.child v j) (assigned k)) ≤
      transferBound * R.credit v s j

/-- Local geometric facts about one consistent hypothesis in the fixed
run. The cut does not change its prices, descriptors, full-depth leaf lemma,
median failure test or per-descriptor transfer on ordinary child edges. -/
structure Block21Geometry [Fintype E] (R : Block21Run V S E) where
  live : ∀ v, 0 < R.probes v → branching ≤ R.probes v
  rootLength : ∀ v, 0 < R.probes v → R.fresh v = true →
    rootCoefficient * Real.log (1+(Fintype.card E : ℝ)) < (R.probes v : ℝ)
  nonneg : ∀ v s, R.admissible v s → ∀ e, 0 ≤ R.weight v s e
  mass : ∀ v s, R.admissible v s → (∑ e, R.weight v s e) ≤ massBound
  leaf : ∀ v s, R.admissible v s → R.probes v = 0 → R.succeeds v s
  incomeFloor : ∀ v s j, R.admissible v s → j < R.probes v →
    Real.log (1-eta) ≤ R.income v s j
  lightDesc : V → S → ℕ → S
  lightValid : ∀ v s j, R.admissible v s → j < R.probes v → ¬ R.heavy v s j →
    R.admissible (R.child v j) (lightDesc v s j)
  lightGain : ∀ v s j, R.admissible v s → j < R.probes v → ¬ R.heavy v s j →
    R.succeeds (R.child v j) (lightDesc v s j) → 0 ≤ R.income v s j
  lightTransfer : ∀ v s j, R.admissible v s → j < R.probes v → ¬ R.heavy v s j →
    R.fresh (R.child v j) = false →
    R.charge (R.child v j) (lightDesc v s j) ≤ transferBound * R.credit v s j
  quantiles : ∀ v s j, R.admissible v s → j < R.probes v → R.heavy v s j →
    Block21Quantiles R v s j
  median : ∀ v s, R.admissible v s → ¬ R.succeeds v s →
    ∃ errors : Finset ℕ, errors ⊆ Finset.range (R.probes v) ∧ R.probes v ≤ 2*errors.card ∧
      ∀ j ∈ errors, R.heavy v s j ∨ ¬ R.succeeds (R.child v j) (lightDesc v s j)

private theorem block21_bonus_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ block21Bonus x :=
  Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg block21_constants.2.2.2.2.1.le hx))

/-- A whole-quantile payment, independent of the number of slots and of the
expert pool. Even the transfer estimate is needed only when some pivot
fails, so all the external returns at a cut may be ignored. -/
theorem block21_pivot_payment (n : ℕ) (width charge : ℕ → ℝ) (good : ℕ → Prop)
    {base target income credit C : ℝ} (slope : base < target) (hc : 0 < C)
    (creditNonneg : 0 ≤ credit) (incomeFloor : base ≤ income)
    (nonneg : ∀ k < n, 0 ≤ width k) (unit : ∑ k ∈ Finset.range n, width k = 1)
    (chargeNonneg : ∀ k < n, 0 ≤ charge k)
    (chord : ∀ k < n, good k →
      base + (target-base)*(∑ i ∈ Finset.range (k+1), width i) ≤ income)
    (failed : ∀ k < n, ¬ good k → C*(target-base) ≤ charge k)
    (transfer : (∃ k < n, ¬ good k) →
      (∑ k ∈ Finset.range n, width k * charge k) ≤ C*credit) : target ≤ income+credit := by
  classical
  by_cases enough : target ≤ income
  · linarith
  let cut := (income-base)/(target-base)
  have d := sub_pos.mpr slope
  have low : 0 ≤ cut := div_nonneg (sub_nonneg.mpr incomeFloor) d.le
  have high : cut < 1 := (div_lt_one d).2 (by linarith only [lt_of_not_ge enough])
  have small : (∑ k ∈ Finset.range n, if good k then width k else 0) ≤ cut := by
    apply block21_success_mass _ _ _ low nonneg
    intro k hk h
    apply (le_div_iff₀ d).2
    linarith only [chord k hk h]
  have splitMass :
      (∑ k ∈ Finset.range n, if good k then width k else 0) +
      (∑ k ∈ Finset.range n, if good k then 0 else width k) = 1 := by
    rw [← Finset.sum_add_distrib, ← unit]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : good k <;> simp [h]
  have hasFailure : ∃ k < n, ¬ good k := by
    by_contra no
    push Not at no
    have zero : (∑ k ∈ Finset.range n, if good k then 0 else width k) = 0 :=
      Finset.sum_eq_zero fun k hk => ite_eq_left (no k (Finset.mem_range.mp hk))
    linarith only [zero, splitMass, small, high]
  have paid : C*(target-base)*(∑ k ∈ Finset.range n, if good k then 0 else width k)
      ≤ C*credit := by
    apply le_trans _ (transfer hasFailure)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have i := Finset.mem_range.mp hk
    by_cases h : good k
    · rw [ite_eq_left h, mul_zero]
      exact mul_nonneg (nonneg k i) (chargeNonneg k i)
    · rw [ite_eq_right h, mul_comm (C*(target-base))]
      exact mul_le_mul_of_nonneg_left (failed k i h) (nonneg k i)
  have tail : 1-cut ≤ ∑ k ∈ Finset.range n, if good k then 0 else width k := by
    linarith only [splitMass, small]
  have t := (mul_le_mul_of_nonneg_left tail (mul_pos hc d).le).trans paid
  rw [mul_assoc] at t
  have bound := le_of_mul_le_mul_left t hc
  have cancel : (target-base)*(1-cut) = target-income := by
    dsimp [cut]
    field_simp [d.ne']
    ring
  linarith only [bound, cancel]

private theorem block21_heavy_step [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (G : Block21Geometry R)
    {v : V} {s : S} {j : ℕ} (hs : R.admissible v s) (hj : j < R.probes v)
    (hh : R.heavy v s j)
    (child : ∀ t, R.admissible (R.child v j) t → ¬ R.succeeds (R.child v j) t →
      R.fresh (R.child v j) = false ∧ sigma*branching ≤ R.charge (R.child v j) t) :
    epsilon ≤ R.income v s j + R.credit v s j := by
  let P := G.quantiles v s j hs hj hh
  have hc : 0 < transferBound := by norm_num [transferBound]
  have budget : transferBound * (epsilon-Real.log (1-eta)) ≤ sigma*branching := by
    have h : epsilon-Real.log (1-eta) ≤ sigma*branching/transferBound := by
      linarith only [fourSlot_payments.2.1]
    simpa [mul_comm] using (le_div_iff₀ hc).mp h
  have base : Real.log (1-eta) ≤ 0 := Real.log_nonpos (by norm_num [eta]) (by norm_num [eta])
  refine block21_pivot_payment P.count P.width (fun k => R.charge (R.child v j) (P.assigned k))
    (fun k => R.succeeds (R.child v j) (P.assigned k))
    (base.trans_lt block21_constants.2.2.2.2.2.2.2.2.1) hc ?_ (G.incomeFloor v s j hs hj)
    P.nonneg P.unit ?_ P.chord ?_ ?_
  · exact Finset.sum_nonneg fun e _ => mul_nonneg (G.nonneg v s hs e)
      (block21_bonus_nonneg (block21_child_pos A v j e).le)
  · intro k hk
    exact Finset.sum_nonneg fun e _ => mul_nonneg (G.nonneg _ _ (P.valid k hk) e)
      (block21_bonus_nonneg (block21_return_pos A _ _).le)
  · exact fun k hk h => budget.trans (child _ (P.valid k hk) h).2
  · rintro ⟨k, hk, h⟩
    exact P.transfer (child _ (P.valid k hk) h).1

/-- At a fresh root, every individual ending balance is bounded by the
entire original bank. The retuned logarithmic probe budget excludes the
failure charge for every admissible inherited descriptor. -/
theorem block21_fresh_cap [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (G : Block21Geometry R) {v : V} {s : S}
    (hs : R.admissible v s) (hf : R.fresh v = true) (hl : 0 < R.probes v) :
    R.charge v s < sigma * R.probes v := by
  have total : (∑ e, R.wealth v (R.probes v) e) ≤ (Fintype.card E : ℝ) := by
    simpa [A.freshInput v hf] using block21_total_wealth A v
  have each (e : E) : R.ratio v e ≤ (Fintype.card E : ℝ) := by
    simp only [Block21Run.ratio, A.freshInput v hf e, div_one]
    exact (Finset.single_le_sum (f := R.wealth v (R.probes v))
      (fun x _ => (A.positive _ _ _ le_rfl).le) (Finset.mem_univ e)).trans total
  let B := block21Bonus (Fintype.card E : ℝ)
  have hB : 0 ≤ B := block21_bonus_nonneg (Nat.cast_nonneg _)
  have maxBonus (e : E) : block21Bonus (R.ratio v e) ≤ B := by
    apply Real.log_le_log
    · nlinarith only [mul_nonneg block21_constants.2.2.2.2.1.le (block21_return_pos A v e).le]
    · linarith only [mul_le_mul_of_nonneg_left (each e) block21_constants.2.2.2.2.1.le]
  calc
    _ ≤ ∑ e, R.weight v s e * B := Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (maxBonus e) (G.nonneg v s hs e)
    _ = (∑ e, R.weight v s e) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ massBound*B := mul_le_mul_of_nonneg_right (G.mass v s hs) hB
    _ < _ := block21_root_length (Nat.cast_nonneg _) (G.rootLength v hl hf)

/-- Simultaneous induction on the fixed run. An unsuccessful internal node
earns the full Stage 14 failure charge. Every independent root therefore
succeeds for every admissible inherited descriptor. Fresh returns can be
reused under all pivot choices in the whole-quantile argument. -/
theorem block21_failure_or_fresh_success [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (G : Block21Geometry R) (v : V) :
    ∀ s, R.admissible v s →
      (¬ R.succeeds v s → sigma * R.probes v ≤ R.charge v s) ∧
      (R.fresh v = true → R.succeeds v s) := by
  classical
  induction v using (measure R.height).wf.induction with
  | h v ih =>
    intro s hs
    by_cases leaf : R.probes v = 0
    · have done := G.leaf v s hs leaf
      exact ⟨fun h => (h done).elim, fun _ => done⟩
    have live : 0 < R.probes v := Nat.pos_of_ne_zero leaf
    have child (j : ℕ) (hj : j < R.probes v) (t : S)
        (ht : R.admissible (R.child v j) t) (hfail : ¬ R.succeeds (R.child v j) t) :
        R.fresh (R.child v j) = false ∧ sigma*branching ≤ R.charge (R.child v j) t := by
      have down := ih (R.child v j) (R.lower v j hj) t ht
      have positive : 0 < R.probes (R.child v j) :=
        Nat.pos_of_ne_zero fun h => hfail (G.leaf _ _ ht h)
      have nc : ¬ R.fresh (R.child v j) = true := fun h => hfail (down.2 h)
      refine ⟨by simpa using nc, ?_⟩
      apply le_trans _ (down.1 hfail)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.live _ positive)) (by norm_num [sigma])
    have fail (bad : ¬ R.succeeds v s) : sigma*R.probes v ≤ R.charge v s := by
      obtain ⟨errors, subset, majority, marked⟩ := G.median v s hs bad
      have earn (j : ℕ) (hj : j < R.probes v) :
          (if j ∈ errors then epsilon else 0) ≤ R.income v s j + R.credit v s j := by
        have ep : 0 ≤ epsilon := by norm_num [epsilon]
        have usePaid (h : epsilon ≤ R.income v s j + R.credit v s j) :
            (if j ∈ errors then epsilon else 0) ≤ R.income v s j + R.credit v s j := by
          split <;> first | exact h | exact ep.trans h
        by_cases heavy : R.heavy v s j
        · exact usePaid (block21_heavy_step A G hs hj heavy (child j hj))
        have ht := G.lightValid v s j hs hj heavy
        by_cases hit : R.succeeds (R.child v j) (G.lightDesc v s j)
        · have notMarked : j ∉ errors := fun he => (marked j he).elim heavy (fun no => no hit)
          rw [ite_eq_right notMarked]
          have b : 0 ≤ R.credit v s j := Finset.sum_nonneg fun e _ =>
            mul_nonneg (G.nonneg v s hs e) (block21_bonus_nonneg (block21_child_pos A v j e).le)
          exact add_nonneg (G.lightGain v s j hs hj heavy hit) b
        · obtain ⟨nf, paid⟩ := child j hj _ ht hit
          have transfer := G.lightTransfer v s j hs hj heavy nf
          have C : 0 < transferBound := by norm_num [transferBound]
          have one : sigma*branching/transferBound ≤ R.credit v s j :=
            (div_le_iff₀ C).2 (by simpa [mul_comm] using paid.trans transfer)
          apply usePaid
          linarith only [fourSlot_payments.2.1, G.incomeFloor v s j hs hj, one]
      have inc := Finset.sum_le_sum (s := Finset.range (R.probes v))
        (fun j hj => earn j (Finset.mem_range.mp hj))
      have count : (∑ j ∈ Finset.range (R.probes v), if j ∈ errors then epsilon else 0) =
          errors.card * epsilon := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr subset]
        simp
      rw [count] at inc
      have maj : (R.probes v : ℝ) ≤ 2*(errors.card : ℝ) := by exact_mod_cast majority
      have inc' : epsilon*R.probes v/2 ≤
          ∑ j ∈ Finset.range (R.probes v), (R.income v s j + R.credit v s j) := by
        nlinarith only [inc, mul_le_mul_of_nonneg_left maj (show 0 ≤ epsilon by norm_num [epsilon])]
      have neg : Real.log block21Kappa + (R.probes v : ℝ)*Real.log (1-invest) ≤ 0 :=
        add_nonpos (Real.log_nonpos block21_constants.2.2.2.2.1.le
          block21_constants.2.2.2.2.2.1.le)
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
            (Real.log_nonpos (by norm_num [invest]) (by norm_num [invest])))
      have pay := mul_le_mul_of_nonpos_right (G.mass v s hs) neg
      exact (block21_fee (Nat.cast_le.mpr (G.live v live))).trans
        ((add_le_add pay inc').trans (block21_weighted_income A v s (G.nonneg v s hs)))
    refine ⟨fail, fun fresh => ?_⟩
    by_contra failed
    exact (not_lt_of_ge (fail failed)) (block21_fresh_cap A G hs fresh live)

/-- In particular no restriction on the number or placement of cuts is
needed for correctness. Their computational cost must be counted separately. -/
theorem block21_inherited_success [Fintype E] {R : Block21Run V S E}
    (A : Block21Accounting R) (G : Block21Geometry R) {v : V} (fresh : R.fresh v = true) :
    ∀ s, R.admissible v s → R.succeeds v s :=
  fun s hs => (block21_failure_or_fresh_success A G v s hs).2 fresh

/-- Only these scalar charges pass between the geometric and accounting
proofs inside a block. Both the descriptor type and each tariff may change
at a cut. The physical tree is fixed; erroneous prices are identified
relative to the given descriptor. -/
structure Block21TypedTree (V : Type*) (State : V → Type*) where
  height : V → ℕ
  probes : V → ℕ
  child : V → ℕ → V
  lower : ∀ v j, j < probes v → height (child v j) < height v
  fresh : V → Bool
  admissible : ∀ v, State v → Prop
  succeeds : ∀ v, State v → Prop
  wrong : ∀ v, State v → ℕ → Prop
  charge : ∀ v, State v → ℝ
  setup : ∀ v, State v → ℝ
  income : ∀ v, State v → ℕ → ℝ
  credit : ∀ v, State v → ℕ → ℝ
  floor : V → ℝ
  target : V → ℝ
  rate : V → ℝ
  transfer : V → ℝ

/-- Local geometric alternatives for an actual probe of a possibly
heterogeneous tree. Child charge is transferred only on funded edges. -/
inductive Block21TypedProbe (T : Type*) (valid hit : T → Prop) (charge : T → ℝ)
    (fresh : Bool) (wrong : Prop) (base target inc credit C : ℝ) : Prop where
  | light (childState : T) (admissible : valid childState)
      (gain : hit childState → ¬ wrong ∧ 0 ≤ inc)
      (transfer : fresh = false → charge childState ≤ C*credit)
  | heavy (count : ℕ) (width : ℕ → ℝ) (pivot : ℕ → T)
      (nonneg : ∀ k < count, 0 ≤ width k)
      (unit : ∑ k ∈ Finset.range count, width k = 1)
      (admissible : ∀ k < count, valid (pivot k))
      (chord : ∀ k < count, hit (pivot k) → base +
        (target-base)*(∑ i ∈ Finset.range (k+1), width i) ≤ inc)
      (transfer : fresh = false →
        (∑ k ∈ Finset.range count, width k * charge (pivot k)) ≤ C*credit)

/-- Root caps, tariffs and telescoping are local to their own expert pool.
The only tariff comparison between two nodes is on a genuinely funded edge.
For the four-slot market, their derivations are the wealth and root bounds
above. The leaf field can use a shared ordinary or weighted global median. -/
structure Block21TypedLaws {State : V → Type*} (R : Block21TypedTree V State) : Prop where
  positive : ∀ v, 0 ≤ R.target v ∧ R.floor v < R.target v ∧ 0 < R.transfer v
  leaf : ∀ v s, R.admissible v s → R.probes v = 0 → R.succeeds v s
  rootCap : ∀ v s, R.admissible v s → 0 < R.probes v → R.fresh v = true →
    R.charge v s < R.rate v * R.probes v
  chargeNonneg : ∀ v s, R.admissible v s → 0 ≤ R.charge v s
  probeBounds : ∀ v s j, R.admissible v s → j < R.probes v →
    0 ≤ R.credit v s j ∧ R.floor v ≤ R.income v s j
  childTariff : ∀ v j, j < R.probes v → R.fresh (R.child v j) = false →
    0 < R.probes (R.child v j) →
    R.transfer v * (R.target v-R.floor v) ≤ R.rate (R.child v j) * R.probes (R.child v j)
  quote : ∀ v s j, R.admissible v s → j < R.probes v →
    Block21TypedProbe (State (R.child v j)) (R.admissible (R.child v j))
      (R.succeeds (R.child v j)) (R.charge (R.child v j)) (R.fresh (R.child v j))
      (R.wrong v s j) (R.floor v) (R.target v) (R.income v s j) (R.credit v s j) (R.transfer v)
  median : ∀ v s, R.admissible v s → ¬ R.succeeds v s → ∃ errors : Finset ℕ,
    errors ⊆ Finset.range (R.probes v) ∧ R.probes v ≤ 2*errors.card ∧ ∀ j ∈ errors, R.wrong v s j
  fee : ∀ v s, R.admissible v s → 0 < R.probes v →
    R.rate v * R.probes v ≤ R.setup v s + R.target v * R.probes v / 2
  telescope : ∀ v s, R.admissible v s →
    R.setup v s + (∑ j ∈ Finset.range (R.probes v), (R.income v s j+R.credit v s j)) ≤
      R.charge v s

/-- Independent blocks may have different menus, expert types, investments,
probabilities and tax rates. For every admissible inherited descriptor the
global induction derives both the failed-node payment rule and the success
of an independent root from its own local estimates. -/
theorem block21_heterogeneous_success {State : V → Type*} {R : Block21TypedTree V State}
    (A : Block21TypedLaws R) (v : V) : ∀ s, R.admissible v s →
    (¬ R.succeeds v s → R.rate v * R.probes v ≤ R.charge v s) ∧
    (R.fresh v = true → R.succeeds v s) := by
  classical
  induction v using (measure R.height).wf.induction with
  | h v ih =>
    intro s hs
    by_cases leaf : R.probes v = 0
    · have h := A.leaf v s hs leaf
      exact ⟨fun bad => (bad h).elim, fun _ => h⟩
    have live := Nat.pos_of_ne_zero leaf
    have child (j : ℕ) (hj : j < R.probes v) (t : State (R.child v j))
        (ht : R.admissible (R.child v j) t) (bad : ¬ R.succeeds (R.child v j) t) :
        R.fresh (R.child v j) = false ∧
        R.transfer v * (R.target v-R.floor v) ≤ R.charge (R.child v j) t := by
      have ihc := ih (R.child v j) (R.lower v j hj) t ht
      have nc : ¬ R.fresh (R.child v j) = true := fun h => bad (ihc.2 h)
      have ordinary : R.fresh (R.child v j) = false := by simpa using nc
      have internal := Nat.pos_of_ne_zero (fun h => bad (A.leaf _ _ ht h))
      exact ⟨ordinary, (A.childTariff v j hj ordinary internal).trans (ihc.1 bad)⟩
    have fail (bad : ¬ R.succeeds v s) : R.rate v * R.probes v ≤ R.charge v s := by
      obtain ⟨errors, sub, majority, wrong⟩ := A.median v s hs bad
      have earn (j : ℕ) (hj : j < R.probes v) :
          (if j ∈ errors then R.target v else 0) ≤ R.income v s j + R.credit v s j := by
        obtain ⟨creditNonneg, floorLe⟩ := A.probeBounds v s j hs hj
        obtain ⟨targetNonneg, slope, hc⟩ := A.positive v
        have full (p : R.target v ≤ R.income v s j + R.credit v s j) :
            (if j ∈ errors then R.target v else 0) ≤ R.income v s j + R.credit v s j := by
          split <;> first | exact p | exact targetNonneg.trans p
        cases A.quote v s j hs hj with
        | light t valid gain transfer =>
          by_cases passed : R.succeeds (R.child v j) t
          · obtain ⟨correct, incNonneg⟩ := gain passed
            have unmarked : j ∉ errors := fun h => correct (wrong j h)
            rw [ite_eq_right unmarked]
            exact add_nonneg incNonneg creditNonneg
          · obtain ⟨ordinary, debt⟩ := child j hj t valid passed
            have funded := le_of_mul_le_mul_left (debt.trans (transfer ordinary)) hc
            apply full
            linarith only [funded, floorLe]
        | heavy n width pivot nonneg unit valid chord transfer =>
          apply full
          apply block21_pivot_payment n width (fun k => R.charge (R.child v j) (pivot k))
            (fun k => R.succeeds (R.child v j) (pivot k)) slope hc creditNonneg floorLe
            nonneg unit (fun k hk => A.chargeNonneg _ _ (valid k hk)) chord
          · exact fun k hk hf => (child j hj _ (valid k hk) hf).2
          · rintro ⟨k, hk, hf⟩
            exact transfer (child j hj _ (valid k hk) hf).1
      have inc := Finset.sum_le_sum (s := Finset.range (R.probes v))
        (fun j hj => earn j (Finset.mem_range.mp hj))
      have count : (∑ j ∈ Finset.range (R.probes v), if j ∈ errors then R.target v else 0) =
          errors.card * R.target v := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
        simp
      rw [count] at inc
      have maj : (R.probes v : ℝ) ≤ 2*(errors.card : ℝ) := by exact_mod_cast majority
      have total : R.target v * R.probes v / 2 ≤
          ∑ j ∈ Finset.range (R.probes v), (R.income v s j+R.credit v s j) := by
        nlinarith only [inc, mul_le_mul_of_nonneg_left maj (A.positive v).1]
      exact (A.fee v s hs live).trans ((add_le_add le_rfl total).trans (A.telescope v s hs))
    refine ⟨fail, fun fresh => ?_⟩
    by_contra h
    exact (not_lt_of_ge (fail h)) (A.rootCap v s hs live fresh)

end
end LPBounds
