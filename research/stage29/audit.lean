import LPBounds.FundedCharge24
import Mathlib.Tactic

namespace Stage29Audit

/-- A sum in the external span forces both children's partial sums into
their respective interfaces. The input cones may be arbitrary subsets. -/
theorem interfaceSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U V W : Submodule ℝ E) (P Q : Set E) (hP : P ⊆ U) (hQ : Q ⊆ V)
    (w : E) (hw : w ∈ W) :
    (∃ a ∈ P, ∃ b ∈ Q, a+b=w) ↔
    (∃ a ∈ P, a ∈ V ⊔ W ∧ ∃ b ∈ Q, b ∈ U ⊔ W ∧ a+b=w) := by
  constructor
  · rintro ⟨a, ha, b, hb, sum⟩
    refine ⟨a, ha, ?_, b, hb, ?_, sum⟩
    · apply Submodule.mem_sup.mpr
      exact ⟨-b, V.neg_mem (hQ hb), w, hw, by rw [← sum]; abel⟩
    · apply Submodule.mem_sup.mpr
      exact ⟨-a, U.neg_mem (hP ha), w, hw, by rw [← sum]; abel⟩
  · rintro ⟨a, ha, _, b, hb, _, sum⟩
    exact ⟨a, ha, b, hb, sum⟩

/-- Target normalization reduces nonnegative homogeneous feasibility to
one exact cone membership query on all the other raw columns. -/
theorem pinnedColumn {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (col : ι → E) (h : E) :
    (∃ v : ι → ℝ, ∃ t : ℝ, 0 < t ∧ (∀ i ∈ s, 0 ≤ v i) ∧
      t • h + ∑ i ∈ s, v i • col i = 0) ↔
    (∃ u : ι → ℝ, (∀ i ∈ s, 0 ≤ u i) ∧ ∑ i ∈ s, u i • col i = -h) := by
  constructor
  · rintro ⟨v, t, ht, hv, heq⟩
    refine ⟨fun i => t⁻¹ * v i, fun i hi => mul_nonneg (inv_nonneg.mpr ht.le) (hv i hi), ?_⟩
    have hsum : ∑ i ∈ s, v i • col i = -(t • h) := by
      exact eq_neg_of_add_eq_zero_right heq
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hsum, smul_neg, ← mul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  · rintro ⟨u, hu, heq⟩
    exact ⟨u, 1, by norm_num, hu, by rw [one_smul, heq, add_neg_cancel]⟩

/-- Cutting along a raw null direction can remove one supported entry and
retains coordinatewise nonnegativity at every other entry. -/
theorem circuitElimination (u d bound : ℝ) (hu : 0 ≤ u) (hbound : 0 ≤ bound)
    (ht : 0 < d → bound ≤ u/d) : 0 ≤ u-bound*d := by
  by_cases hd : 0 < d
  · exact sub_nonneg.mpr ((le_div_iff₀ hd).mp (ht hd))
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hbound (le_of_not_gt hd)).trans hu)

/-- A calibrated band of radius twice the integer displacement suffices
to lower every true circuit maximum by that displacement. -/
theorem correctedMaximum {ι : Type*} (s : Finset ι) (ne : s.Nonempty)
    (score step : ι → ℤ) (a b : ℤ) (ha : 0 ≤ a)
    (top : s.sup' ne score = b)
    (bound : ∀ i ∈ s, -a ≤ step i)
    (right : ∀ i ∈ s, b-2*a ≤ score i → step i = a) :
    s.sup' ne (fun i => score i-step i) = b-a := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    have upper : score i ≤ b := top ▸ Finset.le_sup' score hi
    by_cases h : b-2*a ≤ score i
    · rw [right i hi h]
      omega
    · have := bound i hi
      omega
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' ne score
    have eqv : score i = b := by omega
    have hs := right i hi (show b-2*a ≤ score i by omega)
    have hle := Finset.le_sup' (fun j => score j-step j) hi
    omega

/-- A strict failure of the corrected integer return also fails the
inherited light-child threshold; an unhit menu then has only the exit. -/
theorem shiftedLightMiss (mx t best : ℤ)
    (failed : t < mx-1) (miss : best ≤ t) :
    t+1 < mx ∧ best-t-1 < 0 := by omega

/-- The two exits can use different historical pivot values. Comparing
the two signed ranks gives the correct weak test, including exact ties. -/
theorem rankSevenCycle (leftItem leftPivot ab bc cd de ef rightItem rightPivot : ℤ)
    (rank : ℤ → ℕ) (left right : ℤ)
    (hL : left = leftItem + ab + bc + cd)
    (hR : right = de + ef + rightItem + rightPivot + leftPivot)
    (ordered : rank (-right) ≤ rank left ↔ -right ≤ left) :
    rank (-right) ≤ rank left ↔
      0 ≤ (leftItem+leftPivot) + ab + bc + cd + de + ef + (rightItem+rightPivot) := by
  rw [ordered, hL, hR]
  omega

/-- An order table must assign a common rank at a tie, including
near-cancellation of two wide half-sums. -/
theorem rankCycleTie (L T : ℤ) (rank : ℤ → ℕ)
    (onKeys : rank L = rank (-T) ↔ L = -T) :
    rank L = rank (-T) ↔ L+T = 0 := by rw [onKeys]; omega

/-- Stable accepted prices telescope over the actual tightening events,
regardless of the factor gained on each individual split. -/
theorem actualLogCharge (d : ℕ → ℝ) (len : ℕ) :
    ∑ j ∈ Finset.range len, (d j - d (j+1)) = d 0 - d len := by
  induction len with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Direct kernel check of the six-slot depth exponent at the actual
boost and mass. The integer-power comparison uses no floating point. -/
theorem sixSlotNormalRate :
    let z : ℝ := 101760599/50000000
    let δ : ℝ := 1288779/10000000
    let g := z/(1+(z^2-1)*δ)
    Real.log 51901 / Real.log g < 29296/1000 := by
  dsimp
  set g : ℝ := (101760599/50000000)/(1+((101760599/50000000)^2-1)*(1288779/10000000))
  have hg : 1 < g := by norm_num [g]
  have hl : (1973 : ℝ)/1362 ≤ g := by norm_num [g]
  have hi : (51901 : ℕ)^125 * 1362^3662 < 1973^3662 := by decide +kernel
  have hr : (51901 : ℝ)^125 * 1362^3662 < 1973^3662 := by exact_mod_cast hi
  have hp : (51901 : ℝ)^125 < ((1973 : ℝ)/1362)^3662 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact hr
  have ha : (51901 : ℝ)^125 < g^3662 := hp.trans_le (pow_le_pow_left₀ (by positivity) hl _)
  have ht := Real.log_lt_log (by positivity : (0 : ℝ) < 51901^125) ha
  rw [Real.log_pow, Real.log_pow] at ht
  apply (div_lt_iff₀ (Real.log_pos hg)).mpr
  norm_num only [Nat.cast_ofNat] at ht
  linarith

/-- Doubly checked exact prefix arithmetic, with strict depth credit
and a fixed number of local blocks. -/
theorem blockBudget :
    let a : ℚ := 29296/1000
    let q : ℚ := 29296000001/1000000000
    let ell := q/205072001
    let eps : ℚ := 1/1000000
    q/a > 1 ∧ 7*ell ≤ eps ∧ 8+4*ell ≤ 8+eps ∧ 7+6*ell ≤ 7+eps ∧
      4+q = 33296000001/1000000000 := by norm_num

theorem mixedSchedule :
    let q : ℚ := 29296000001/1000000000
    let cost : ℚ := max (89/4) (2+4+q+max (7+1/1000000) 8)
    cost = 43296000001/1000000000 ∧
      43381000001/1000000000 - cost = 85/1000 ∧
      (81/4 : ℚ) < 23 := by norm_num

theorem explicitSchedule :
    let q : ℚ := 29296000001/1000000000
    let cost : ℚ := max (89/4) (2+4+q+max (8+1/1000000) 8)
    cost = 43296001001/1000000000 ∧
      43435514275/1000000000 - cost = 139513274/1000000000 ∧
      (81/4 : ℚ) < 23 := by norm_num

#print axioms interfaceSum
#print axioms pinnedColumn
#print axioms circuitElimination
#print axioms correctedMaximum
#print axioms shiftedLightMiss
#print axioms rankSevenCycle
#print axioms rankCycleTie
#print axioms actualLogCharge
#print axioms sixSlotNormalRate
#print axioms blockBudget
#print axioms mixedSchedule
#print axioms explicitSchedule

end Stage29Audit
