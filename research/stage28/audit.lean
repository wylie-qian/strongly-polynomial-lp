import LPBounds.FundedCharge24
import Mathlib.Tactic

namespace Stage28Audit

/-- An account reserves the guaranteed child return before sending the rest. -/
theorem reserveAtBoundary (c f w : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hw : 0 ≤ w) :
    0 ≤ (1-c+c*f)*w ∧ 0 ≤ c*(1-f)*w ∧
      (1-c+c*f)*w + c*(1-f)*w = w := by
  exact ⟨mul_nonneg (add_nonneg (sub_nonneg.mpr hc') (mul_nonneg hc hf)) hw,
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hf')) hw, by ring⟩

/-- A lower bound on each payment multiplies over all actual child calls. -/
theorem dormantFloor {ι : Type*} (s : Finset ι) (ret : ι → ℝ) (c f : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hf : 0 ≤ f) (hr : ∀ i ∈ s, f ≤ ret i) :
    (1-c+c*f)^s.card ≤ ∏ i ∈ s, (1-c+c*ret i) := by
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro i hi
    exact add_nonneg (sub_nonneg.mpr hc') (mul_nonneg hc hf)
  · intro i hi
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hr i hi) hc) _

/-- The centered log return pays the entire improvement above the floor. -/
theorem centeredDormant (c b f μ : ℝ) (hc : 0 < c) (hc' : c ≤ 1)
    (hb : 0 < b) (hf : 0 < f) (hμ : 0 < μ) :
    Real.log (c*f/b) + Real.log (μ/f) ≤ Real.log ((1-c+c*μ)/b) := by
  rw [← Real.log_mul (by positivity : c*f/b ≠ 0) (by positivity : μ/f ≠ 0)]
  have cancel : c*f/b*(μ/f) = c*μ/b := by field_simp
  rw [cancel]
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sub_nonneg.mpr hc')) hb.le

/-- A measurable bound on high-density cash yields a lower charge at the parent. -/
theorem observedCashCharge (lo hi x h u d : ℝ) (horder : lo ≤ hi) (hcap : h ≤ u*d) :
    hi*x-(hi-lo)*(u*d) ≤ hi*(x-h)+lo*h := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr horder) (sub_nonneg.mpr hcap)]

/-- Clipping a density between a floor and a cap controls either edge direction. -/
theorem clippedDensity (p cap β q : ℝ) (hp : 0 ≤ p) (hle : p ≤ cap)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hq : 0 < q) :
    β*p/q ≤ min p (β*cap)/q ∧ min p (β*cap)/q ≤ β*cap/q := by
  constructor
  · apply div_le_div_of_nonneg_right _ hq.le
    exact le_min (by simpa using mul_le_mul_of_nonneg_right hβ' hp)
      (mul_le_mul_of_nonneg_left hle hβ)
  · exact div_le_div_of_nonneg_right (min_le_right ..) hq.le

/-- Any specified hit set can lose at most the global clipped mass. -/
theorem clippedHit {ι : Type*} (all hit : Finset ι) (sub : hit ⊆ all)
    (p kept : ι → ℝ) (leOrig : ∀ i ∈ all, kept i ≤ p i) (norm : ∑ i ∈ all, p i = 1)
    (q : ℝ) (hq : 0 < q) (hqsum : ∑ i ∈ all, kept i = q) :
    ((∑ i ∈ hit, p i)-(1-q))/q ≤ (∑ i ∈ hit, kept i)/q := by
  have hl := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p i-kept i) sub
    (fun i hi _ => sub_nonneg.mpr (leOrig i hi))
  simp only [Finset.sum_sub_distrib, norm, hqsum] at hl
  exact div_le_div_of_nonneg_right (by linarith only [hl]) hq.le

private def bitWeight (b : Bool) : ℝ := if b then 1 else 0

/-- A star's weight on the selected left/right rectangle is recoverable from three cuts. -/
theorem rectangleCuts {ι : Type*} (s : Finset ι) (left right : ι → Bool) (w : ι → ℝ) :
    (∑ i ∈ s, w i * bitWeight (left i)) + (∑ i ∈ s, w i * bitWeight (right i)) -
      (∑ i ∈ s, w i * bitWeight (left i != right i)) =
      2 * ∑ i ∈ s, w i * bitWeight (left i && right i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases left i <;> cases right i <;> simp [bitWeight]
  ring

/-- For every old maximizing slot, the finite utility difference is at most
its signed displacement. This holds for all ties, including the outside slot. -/
theorem finiteDifferenceAtWinner {ι : Type*} (s : Finset ι) (ne : s.Nonempty)
    (score displacement : ι → ℝ) (i : ι) (hi : i ∈ s)
    (wins : score i = s.sup' ne score) :
    s.sup' ne score - s.sup' ne (fun j => score j - displacement j) ≤ displacement i := by
  have next := Finset.le_sup' (fun j => score j - displacement j) hi
  linarith only [wins, next]

/-- A true demand within one unit at the proposed price inherits its feedback
from either the large displacement or the two-unit calibrated band. -/
theorem transferredLabelBand {old actual top : ℤ} (near : top-1 ≤ old)
    (largest : actual ≤ top) (far correct : Prop)
    (wrongFar : far → ¬correct → old+1 < actual)
    (movesOne : ¬far → old-1 ≤ actual)
    (calibrated : top-2 ≤ actual → correct) : correct := by
  by_cases h : far
  · by_contra wrong
    have jump := wrongFar h wrong
    omega
  · have small := movesOne h
    exact calibrated (by omega)

private def twoLevelUtility (w d : ℝ) := (1-w)*max 0 (d-1)+w*max 0 d

/-- Below the outside option, one feedback step can lose only the weak share. -/
theorem mildLossBelowZero (w before after : ℝ) (hw : 0 ≤ w)
    (hb : before ≤ 0) (ha : after ≤ before+1) :
    -w ≤ twoLevelUtility w before - twoLevelUtility w after := by
  have h : max 0 after ≤ 1 := max_le (by norm_num) (by linarith)
  simp only [twoLevelUtility, max_eq_left (show before-1 ≤ 0 by linarith),
    max_eq_left hb, max_eq_left (show after-1 ≤ 0 by linarith), mul_zero, zero_add]
  linarith only [mul_le_mul_of_nonneg_left h hw]

/-- A strong hit that decreases the top demand by one earns the full unit. -/
theorem strongHitPaysOne (w top : ℝ) (ht : 2 ≤ top) :
    twoLevelUtility w top - twoLevelUtility w (top-1) = 1 := by
  simp only [twoLevelUtility, max_eq_right (show 0 ≤ top by linarith),
    max_eq_right (show 0 ≤ top-1 by linarith), max_eq_right (show 0 ≤ top-1-1 by linarith)]
  ring

/-- Strict valid votes stop the search; zero prices use the same error budget. -/
theorem strictVotes {n K : ℕ} (signed : Fin n → ℤ)
    (few : (Finset.univ.filter fun i => signed i ≤ 0).card ≤ K) :
    (Finset.univ.filter fun i => signed i < 0).card ≤ K ∧
      (2*K+1 ≤ n → K+1 ≤ (Finset.univ.filter fun i => 0 < signed i).card) := by
  classical
  constructor
  · refine (Finset.card_le_card ?_).trans few
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩
  · intro hn
    have count := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => signed i ≤ 0)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at count
    omega

private def credit (a q : ℚ) := q/a

theorem mixedSchedule :
    let q : ℚ := 29.381000001
    let t : ℚ := 43.381000001
    let e : ℚ := 0.000001
    1 < credit 29.381 q ∧ (7*q)/205667001 ≤ e ∧ 4+q = 33.381000001 ∧
    2+(4+q)+(7+e) ≤ t ∧ 2+(4+q)+8 = t ∧
    (89/4 : ℚ) ≤ t ∧ (81/4 : ℚ) < 23 ∧ 44.517903778-t = 1.136903777 := by
  norm_num [credit]

theorem marketBitSchedule :
    let q : ℚ := 28.435513275
    let t : ℚ := 43.435514275
    let e : ℚ := 0.000001
    1 < credit 29.381 q + credit 31.075 1 ∧
    7*q/199048593 ≤ e ∧ (6/6000000 : ℚ) = e ∧ 5+q = 33.435513275 ∧
    2+(4+q)+(9+e) = t ∧ 2+(5+q)+(8+e) = t ∧ 2+(5+q)+8 ≤ t ∧
    (89/4 : ℚ) ≤ t ∧ 44.793423541-t = 1.357909266 ∧ t+1 < 44.793423541 := by
  norm_num [credit]

#print axioms reserveAtBoundary
#print axioms dormantFloor
#print axioms centeredDormant
#print axioms observedCashCharge
#print axioms clippedDensity
#print axioms clippedHit
#print axioms rectangleCuts
#print axioms finiteDifferenceAtWinner
#print axioms transferredLabelBand
#print axioms mildLossBelowZero
#print axioms strongHitPaysOne
#print axioms strictVotes
#print axioms mixedSchedule
#print axioms marketBitSchedule

end Stage28Audit
