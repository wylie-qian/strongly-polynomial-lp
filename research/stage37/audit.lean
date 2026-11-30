import Stage36Audit
import LPBounds.CalibrationPrecision

/-!
Stage37: the capped-coverage objective is connected to the actual paired
short chart. Orthogonality, exclusion of simultaneous coverage, and the
bounded-coefficient perturbation witness are proved, not supplied as final
label conclusions. No complexity improvement is asserted by this module.
-/

namespace Stage37Audit

open scoped BigOperators
open LPBounds
noncomputable section

private theorem boxProductLower (a b ε : ℝ) (hε : 0 ≤ ε)
    (ha : -ε ≤ a ∧ a ≤ 2) (hb : -ε ≤ b ∧ b ≤ 2) :
    -(2 * ε) ≤ a * b := by
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · nlinarith [mul_nonneg ha0 hb0]
    · have h := mul_nonneg (sub_nonneg.mpr ha.2) (neg_nonneg.mpr (le_of_not_ge hb0))
      nlinarith
  · have h := mul_nonneg (neg_nonneg.mpr (le_of_not_ge ha0)) (sub_nonneg.mpr hb.2)
    nlinarith

/-- Orthogonality and the actual coordinate box bound each positive paired
product. The sum estimate is proved internally from all other coordinates. -/
theorem orthogonalCoordinateBound {I : Type*} [Fintype I]
    (a b : I → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : ∀ j, -ε ≤ a j ∧ a j ≤ 2)
    (hb : ∀ j, -ε ≤ b j ∧ b j ≤ 2)
    (horth : ∑ j, a j * b j = 0) (i : I) :
    a i * b i ≤ (Fintype.card I : ℝ) * (2 * ε) := by
  classical
  have hsum : (∑ j : I, ((if j = i then a i * b i else 0) - 2 * ε)) ≤
      ∑ j, a j * b j := by
    apply Finset.sum_le_sum
    intro j _hj
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
      linarith
    · simpa [hji] using boxProductLower (a j) (b j) ε hε (ha j) (hb j)
  have heq : (∑ j : I, ((if j = i then a i * b i else 0) - 2 * ε)) =
      a i * b i - (Fintype.card I : ℝ) * (2 * ε) := by
    simp [Finset.sum_sub_distrib]
  rw [heq, horth] at hsum
  linarith

/-- Both coverage variables at one physical coordinate cannot reach one half.
The orthogonal short chart, its box, and the actual coverage inequalities
are the input; a positive product contradiction is derived in the proof. -/
theorem pairedCoverageExclusive {I : Type*} [Fintype I]
    (a b vp vm : I → ℝ) (ε τ : ℝ) (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hsmall : 4 * ε ≤ τ)
    (hgap : 32 * (Fintype.card I : ℝ) * ε < τ ^ 2)
    (ha : ∀ j, -ε ≤ a j ∧ a j ≤ 2)
    (hb : ∀ j, -ε ≤ b j ∧ b j ≤ 2)
    (horth : ∑ j, a j * b j = 0)
    (hp : ∀ j, τ * vp j ≤ a j + ε)
    (hm : ∀ j, τ * vm j ≤ b j + ε) (i : I) :
    ¬ ((1 / 2 : ℝ) ≤ vp i ∧ (1 / 2 : ℝ) ≤ vm i) := by
  rintro ⟨hvp, hvm⟩
  have hp' := mul_le_mul_of_nonneg_left hvp hτ.le
  have hm' := mul_le_mul_of_nonneg_left hvm hτ.le
  have hap : τ / 4 ≤ a i := by linarith [hp i]
  have hbp : τ / 4 ≤ b i := by linarith [hm i]
  have ht : 0 ≤ τ / 4 := by positivity
  have hprod := mul_le_mul hap hbp ht (ht.trans hap)
  have hbound := orthogonalCoordinateBound a b ε hε ha hb horth i
  nlinarith

/-- The chosen polynomial precision gives the strict exclusion margin. -/
theorem coveragePrecisionMargins (n : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτone : τ ≤ 1) :
    let ε := τ ^ 2 / (256 * ((n : ℝ) + 1))
    0 ≤ ε ∧ ε ≤ 1 ∧ 4 * ε ≤ τ ∧ 32 * (n : ℝ) * ε < τ ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < 256 * ((n : ℝ) + 1) := by positivity
  have hs : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hsone : τ ^ 2 ≤ τ := by nlinarith
  have hsmall : 4 * (τ ^ 2 / (256 * ((n : ℝ) + 1))) ≤ τ := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hn hτ.le]
  have hgap : 32 * (n : ℝ) * (τ ^ 2 / (256 * ((n : ℝ) + 1))) < τ ^ 2 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hd).mpr
    nlinarith [mul_nonneg hn hs.le]
  exact ⟨by positivity, by linarith, hsmall, hgap⟩

/-- Candidate vectors are actual bounded-coefficient combinations in the
short matrix, with the same coordinate box as the executable coverage LP. -/
def ChartCandidates {J S : Type*} [Fintype J]
    (B : J → S → ℝ) (ε : ℝ) : Set (S → ℝ) :=
  {y | ∃ c : J → ℝ, (∀ j, |c j| ≤ 1) ∧
    y = calibrationCombination B c ∧ ∀ s, -ε ≤ y s ∧ y s ≤ 2}

theorem chartCandidatesConvex {J S : Type*} [Fintype J]
    (B : J → S → ℝ) (ε : ℝ) : Convex ℝ (ChartCandidates B ε) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨c, hc, rfl, hcx⟩
  rcases hy with ⟨d, hd, rfl, hdy⟩
  refine ⟨fun j => a * c j + b * d j, ?_, ?_, ?_⟩
  · intro j
    calc
      |a * c j + b * d j| ≤ |a * c j| + |b * d j| := abs_add_le _ _
      _ = a * |c j| + b * |d j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hc j) ha)
        (mul_le_mul_of_nonneg_left (hd j) hb)
      _ = 1 := by linarith
  · ext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, calibrationCombination]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, add_mul, mul_assoc]
  · intro s
    change -ε ≤ a * calibrationCombination B c s + b * calibrationCombination B d s ∧
      a * calibrationCombination B c s + b * calibrationCombination B d s ≤ 2
    have hcl := mul_le_mul_of_nonneg_left (hcx s).1 ha
    have hdl := mul_le_mul_of_nonneg_left (hdy s).1 hb
    have hcu := mul_le_mul_of_nonneg_left (hcx s).2 ha
    have hdu := mul_le_mul_of_nonneg_left (hdy s).2 hb
    constructor <;> nlinarith

/-- An actual true unit-box combination gives a feasible short-chart witness.
The entry-error sum is inherited from the formal calibration theorem, and
membership and the strong-coordinate inequality are constructed here. -/
theorem chartPerturbationWitness {J S : Type*} [Fintype J]
    (B T : J → S → ℝ) (c : J → ℝ) (ε δ θ : ℝ)
    (hc : ∀ j, |c j| ≤ 1) (hentry : ∀ j s, |B j s - T j s| ≤ δ)
    (hbudget : (Fintype.card J : ℝ) * δ ≤ ε) (he : ε ≤ 1)
    (htrue : ∀ s, 0 ≤ calibrationCombination T c s ∧ calibrationCombination T c s ≤ 1)
    (s : S) (hstrong : θ ≤ calibrationCombination T c s) :
    calibrationCombination B c ∈ ChartCandidates B ε ∧
      θ ≤ calibrationCombination B c s + ε := by
  have herr : ∀ t, |calibrationCombination B c t - calibrationCombination T c t| ≤ ε := by
    intro t
    exact (calibration_combination_error B T c δ hc hentry t).trans hbudget
  constructor
  · refine ⟨c, hc, rfl, ?_⟩
    intro t
    obtain ⟨hl, hu⟩ := abs_le.mp (herr t)
    constructor <;> linarith [(htrue t).1, (htrue t).2]
  · linarith [(abs_le.mp (herr s)).1]

/-- The actual paired matrix built from one short tail G. True slots carry
[I|G] and false slots carry [-Gᵀ|I]; the two coefficient blocks are separate. -/
def pairedBasis {P M : Type*} [DecidableEq P] [DecidableEq M]
    (G : P → M → ℝ) : (P ⊕ M) → (Bool × (P ⊕ M)) → ℝ
  | Sum.inl i, (true, Sum.inl k) => if i = k then 1 else 0
  | Sum.inl i, (true, Sum.inr j) => G i j
  | Sum.inr j, (false, Sum.inl i) => -G i j
  | Sum.inr j, (false, Sum.inr k) => if j = k then 1 else 0
  | _, _ => 0

/-- Every coefficient vector in the actual paired short matrix is orthogonal
across paired slots. No orthogonality premise is used. -/
theorem pairedBasisOrthogonal {P M : Type*} [Fintype P] [Fintype M]
    [DecidableEq P] [DecidableEq M] (G : P → M → ℝ) (c : (P ⊕ M) → ℝ) :
    ∑ x : P ⊕ M, calibrationCombination (pairedBasis G) c (true, x) *
      calibrationCombination (pairedBasis G) c (false, x) = 0 := by
  classical
  have h1 : ∀ i, calibrationCombination (pairedBasis G) c (true, Sum.inl i) = c (Sum.inl i) := by
    intro i
    simp [calibrationCombination, pairedBasis, Fintype.sum_sum_type, mul_ite]
  have h2 : ∀ j, calibrationCombination (pairedBasis G) c (true, Sum.inr j) =
      ∑ i, c (Sum.inl i) * G i j := by
    intro j
    simp [calibrationCombination, pairedBasis, Fintype.sum_sum_type]
  have h3 : ∀ i, calibrationCombination (pairedBasis G) c (false, Sum.inl i) =
      -(∑ j, c (Sum.inr j) * G i j) := by
    intro i
    simp [calibrationCombination, pairedBasis, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  have h4 : ∀ j, calibrationCombination (pairedBasis G) c (false, Sum.inr j) = c (Sum.inr j) := by
    intro j
    simp [calibrationCombination, pairedBasis, Fintype.sum_sum_type, mul_ite]
  have hid : (∑ i, c (Sum.inl i) * (∑ j, c (Sum.inr j) * G i j)) =
      ∑ j, (∑ i, c (Sum.inl i) * G i j) * c (Sum.inr j) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _hj
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [Fintype.sum_sum_type]
  simp only [h1, h2, h3, h4, mul_neg, Finset.sum_neg_distrib]
  rw [hid]
  ring

/-- Main bridge: an actual nonnegative true-chart witness, expressed in a
unit-pivot basis, forces the correct sign from the optimum of the one short
coverage LP. The short paired matrix, candidate convexity, perturbation
witness, saturation, and impossibility of simultaneous coverage are all
combined here. The source circuit-to-normalized-witness construction and
the numerical optimizer remain outside this theorem. -/
theorem roundedChartLabel {P M : Type*} [Fintype P] [Fintype M]
    [DecidableEq P] [DecidableEq M]
    (G : P → M → ℝ)
    (T : (P ⊕ M) → (Bool × (P ⊕ M)) → ℝ)
    (pivot : (P ⊕ M) → (Bool × (P ⊕ M))) (c : (P ⊕ M) → ℝ)
    (y v : (Bool × (P ⊕ M)) → ℝ) (ε δ τ : ℝ)
    (hτ : 0 < τ) (hτone : τ ≤ 1)
    (heq : ε = τ ^ 2 / (256 * ((Fintype.card (P ⊕ M) : ℝ) + 1)))
    (hidentity : ∀ j k, T j (pivot k) = if j = k then 1 else 0)
    (hentry : ∀ j s, |pairedBasis G j s - T j s| ≤ δ)
    (hbudget : (Fintype.card (P ⊕ M) : ℝ) * δ ≤ ε)
    (htrue : ∀ s, 0 ≤ calibrationCombination T c s ∧ calibrationCombination T c s ≤ 1)
    (hcurrent : Stage36Audit.CoverageFeasible (ChartCandidates (pairedBasis G) ε) ε τ y v)
    (hoptimal : ∀ y' v',
      Stage36Audit.CoverageFeasible (ChartCandidates (pairedBasis G) ε) ε τ y' v' →
      (∑ s, v' s) ≤ ∑ s, v s)
    (side : Bool) (i : P ⊕ M)
    (hstrong : τ * ((Fintype.card (Bool × (P ⊕ M)) : ℝ) + 1) ≤
      calibrationCombination T c (side, i)) :
    if side then (1 / 2 : ℝ) ≤ v (true, i) else v (true, i) < (1 / 2 : ℝ) := by
  classical
  have hmarg : 0 ≤ ε ∧ ε ≤ 1 ∧ 4 * ε ≤ τ ∧
      32 * (Fintype.card (P ⊕ M) : ℝ) * ε < τ ^ 2 := by
    rw [heq]
    exact coveragePrecisionMargins (Fintype.card (P ⊕ M)) τ hτ hτone
  have hc : ∀ j, |c j| ≤ 1 := by
    apply calibration_identity_coeffs T pivot c hidentity
    intro s
    apply abs_le.mpr
    constructor <;> linarith [(htrue s).1, (htrue s).2]
  obtain ⟨hw, hsw⟩ := chartPerturbationWitness (pairedBasis G) T c ε δ
    (τ * ((Fintype.card (Bool × (P ⊕ M)) : ℝ) + 1))
    hc hentry hbudget hmarg.2.1 htrue (side, i) hstrong
  have hfloor : ∀ z ∈ ChartCandidates (pairedBasis G) ε, ∀ s, -ε ≤ z s := by
    intro z hz s
    obtain ⟨d, _hd, _hz, hbox⟩ := hz
    exact (hbox s).1
  have hsat : v (side, i) = 1 :=
    Stage36Audit.coverageOptimumSaturates (ChartCandidates (pairedBasis G) ε) ε τ
      (chartCandidatesConvex (pairedBasis G) ε) hfloor y v hcurrent hoptimal
      (side, i) (calibrationCombination (pairedBasis G) c) hw hsw
  obtain ⟨d, _hd, hy, hbox⟩ := hcurrent.1
  have horth : ∑ x : P ⊕ M, y (true, x) * y (false, x) = 0 := by
    rw [hy]
    exact pairedBasisOrthogonal G d
  have hex := pairedCoverageExclusive
    (fun x => y (true, x)) (fun x => y (false, x))
    (fun x => v (true, x)) (fun x => v (false, x))
    ε τ hmarg.1 hτ hmarg.2.2.1 hmarg.2.2.2
    (fun x => hbox (true, x)) (fun x => hbox (false, x)) horth
    (fun x => (hcurrent.2 (true, x)).2.2)
    (fun x => (hcurrent.2 (false, x)).2.2) i
  cases side with
  | false =>
    change v (true, i) < (1 / 2 : ℝ)
    apply lt_of_not_ge
    intro hbad
    exact hex ⟨hbad, by rw [hsat]; norm_num⟩
  | true =>
    change (1 / 2 : ℝ) ≤ v (true, i)
    rw [hsat]
    norm_num

end
end Stage37Audit

#print axioms Stage37Audit.orthogonalCoordinateBound
#print axioms Stage37Audit.pairedCoverageExclusive
#print axioms Stage37Audit.coveragePrecisionMargins
#print axioms Stage37Audit.chartCandidatesConvex
#print axioms Stage37Audit.chartPerturbationWitness
#print axioms Stage37Audit.pairedBasisOrthogonal
#print axioms Stage37Audit.roundedChartLabel
