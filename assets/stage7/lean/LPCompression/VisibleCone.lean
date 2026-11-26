import Mathlib.Tactic

/-!
# Geometric consequences of the stronger LP label interface

For a nonnegative vector with positive maximum `M`, suppose every coordinate
at least `τ * M` is assigned the correct-side label, where `τ < 1`.  This
module proves the resulting maximum, support-hit, and normalized-section
properties.  It also proves the elementary approximation step underlying the
quarter-threshold test.

These are implications from explicit interface hypotheses.  The original
calibration algorithm, its implicit common scaling, its bounded row expansion,
and the opposing-slot midpoint lemma have NOT been imported or formalized here.
The mathematical connection to those source-paper guarantees is in
`notes/stage6/architecture_audit.md`.
-/

namespace LPCompression.VisibleCone

noncomputable section

variable {α : Type*}

/-- Correct-side labels contain every sufficiently large coordinate. -/
def VisibleCorrect (Z : Finset α) (v : α → ℝ) (M τ : ℝ) : Prop :=
  ∀ i, τ * M ≤ v i → i ∈ Z

/-- Every maximum coordinate receives the correct-side label. -/
theorem maximum_mem (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hM : 0 < M) (hτ : τ < 1) (hvisible : VisibleCorrect Z v M τ)
    {i : α} (hi : v i = M) : i ∈ Z := by
  apply hvisible i
  rw [hi]
  have h := mul_lt_mul_of_pos_right hτ hM
  linarith

/-- A wrong-side coordinate lies strictly below the visibility threshold. -/
theorem wrong_coordinate_lt (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hvisible : VisibleCorrect Z v M τ) {i : α} (hi : i ∉ Z) :
    v i < τ * M := by
  apply lt_of_not_ge
  intro h
  exact hi (hvisible i h)

/-- The correct-side set hits the positive support of every nonzero vector
to which the interface applies. -/
theorem positive_support_hit (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hM : 0 < M) (hτ : τ < 1) (hvisible : VisibleCorrect Z v M τ)
    (hmax : ∃ i, v i = M) :
    ∃ i ∈ Z, 0 < v i := by
  rcases hmax with ⟨i, hi⟩
  refine ⟨i, maximum_mem Z v M τ hM hτ hvisible hi, ?_⟩
  simpa only [hi] using hM

theorem correct_set_nonempty (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hM : 0 < M) (hτ : τ < 1) (hvisible : VisibleCorrect Z v M τ)
    (hmax : ∃ i, v i = M) : Z.Nonempty := by
  rcases positive_support_hit Z v M τ hM hτ hvisible hmax with ⟨i, hi, _⟩
  exact ⟨i, hi⟩

/-- In particular, a nonzero vector cannot have its whole positive support
inside the wrong-side label set. -/
theorem not_zero_on_correct_set (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hM : 0 < M) (hτ : τ < 1) (hvisible : VisibleCorrect Z v M τ)
    (hmax : ∃ i, v i = M) : ¬ (∀ i ∈ Z, v i = 0) := by
  intro hzero
  rcases positive_support_hit Z v M τ hM hτ hvisible hmax with ⟨i, hi, hpos⟩
  have hz := hzero i hi
  linarith

/-- The maximum is bounded by the total mass on correctly labeled coordinates. -/
theorem maximum_le_correct_sum (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hM : 0 < M) (hτ : τ < 1)
    (hvisible : VisibleCorrect Z v M τ) (hmax : ∃ i, v i = M) :
    M ≤ ∑ i ∈ Z, v i := by
  classical
  rcases hmax with ⟨i, hi⟩
  have himem := maximum_mem Z v M τ hM hτ hvisible hi
  calc
    M = v i := hi.symm
    _ ≤ ∑ j ∈ Z, v j := Finset.single_le_sum (fun j _ => hv j) himem

/-- The section with correct-side mass one has maximum at most one. -/
theorem normalized_maximum_le_one (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hM : 0 < M) (hτ : τ < 1)
    (hvisible : VisibleCorrect Z v M τ) (hmax : ∃ i, v i = M)
    (hnorm : (∑ i ∈ Z, v i) = 1) : M ≤ 1 := by
  have h := maximum_le_correct_sum Z v M τ hv hM hτ hvisible hmax
  simpa only [hnorm] using h

/-- Every coordinate of the normalized cone section is bounded by one. -/
theorem normalized_coordinate_le_one (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hM : 0 < M) (hτ : τ < 1)
    (hvisible : VisibleCorrect Z v M τ) (hmax : ∃ i, v i = M)
    (hupper : ∀ i, v i ≤ M) (hnorm : (∑ i ∈ Z, v i) = 1) (i : α) :
    v i ≤ 1 := by
  exact (hupper i).trans
    (normalized_maximum_le_one Z v M τ hv hM hτ hvisible hmax hnorm)

/-- Every wrong-side coordinate of that section is strictly below `τ`.
No positivity assumption on `τ` is hidden: if a wrong-side coordinate exists,
its nonnegativity and the strict threshold inequality imply `τ > 0`. -/
theorem normalized_wrong_coordinate_lt (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hM : 0 < M) (hτ : τ < 1)
    (hvisible : VisibleCorrect Z v M τ) (hmax : ∃ i, v i = M)
    (hnorm : (∑ i ∈ Z, v i) = 1) {i : α} (hi : i ∉ Z) :
    v i < τ := by
  have hwrong := wrong_coordinate_lt Z v M τ hvisible hi
  have hτpos : 0 < τ := by
    by_contra h
    have hn : τ ≤ 0 := le_of_not_gt h
    have hm : τ * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn hM.le
    linarith [hv i]
  have hMone := normalized_maximum_le_one Z v M τ hv hM hτ hvisible hmax hnorm
  calc
    v i < τ * M := hwrong
    _ ≤ τ * 1 := mul_le_mul_of_nonneg_left hMone hτpos.le
    _ = τ := mul_one τ

/-- The same normalized section is contained in the nonnegative unit box. -/
theorem normalized_section_in_box (Z : Finset α) (v : α → ℝ) (M τ : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hM : 0 < M) (hτ : τ < 1)
    (hvisible : VisibleCorrect Z v M τ) (hmax : ∃ i, v i = M)
    (hupper : ∀ i, v i ≤ M) (hnorm : (∑ i ∈ Z, v i) = 1) :
    ∀ i, 0 ≤ v i ∧ v i ≤ 1 := by
  intro i
  exact ⟨hv i, normalized_coordinate_le_one Z v M τ hv hM hτ
    hvisible hmax hupper hnorm i⟩

/-- A visibility margin survives a stated absolute approximation error. -/
theorem approximation_preserves_threshold (trueValue approximateValue δ θ : ℝ)
    (herror : |approximateValue - trueValue| ≤ δ)
    (hvisible : θ + δ ≤ trueValue) : θ ≤ approximateValue := by
  have hlower := (abs_le.mp herror).1
  linarith

theorem approximation_preserves_quarter (trueValue approximateValue δ : ℝ)
    (herror : |approximateValue - trueValue| ≤ δ)
    (hvisible : (1 / 4 : ℝ) + δ ≤ trueValue) :
    (1 / 4 : ℝ) ≤ approximateValue :=
  approximation_preserves_threshold trueValue approximateValue δ (1 / 4)
    herror hvisible

/-- A nearby returned vector in the test set supplies an actual threshold
witness.  The existence of such a vector is an explicit hypothesis. -/
theorem visible_true_coordinate_has_test_witness (K : Set (α → ℝ))
    (trueVector approximateVector : α → ℝ) (δ θ : ℝ) (i : α)
    (hK : approximateVector ∈ K)
    (herror : |approximateVector i - trueVector i| ≤ δ)
    (hvisible : θ + δ ≤ trueVector i) :
    ∃ y ∈ K, θ ≤ y i := by
  exact ⟨approximateVector, hK,
    approximation_preserves_threshold (trueVector i) (approximateVector i)
      δ θ herror hvisible⟩

end

end LPCompression.VisibleCone
