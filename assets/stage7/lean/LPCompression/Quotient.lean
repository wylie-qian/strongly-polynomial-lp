import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the common translation from expert guesses

The algebraic quotient and its exact fiber multiplicity are formalized here.
The dynamic arrangement construction and the fixed-dimensional lattice-point
counting algorithm remain separate proof obligations.
-/

namespace LPCompression

set_option autoImplicit false

theorem utility_difference_coordinates (b₀ b h price : ℝ) :
    b - (b₀ - h) - price = (b - b₀) + h - price := by
  ring

theorem utility_common_translation (b₀ b h price shift : ℝ) :
    (b + shift) - ((b₀ + shift) - h) - price = b - (b₀ - h) - price := by
  ring

/-- Pointwise identical utilities have identical full sets of maximizers,
including every tie. -/
theorem identical_utilities_preserve_all_ties {ι : Type*} (u v : ι → ℝ)
    (huv : ∀ i, u i = v i) (i : ι) :
    (∀ j, u j ≤ u i) ↔ (∀ j, v j ≤ v i) := by
  simp only [huv]

/-- Include the difference `0` in `differences` to encode the `b₀` bound too. -/
def validOffset (R : ℤ) (differences : Finset ℤ) (a : ℤ) : Prop :=
  ∀ d ∈ differences, -R ≤ a + d ∧ a + d ≤ R

theorem validOffset_iff_interval (R : ℤ) (differences : Finset ℤ)
    (hne : differences.Nonempty) (a : ℤ) :
    validOffset R differences a ↔
      -R - differences.min' hne ≤ a ∧ a ≤ R - differences.max' hne := by
  constructor
  · intro h
    have hlo := (h _ (differences.min'_mem hne)).1
    have hhi := (h _ (differences.max'_mem hne)).2
    constructor <;> omega
  · rintro ⟨hlo, hhi⟩ d hd
    have hmin := differences.min'_le d hd
    have hmax := differences.le_max' d hd
    constructor <;> omega

/-- Exact number of admissible offsets.  `Int.toNat` returns zero when the
range is empty, so this formula includes all boundary and empty cases. -/
theorem offset_interval_card (R lo hi : ℤ) :
    (Finset.Icc (-R - lo) (R - hi)).card = (2*R+1-(hi-lo)).toNat := by
  rw [Int.card_Icc]
  congr 1
  ring

theorem quotient_fiber_card (R : ℤ) (differences : Finset ℤ)
    (hne : differences.Nonempty) :
    (Finset.Icc (-R - differences.min' hne) (R - differences.max' hne)).card =
      (2*R+1-(differences.max' hne-differences.min' hne)).toNat := by
  exact offset_interval_card R _ _

end LPCompression
