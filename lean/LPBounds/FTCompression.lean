import Mathlib.Tactic

/-!
# Stage 38: the exact sign interface of Frank--Tardos peeling

These lemmas prove the residual-to-linear-form error bound and the dominance
of a nonzero integer digit at a positive scale. They do not formalize LLL,
the Python execution trace, or termination of the complete compressor.
-/

namespace LPBounds.FTCompression

open scoped BigOperators

theorem bounded_form_error {I : Type*} [Fintype I]
    (b : I → ℤ) (r : I → ℝ) (M E : ℝ)
    (hM : (∑ i, |(b i : ℝ)|) ≤ M) (hE : 0 ≤ E)
    (hr : ∀ i, |r i| ≤ E) :
    |∑ i, (b i : ℝ) * r i| ≤ M * E := by
  calc
    |∑ i, (b i : ℝ) * r i| ≤ ∑ i, |(b i : ℝ) * r i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(b i : ℝ)| * |r i| := by simp only [abs_mul]
    _ ≤ ∑ i, |(b i : ℝ)| * E :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _))
    _ = (∑ i, |(b i : ℝ)|) * E := (Finset.sum_mul _ _ _).symm
    _ ≤ M * E := mul_le_mul_of_nonneg_right hM hE

theorem positive_integer_digit_dominates (k : ℤ) (scale error : ℝ)
    (hk : 0 < k) (hs : 0 < scale) (he : |error| < scale) :
    0 < scale * (k : ℝ) + error := by
  have hk1 : (1 : ℤ) ≤ k := hk
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hlow : -scale < error := (abs_lt.mp he).1
  nlinarith

theorem negative_integer_digit_dominates (k : ℤ) (scale error : ℝ)
    (hk : k < 0) (hs : 0 < scale) (he : |error| < scale) :
    scale * (k : ℝ) + error < 0 := by
  have h := positive_integer_digit_dominates (-k) scale (-error)
    (neg_pos.mpr hk) hs (by simpa only [abs_neg] using he)
  push_cast at h
  linarith

theorem nonzero_integer_digit_sign (k : ℤ) (scale error : ℝ)
    (hk : k ≠ 0) (hs : 0 < scale) (he : |error| < scale) :
    ((scale * (k : ℝ) + error < 0) ↔ k < 0) ∧
    (scale * (k : ℝ) + error ≠ 0) ∧
    ((0 < scale * (k : ℝ) + error) ↔ 0 < k) := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have h := negative_integer_digit_dominates k scale error hneg hs he
    refine ⟨⟨fun _ => hneg, fun _ => h⟩, ne_of_lt h, ?_⟩
    constructor <;> intro impossible <;> linarith
  · have h := positive_integer_digit_dominates k scale error hpos hs he
    refine ⟨?_, ne_of_gt h, ⟨fun _ => hpos, fun _ => h⟩⟩
    constructor <;> intro impossible <;> linarith

end LPBounds.FTCompression
