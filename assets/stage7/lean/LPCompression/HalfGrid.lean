import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic

/-!
# Common-threshold half-grid rounding

Local scalar lemmas for the proposed market optimizer.  They do not assert a
formalization of the full optimal-face recovery or of the LP algorithm.
-/

namespace LPCompression

set_option autoImplicit false

/-- A symmetric, monotone rounding family with integer period one. -/
noncomputable def halfRound (t x : ℝ) : ℝ :=
  ((⌈x - t⌉ : ℤ) + (⌊x + t⌋ : ℤ) : ℝ) / 2

theorem halfRound_monotone (t : ℝ) : Monotone (halfRound t) := by
  intro x y hxy
  have hc : (⌈x - t⌉ : ℤ) ≤ ⌈y - t⌉ := Int.ceil_mono (sub_le_sub_right hxy t)
  have hf : (⌊x + t⌋ : ℤ) ≤ ⌊y + t⌋ := Int.floor_mono (by linarith)
  unfold halfRound
  exact div_le_div_of_nonneg_right (by exact_mod_cast add_le_add hc hf) (by norm_num)

theorem halfRound_neg (t x : ℝ) : halfRound t (-x) = -halfRound t x := by
  unfold halfRound
  rw [show -x - t = -(x + t) by ring,
    show -x + t = -(x - t) by ring, Int.ceil_neg, Int.floor_neg]
  push_cast
  ring

theorem halfRound_add_int (t x : ℝ) (z : ℤ) :
    halfRound t (x + z) = halfRound t x + z := by
  unfold halfRound
  rw [show x + (z : ℝ) - t = (x - t) + z by ring,
    show x + (z : ℝ) + t = (x + t) + z by ring,
    Int.ceil_add_intCast, Int.floor_add_intCast]
  push_cast
  ring

theorem halfRound_mem_halfGrid (t x : ℝ) :
    ∃ z : ℤ, halfRound t x = (z : ℝ) / 2 := by
  refine ⟨⌈x - t⌉ + ⌊x + t⌋, ?_⟩
  simp [halfRound]

theorem halfRound_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    halfRound t 0 = 0 := by
  have hf : (⌊t⌋ : ℤ) = 0 := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  unfold halfRound
  simp [Int.ceil_neg, hf]

theorem halfRound_int {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) (z : ℤ) :
    halfRound t (z : ℝ) = z := by
  simpa [halfRound_zero ht0 ht1] using halfRound_add_int t 0 z

theorem halfRound_one_half {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    halfRound t (1 / 2) = 1 / 2 := by
  have hc : (⌈(1 : ℝ) / 2 - t⌉ : ℤ) = 1 :=
    Int.ceil_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have hf : (⌊(1 : ℝ) / 2 + t⌋ : ℤ) = 0 :=
    Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  norm_num [halfRound, hc, hf]

theorem halfRound_int_add_half {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (z : ℤ) : halfRound t ((z : ℝ) + 1 / 2) = (z : ℝ) + 1 / 2 := by
  rw [add_comm, halfRound_add_int, halfRound_one_half ht0 ht1]

theorem halfRound_halfInt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (z : ℤ) : halfRound t ((z : ℝ) / 2) = (z : ℝ) / 2 := by
  rcases Int.even_or_odd' z with ⟨k, hk | hk⟩
  · rw [hk]
    have heq : (((2 * k : ℤ) : ℝ) / 2) = (k : ℝ) := by push_cast; ring
    rw [heq]
    exact halfRound_int ht0 ht1 k
  · rw [hk]
    have heq : (((2 * k + 1 : ℤ) : ℝ) / 2) = (k : ℝ) + 1 / 2 := by push_cast; ring
    rw [heq]
    exact halfRound_int_add_half ht0 ht1 k

theorem halfRound_preserves_halfInt_upper {t x : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1 / 2) (z : ℤ) (h : x ≤ (z : ℝ) / 2) :
    halfRound t x ≤ (z : ℝ) / 2 := by
  have hh := halfRound_monotone t h
  rwa [halfRound_halfInt ht0 ht1] at hh

theorem halfRound_preserves_halfInt_lower {t x : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1 / 2) (z : ℤ) (h : (z : ℝ) / 2 ≤ x) :
    (z : ℝ) / 2 ≤ halfRound t x := by
  have hh := halfRound_monotone t h
  rwa [halfRound_halfInt ht0 ht1] at hh

/-- Integer-difference order relations are preserved by the common rounding map. -/
theorem halfRound_preserves_int_difference (t x y : ℝ) (z : ℤ)
    (h : x - y ≤ z) : halfRound t x - halfRound t y ≤ z := by
  have hxy : x ≤ y + z := by linarith
  have hh := halfRound_monotone t hxy
  rw [halfRound_add_int] at hh
  linarith

/-- Signed sums are the other possible two-slot comparison. -/
theorem halfRound_preserves_int_sum (t x y : ℝ) (z : ℤ)
    (h : x + y ≤ z) : halfRound t x + halfRound t y ≤ z := by
  have hh := halfRound_preserves_int_difference t x (-y) z (by linarith)
  rw [halfRound_neg] at hh
  linarith

end LPCompression
