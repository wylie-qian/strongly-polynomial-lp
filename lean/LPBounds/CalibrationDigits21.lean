import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

namespace LPBounds

/-- With error below one scale, the accepted integer is the floor or its successor. -/
theorem calibration21_adjacent_candidates (r s τ : ℝ) (k : ℤ)
    (hs : 0 < s) (hτ : τ < 1) (hk : |r - (k : ℝ) * s| ≤ τ * s) :
    k = ⌊r / s⌋ ∨ k = ⌊r / s⌋ + 1 := by
  let a : ℤ := ⌊r / s⌋
  have ha : (a : ℝ) ≤ r / s := Int.floor_le _
  have ha' : r / s < (a : ℝ) + 1 := Int.lt_floor_add_one _
  obtain ⟨low, high⟩ := abs_le.mp hk
  have gap := mul_pos (sub_pos.mpr hτ) hs
  have lo : (k : ℝ) - 1 < r / s := (lt_div_iff₀ hs).2 (by nlinarith)
  have hi : r / s < (k : ℝ) + 1 := (div_lt_iff₀ hs).2 (by nlinarith)
  have h₁ : a < k + 1 := by exact_mod_cast lt_of_le_of_lt ha hi
  have h₂ : k - 1 < a + 1 := by exact_mod_cast lt_trans lo ha'
  change k = a ∨ k = a + 1
  omega

/-- Closed endpoints preserve uniqueness when the total tolerance is strictly below a scale. -/
theorem calibration21_digit_unique (r s τ : ℝ) (k l : ℤ)
    (hs : 0 < s) (hτ : 2 * τ < 1)
    (hk : |r - (k : ℝ) * s| ≤ τ * s) (hl : |r - (l : ℝ) * s| ≤ τ * s) :
    k = l := by
  have order (a b : ℤ) (ha : |r - (a : ℝ) * s| ≤ τ * s)
      (hb : |r - (b : ℝ) * s| ≤ τ * s) : b ≤ a := by
    by_contra! hlt
    have step : a + 1 ≤ b := by omega
    have step' : (a : ℝ) + 1 ≤ b := by exact_mod_cast step
    have scaled := mul_le_mul_of_nonneg_right step' hs.le
    obtain ⟨_, top⟩ := abs_le.mp ha
    obtain ⟨bottom, _⟩ := abs_le.mp hb
    have gap := mul_pos (sub_pos.mpr hτ) hs
    nlinarith
  exact le_antisymm (order l k hl hk) (order k l hk hl)

/-- Testing the clipped floor and, below the cap, its successor covers every legal digit. -/
theorem calibration21_capped_candidates (r s τ : ℝ) (k K : ℤ)
    (hs : 0 < s) (hτ : τ < 1) (hk : |r - (k : ℝ) * s| ≤ τ * s) (hcap : k ≤ K) :
    k = min K ⌊r / s⌋ ∨
      (min K ⌊r / s⌋ < K ∧ k = min K ⌊r / s⌋ + 1) := by
  rcases calibration21_adjacent_candidates r s τ k hs hτ hk with h | h
  · have hf : ⌊r / s⌋ ≤ K := by omega
    rw [min_eq_right hf]
    exact Or.inl h
  · have hf : ⌊r / s⌋ < K := by omega
    rw [min_eq_right hf.le]
    exact Or.inr ⟨hf, h⟩

/-- Descending binary digits, with the current ratio passed to the next step. -/
noncomputable def calibration21_power_scan (s : ℝ) : ℕ → ℝ → ℕ × ℝ
  | 0, a => (0, a)
  | n + 1, a =>
    let block := s ^ (2 ^ n)
    if block ≤ a then
      let lower := calibration21_power_scan s n (a / block)
      (2 ^ n + lower.1, lower.2)
    else calibration21_power_scan s n a

/-- The emitted exponent and residual reconstruct the input, with the residual in [1,s). -/
theorem calibration21_power_scan_spec (s : ℝ) (hs : 1 < s) (n : ℕ) (a : ℝ)
    (ha : 1 ≤ a) (hupper : a < s ^ (2 ^ n)) :
    let result := calibration21_power_scan s n a
    result.1 < 2 ^ n ∧ 1 ≤ result.2 ∧ result.2 < s ∧ a = s ^ result.1 * result.2 := by
  induction n generalizing a with
  | zero => simpa [calibration21_power_scan] using And.intro ha hupper
  | succ n ih =>
    have hb : 0 < s ^ (2 ^ n) := pow_pos (lt_trans zero_lt_one hs) _
    have hdouble : s ^ (2 ^ (n + 1)) = s ^ (2 ^ n) * s ^ (2 ^ n) := by
      rw [pow_succ 2 n, Nat.mul_two, pow_add]
    rw [hdouble] at hupper
    by_cases h : s ^ (2 ^ n) ≤ a
    · have hlo : 1 ≤ a / s ^ (2 ^ n) := (le_div_iff₀ hb).2 (by simpa using h)
      have hhi : a / s ^ (2 ^ n) < s ^ (2 ^ n) := (div_lt_iff₀ hb).2 hupper
      obtain ⟨hexp, hmin, hmax, heq⟩ := ih (a / s ^ (2 ^ n)) hlo hhi
      simp only [calibration21_power_scan, ite_eq_left h]
      refine ⟨?_, hmin, hmax, ?_⟩
      · rw [pow_succ 2 n, Nat.mul_two]
        exact Nat.add_lt_add_left hexp _
      · rw [pow_add, mul_assoc, ← heq]
        field_simp
    · obtain ⟨hexp, hmin, hmax, heq⟩ := ih a ha (lt_of_not_ge h)
      simp only [calibration21_power_scan, ite_eq_right h]
      refine ⟨?_, hmin, hmax, heq⟩
      rw [pow_succ 2 n, Nat.mul_two]
      omega

/-- The signed, closed logarithmic error interval has two exact power comparisons. -/
theorem calibration21_power_interval (x s : ℝ) (n : ℕ) :
    (n : ℝ) * |x| ≤ s ↔
      (Real.exp x) ^ n ≤ Real.exp s ∧ (Real.exp (-x)) ^ n ≤ Real.exp s := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, Real.exp_le_exp]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    constructor
    · intro h
      exact ⟨h, le_trans (mul_le_mul_of_nonneg_left (by linarith : -x ≤ x) hn) h⟩
    · exact And.left
  · rw [abs_of_neg (lt_of_not_ge hx)]
    constructor
    · intro h
      exact ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith : x ≤ -x) hn) h, h⟩
    · exact And.right

end LPBounds
