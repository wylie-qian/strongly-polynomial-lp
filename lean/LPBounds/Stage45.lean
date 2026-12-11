import Mathlib.Tactic

/-! Orthogonal continuation. Local lemmas for the analytic limit,
one-wall update, folded family and the conditional work ledger. -/
namespace LPBounds

theorem reflect45_unique (d l : ℝ) (hd : 0 ≤ d) (hl : l < 1)
    (h : d ≤ l*d) : d = 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl.le) hd]

theorem reflect45_growth (a b l : ℝ) (h : a ≥ b+l*a) : b ≤ (1-l)*a := by
  linarith

theorem reflect45_energy (r t l : ℝ)
    (h : r - 2*t + 1 = l^2*r) :
    (1-l)*t = ((1+l)*((1-l)^2*r)+(1-l))/2 := by
  linear_combination (l-1)/2 * h

theorem reflect45_face (y x : ℝ) (h : |x| = y) :
    0 ≤ (y+x)/2 ∧ 0 ≤ (y-x)/2 ∧ ((y+x)/2)*((y-x)/2)=0 := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    rw [← h]
    constructor
    · positivity
    · simp
  · rw [abs_of_nonpos hx] at h
    rw [← h]
    constructor
    · simp
    · constructor
      · linarith
      · ring

theorem reflect45_interval (a b l r x : ℝ)
    (hl : 0 ≤ a+b*l) (hr : 0 ≤ a+b*r) (hxl : l ≤ x) (hxr : x ≤ r) :
    0 ≤ a+b*x := by
  rcases le_total 0 b with h|h
  · nlinarith [mul_le_mul_of_nonneg_left hxl h]
  · nlinarith [mul_le_mul_of_nonpos_left hxr h]

theorem reflect45_cross (a b t x : ℝ) (hb : b < 0)
    (h : a+b*t=0) (hx : t < x) : a+b*x < 0 := by
  nlinarith [mul_neg_of_neg_of_pos hb (sub_pos.mpr hx)]

theorem reflect45_pair (x y r : ℝ) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x+r*y := by positivity

theorem reflect45_fold (x y c : ℝ) (h : y = 1+|2*x-3|+c) :
    1+(2*x-3)+c ≤ y ∧ 1-(2*x-3)+c ≤ y := by
  constructor <;> linarith [le_abs_self (2*x-3), neg_le_abs (2*x-3)]

theorem reflect45_block (y t w : ℝ) (hy : 0 ≤ y) (ht : t ≤ 0) (hw : w < 1)
    (h : y = (1-w)*t) : y = 0 := by
  exact le_antisymm (h.le.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) ht)) hy

theorem reflect45_budget (n cells : ℕ) (hn : 1 ≤ n) (hc : cells ≤ n^25) :
    n^5 + cells*n^4 ≤ 2*n^29 := by
  have h : n^5 ≤ n^29 := Nat.pow_le_pow_right hn (by decide)
  have t := Nat.mul_le_mul_right (n^4) hc
  rw [← pow_add] at t
  change cells*n^4 ≤ n^29 at t
  omega

end LPBounds
