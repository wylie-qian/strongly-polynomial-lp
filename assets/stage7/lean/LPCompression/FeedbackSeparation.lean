import Mathlib.Tactic

/-!
# A local obstruction to turning extremal labels into linear separation

This file proves a finite three-dimensional counterexample for the abstract
extremal-price interface in `prices.tex`, not a lower bound for LP-specific
algorithms.  Four compatible hypotheses are unit boxes about the centers
`(12,-8,-8)`, `(-8,12,-8)`, `(-8,-8,12)`, `(4,4,4)`.
At query zero, each hypothesis permits the same all-positive label vector.
Nevertheless any nonzero halfspace through zero excludes one entire box.

The integer demands below use both signed slots at every coordinate.  This
feature is allowed by the abstract interface but is not the shape of one
nonnegative LP circuit hypothesis.  No oracle lower bound is asserted.
-/

namespace LPCompression.FeedbackSeparation

set_option autoImplicit false

def centers : Fin 4 → Fin 3 → ℤ :=
  ![![12, -8, -8], ![-8, 12, -8], ![-8, -8, 12], ![4, 4, 4]]

def demand (k : Fin 4) (s : Fin 3 × Bool) : ℤ :=
  (if s.2 then 1 else -1) * centers k s.1 - 1

/-- All demands are bounded integers, with R = 13. -/
theorem demands_bounded :
    ∀ k s, -13 ≤ demand k s ∧ demand k s ≤ 13 := by
  decide

/-- At zero, every maximal-surplus slot has the positive sign.
    Thus the same all-positive feedback is consistent with all four hypotheses. -/
theorem all_positive_labels_consistent :
    ∀ k s, (∀ t, demand k t ≤ demand k s) → s.2 = true := by
  decide

/-- The extremal consistency requirement is nonvacuous for every hypothesis. -/
theorem positive_maximum_exists :
    ∀ k, ∃ s, 0 < demand k s ∧ ∀ t, demand k t ≤ demand k s := by
  decide

/-- A pair of these signed demands describes exactly a unit interval. -/
theorem signed_demands_iff_unit_interval (p x : ℝ) :
    (p - 1 ≤ x ∧ -p - 1 ≤ -x) ↔ |x - p| ≤ 1 := by
  rw [abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- No nonzero normal places all four compatible centers in its nonnegative
    halfspace through the query point. -/
theorem center_halfspace_normal_zero (a b c : ℝ)
    (h₀ : 0 ≤ 12*a - 8*b - 8*c)
    (h₁ : 0 ≤ -8*a + 12*b - 8*c)
    (h₂ : 0 ≤ -8*a - 8*b + 12*c)
    (h₃ : 0 ≤ 4*a + 4*b + 4*c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e₀ : 12*a - 8*b - 8*c = 0 := by linarith
  have e₁ : -8*a + 12*b - 8*c = 0 := by linarith
  have e₂ : -8*a - 8*b + 12*c = 0 := by linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Even allowing a unit coordinatewise perturbation of each center cannot
    make one nonzero halfspace retain a point from every compatible box. -/
theorem box_halfspace_normal_zero (a b c : ℝ)
    (h₀ : -(|a| + |b| + |c|) ≤ 12*a - 8*b - 8*c)
    (h₁ : -(|a| + |b| + |c|) ≤ -8*a + 12*b - 8*c)
    (h₂ : -(|a| + |b| + |c|) ≤ -8*a - 8*b + 12*c)
    (h₃ : -(|a| + |b| + |c|) ≤ 4*a + 4*b + 4*c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
      rcases le_total 0 c with hc | hc
  all_goals
    simp_all only [abs_of_nonneg, abs_of_nonpos]
    constructor
    · linarith
    constructor <;> linarith

/-- Every nonzero normal has a center whose entire unit box is strictly
    negative for that normal.  The next theorem supplies the box estimate. -/
theorem a_whole_box_can_be_excluded (a b c : ℝ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    12*a - 8*b - 8*c < -(|a| + |b| + |c|) ∨
    -8*a + 12*b - 8*c < -(|a| + |b| + |c|) ∨
    -8*a - 8*b + 12*c < -(|a| + |b| + |c|) ∨
    4*a + 4*b + 4*c < -(|a| + |b| + |c|) := by
  by_contra h
  push Not at h
  rcases h with ⟨h₀, h₁, h₂, h₃⟩
  have hz := box_halfspace_normal_zero a b c h₀ h₁ h₂ h₃
  rcases hz with ⟨rfl, rfl, rfl⟩
  simp at hne

theorem weighted_unit_deviation_le (a x p : ℝ) (h : |x-p| ≤ 1) :
    a * (x-p) ≤ |a| := by
  calc
    a * (x-p) ≤ |a * (x-p)| := le_abs_self _
    _ = |a| * |x-p| := abs_mul _ _
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    _ = |a| := mul_one _

/-- A negative center margin larger than the l1 norm excludes the full box. -/
theorem negative_on_whole_unit_box (a b c p q r : ℝ)
    (hcenter : a*p + b*q + c*r + (|a|+|b|+|c|) < 0)
    (x y z : ℝ) (hx : |x-p| ≤ 1) (hy : |y-q| ≤ 1) (hz : |z-r| ≤ 1) :
    a*x + b*y + c*z < 0 := by
  have ha := weighted_unit_deviation_le a x p hx
  have hb := weighted_unit_deviation_le b y q hy
  have hc := weighted_unit_deviation_le c z r hz
  nlinarith

end LPCompression.FeedbackSeparation
