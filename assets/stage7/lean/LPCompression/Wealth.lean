import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upward quantization of expert wealth

These are local lemmas for the proposed modified LP algorithm.  They do not
assert that the paper's market has been formalized here.  Market non-increase
and the recursive child's return bound are explicit hypotheses.
-/

namespace LPCompression

set_option autoImplicit false

/-- Round an individual expert's wealth upward on a positive grid. -/
noncomputable def roundUp (ζ x : ℝ) : ℝ := ζ * (⌈x / ζ⌉ : ℤ)

theorem le_roundUp {ζ x : ℝ} (hζ : 0 < ζ) : x ≤ roundUp ζ x := by
  have h := mul_le_mul_of_nonneg_left (Int.le_ceil (x / ζ)) hζ.le
  simpa [roundUp, mul_div_cancel₀ _ (ne_of_gt hζ)] using h

theorem roundUp_lt_add {ζ x : ℝ} (hζ : 0 < ζ) : roundUp ζ x < x + ζ := by
  have h := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (x / ζ)) hζ
  simpa [roundUp, mul_add, mul_div_cancel₀ _ (ne_of_gt hζ)] using h

theorem roundUp_nonneg {ζ x : ℝ} (hζ : 0 < ζ) (hx : 0 ≤ x) :
    0 ≤ roundUp ζ x := hx.trans (le_roundUp hζ)

/-- Injection is bounded per expert.  It is not rounding of the cell total. -/
theorem sum_roundUp_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∑ i ∈ s, roundUp ζ (w i) ≤ (∑ i ∈ s, w i) + (s.card : ℝ) * ζ := by
  calc
    ∑ i ∈ s, roundUp ζ (w i) ≤ ∑ i ∈ s, (w i + ζ) := by
      exact Finset.sum_le_sum fun i hi => (roundUp_lt_add hζ).le
    _ = (∑ i ∈ s, w i) + (s.card : ℝ) * ζ := by
      simp [Finset.sum_add_distrib]

/-- The child receives `c * input`; the retained portfolio receives the rest.
The error budget is additive through recombination. -/
theorem recombination_budget {input retained child output c E ζ : ℝ} {q : ℕ}
    (hretained : retained ≤ (1 - c) * input)
    (hchild : child ≤ c * input + E * ζ * q)
    (hround : output ≤ retained + child + E * ζ) :
    output ≤ input + E * ζ * (q + 1 : ℕ) := by
  push_cast
  nlinarith

/-- Abstract finite execution: every step spends at most one injection budget.
This statement is usable for the depth-first list of all probe completions. -/
theorem trace_budget (W : ℕ → ℝ) (J : ℝ)
    (hstep : ∀ t, W (t + 1) ≤ W t + J) (q : ℕ) :
    W q ≤ W 0 + q * J := by
  induction q with
  | zero => simp
  | succ q ih =>
      have h := hstep q
      push_cast
      nlinarith

/-- If the tree makes at most `Q` probes and `Q * ζ ≤ 1/2`, the root
budget is at most `3/2` of initial wealth. -/
theorem root_budget {E ζ Q output : ℝ} (hE : 0 ≤ E)
    (hreturn : output ≤ E + E * ζ * Q)
    (hgrid : Q * ζ ≤ 1 / 2) : output ≤ (3 / 2) * E := by
  nlinarith [mul_le_mul_of_nonneg_left hgrid hE]

theorem root_budget_lt_twice {E ζ Q output : ℝ} (hE : 0 < E)
    (hreturn : output ≤ E + E * ζ * Q)
    (hgrid : Q * ζ ≤ 1 / 2) : output < 2 * E := by
  have h := root_budget hE.le hreturn hgrid
  linarith

/-- Upward quantization preserves every already established multiplicative
return lower bound, provided the input wealth is positive. -/
theorem roundUp_preserves_ratio {ζ w raw L : ℝ} (hζ : 0 < ζ) (hw : 0 < w)
    (hraw : w * L ≤ raw) : L ≤ roundUp ζ raw / w := by
  apply (le_div_iff₀ hw).2
  calc
    L * w = w * L := mul_comm _ _
    _ ≤ raw := hraw
    _ ≤ roundUp ζ raw := le_roundUp hζ

/-- Identical experts can be rounded once as an identical per-expert value.
This does not replace `multiplicity * roundUp ζ w` by a rounded total. -/
theorem cell_injection {ζ w : ℝ} (hζ : 0 < ζ) (multiplicity : ℕ) :
    (multiplicity : ℝ) * roundUp ζ w ≤
      multiplicity * w + multiplicity * ζ := by
  have h := mul_le_mul_of_nonneg_left (roundUp_lt_add (x := w) hζ).le
    (show (0 : ℝ) ≤ multiplicity by positivity)
  simpa [mul_add] using h

end LPCompression
