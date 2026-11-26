import LPCompression.HalfGrid
import LPCompression.MatrixWealth
import LPCompression.SearchStage4
import Mathlib.Tactic

/-!
# Stage 5 local lemmas, recovered for the Stage 6 audit
These are local lemmas, not a formalization of the dynamic index or of the
whole LP solver. BUILD_STATUS.json records the current compiler/audit status.
-/
namespace LPCompression.Stage5
set_option autoImplicit false

/-- A formerly inactive option cannot overtake an active option over a
quarter-unit step, if utilities lie on the half grid and slopes are in [-1,1]. -/
theorem inactive_option_bound (u v s t step : ℝ)
    (hgap : v ≤ u - 1/2) (hs : -1 ≤ s) (ht : t ≤ 1)
    (hstep : 0 ≤ step) (hquarter : step ≤ 1/4) :
    v + step*t ≤ u + step*s := by
  have h1 := mul_le_mul_of_nonneg_left ht hstep
  have h2 := mul_le_mul_of_nonneg_left hs hstep
  linarith

/-- The global market gap controls the largest possible weighted gain. -/
theorem approximate_market_gain (value lower gain err : ℝ)
    (hopt : lower ≤ value - gain/4) (happrox : value ≤ lower + err) :
    gain ≤ 4*err := by linarith

/-- A rounded subgradient remains a valid central cut when the improvement
margin dominates the rounding error. -/
theorem rounded_cut (trueDot roundedDot gap error : ℝ)
    (htrue : trueDot ≤ -gap) (herror : roundedDot ≤ trueDot + error)
    (hmargin : error < gap) : roundedDot < 0 := by linarith

/-- Expectations of the two neighboring half-grid values reproduce the
fractional part; endpoints of the threshold intervals have measure zero. -/
theorem lower_half_mean (f : ℝ) :
    (2*f)*(1/2)+(1-2*f)*0 = f := by ring

theorem upper_half_mean (f : ℝ) :
    (2*f-1)*1+(2-2*f)*(1/2) = f := by ring

/-- The same lazy map can be applied to an aggregate instead of all summands. -/
theorem linear_aggregate_add {ι κ : Type*} [Fintype κ]
    (A : ι → κ → ℝ) (x y : κ → ℝ) (i : ι) :
    matrixWealth A (fun j => x j + y j) i =
      matrixWealth A x i + matrixWealth A y i := by
  simp [matrixWealth, mul_add, Finset.sum_add_distrib]

/-- Combining approximate-market losses with the parked injection budget. -/
theorem combined_wealth_budget (E loss injection output : ℝ)
    (hE : 1 ≤ E) (hloss : loss ≤ 1/4) (hinj : injection ≤ E/16)
    (houtput : output ≤ E + loss + 2*injection) : output < 2*E := by linarith

/-- Exponent substitution. These conclusions are about the written cost
expression, not a runtime theorem about a formalized program. -/
theorem ledger_substitution (a : ℝ) :
    9+4*(a+6)+6 = 39+4*a ∧
    9+4*(a+6)+12 = 45+4*a := by constructor <;> ring

theorem scalar_exponent_bound :
    39+4*(Real.log 21805/Real.log (188/145)) < (1929/10 : ℝ) := by
  have h := SearchStage4.tree_exponent_lt
  linarith

theorem explicit_bit_exponent_bound :
    45+4*(Real.log 21805/Real.log (188/145)) < (1989/10 : ℝ) := by
  have h := SearchStage4.tree_exponent_lt
  linarith

end LPCompression.Stage5
