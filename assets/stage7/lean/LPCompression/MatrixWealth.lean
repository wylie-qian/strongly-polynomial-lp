import LPCompression.Wealth
import Mathlib.Tactic

/-!
# Upward-rounded transition matrices for batched wealth

These lemmas concern a finite nonnegative wealth vector and a nonnegative
transition matrix.  Geometry, market equilibrium, and the recursive execution
are not assumed to have been formalized here.  The final accounting lemma
explicitly allows parked injections to be paid out by a factor at most two.
-/

namespace LPCompression

set_option autoImplicit false

def matrixWealth {ι κ : Type*} [Fintype κ]
    (A : ι → κ → ℝ) (x : κ → ℝ) (i : ι) : ℝ :=
  ∑ j, A i j * x j

noncomputable def roundWealthMatrix {ι κ : Type*}
    (τ : ℝ) (A : ι → κ → ℝ) : ι → κ → ℝ :=
  fun i j => roundUp τ (A i j)

theorem matrixWealth_nonneg {ι κ : Type*} [Fintype κ]
    {A : ι → κ → ℝ} {x : κ → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hx : ∀ j, 0 ≤ x j) (i : ι) :
    0 ≤ matrixWealth A x i := by
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j)

theorem roundWealthMatrix_nonneg {ι κ : Type*}
    {τ : ℝ} {A : ι → κ → ℝ}
    (hτ : 0 < τ) (hA : ∀ i j, 0 ≤ A i j) :
    ∀ i j, 0 ≤ roundWealthMatrix τ A i j := by
  intro i j
  exact roundUp_nonneg hτ (hA i j)

theorem matrixWealth_round_lower {ι κ : Type*} [Fintype κ]
    {τ : ℝ} {A : ι → κ → ℝ} {x : κ → ℝ}
    (hτ : 0 < τ) (hx : ∀ j, 0 ≤ x j) (i : ι) :
    matrixWealth A x i ≤ matrixWealth (roundWealthMatrix τ A) x i := by
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (le_roundUp hτ) (hx j)

theorem matrixWealth_round_upper {ι κ : Type*} [Fintype κ]
    {τ : ℝ} {A : ι → κ → ℝ} {x : κ → ℝ}
    (hτ : 0 < τ) (hx : ∀ j, 0 ≤ x j) (i : ι) :
    matrixWealth (roundWealthMatrix τ A) x i ≤
      matrixWealth A x i + τ * (∑ j, x j) := by
  calc
    matrixWealth (roundWealthMatrix τ A) x i
        ≤ ∑ j, (A i j + τ) * x j := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (roundUp_lt_add hτ).le (hx j)
    _ = matrixWealth A x i + τ * (∑ j, x j) := by
      simp [matrixWealth, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem matrixWealth_total_round_upper {ι κ : Type*} [Fintype ι] [Fintype κ]
    {τ : ℝ} {A : ι → κ → ℝ} {x : κ → ℝ}
    (hτ : 0 < τ) (hx : ∀ j, 0 ≤ x j) :
    (∑ i, matrixWealth (roundWealthMatrix τ A) x i) ≤
      (∑ i, matrixWealth A x i) + (Fintype.card ι : ℝ) * τ * (∑ j, x j) := by
  calc
    (∑ i, matrixWealth (roundWealthMatrix τ A) x i)
        ≤ ∑ i, (matrixWealth A x i + τ * (∑ j, x j)) := by
      exact Finset.sum_le_sum fun i _ => matrixWealth_round_upper hτ hx i
    _ = (∑ i, matrixWealth A x i) + (Fintype.card ι : ℝ) * τ * (∑ j, x j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring

theorem matrixWealth_coefficient_bound {ι κ : Type*} [Fintype κ]
    {A : ι → κ → ℝ} {x : κ → ℝ} {ζ W : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hx : ∀ j, 0 ≤ x j)
    (hζ : 0 < ζ) (i : ι) (j : κ) (hfloor : ζ ≤ x j)
    (hvalue : matrixWealth A x i ≤ W) : A i j ≤ W / ζ := by
  apply (le_div_iff₀ hζ).2
  calc
    A i j * ζ ≤ A i j * x j := mul_le_mul_of_nonneg_left hfloor (hA i j)
    _ ≤ matrixWealth A x i := by
      exact Finset.single_le_sum (fun k _ => mul_nonneg (hA i k) (hx k))
        (Finset.mem_univ j)
    _ ≤ W := hvalue

/-- Rounding a composed matrix is independent of the particular base vector.
Nonnegative base vectors all see an upward change. -/
theorem matrixWealth_monotone_matrix {ι κ : Type*} [Fintype κ]
    {A C : ι → κ → ℝ} {x : κ → ℝ}
    (hAC : ∀ i j, A i j ≤ C i j) (hx : ∀ j, 0 ≤ x j) (i : ι) :
    matrixWealth A x i ≤ matrixWealth C x i := by
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAC i j) (hx j)

theorem nonnegative_split_lower {c w parked child : ℝ}
    (hparked : (1 - c) * w ≤ parked) (hchild : c * w ≤ child) :
    w ≤ parked + child := by
  nlinarith

/-- The actual child input may have increased at a split.  Defining the return
ratio with that actual input still preserves the original lower multiplier. -/
theorem rounded_stack_recombination_lower {c w parked childInput μ gain output : ℝ}
    (hμ : 0 ≤ μ) (hgain : 0 ≤ gain)
    (hparked : (1 - c) * w ≤ parked) (hchild : c * w ≤ childInput)
    (houtput : gain * parked + μ * childInput ≤ output) :
    ((1 - c) * gain + c * μ) * w ≤ output := by
  have hp := mul_le_mul_of_nonneg_left hparked hgain
  have hc := mul_le_mul_of_nonneg_left hchild hμ
  nlinarith

/-- A market priced before a parked injection pays that injection by at most
the supplied gain cap.  Its principal is charged by the original market bound. -/
theorem parked_injection_budget {principal injection marketPrincipal gain paid cap : ℝ}
    (hinjection : 0 ≤ injection) (hgain : gain ≤ cap)
    (hmarket : marketPrincipal ≤ principal)
    (hpaid : paid ≤ marketPrincipal + gain * injection) :
    paid ≤ principal + cap * injection := by
  have h := mul_le_mul_of_nonneg_right hgain hinjection
  linarith

/-- A conservative certificate for the global bootstrap.  The injection
budgets account separately for matrix rounding and batch-boundary rounding. -/
theorem batched_wealth_budget {E matrixInjection boundaryInjection output : ℝ}
    (hE : 0 < E)
    (hreturn : output ≤ E + 2 * (matrixInjection + boundaryInjection))
    (hmatrix : matrixInjection ≤ E / 16)
    (hboundary : boundaryInjection ≤ E / 32) :
    output < 2 * E := by
  linarith

end LPCompression
