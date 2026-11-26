import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Accounting identities for recursively invested four-slot markets with
upward errors. A parked amount is valued at its eventual settlement factor.
These lemmas concern one fixed feedback and finite sums of expert wealth. -/

namespace LPBounds

open scoped BigOperators

/-- An optimal quoted market pays for the change in retrospective value
at a split, simultaneously for whatever feedback the child later returns. -/
theorem parked_split_value {ι : Type*} (experts : Finset ι) (w g : ι → ℝ)
    {c η : ℝ} (hc : c ≤ 1) (hη : 0 ≤ η)
    (hmarket : ∑ i ∈ experts, w i * g i ≤ 0) :
    (∑ i ∈ experts, ((1 + η * g i) * ((1 - c) * w i) + c * w i)) ≤
      ∑ i ∈ experts, w i := by
  have hscaled := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr hc) hη) hmarket
  calc
    _ = ∑ i ∈ experts, (w i + ((1 - c) * η) * (w i * g i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i ∈ experts, w i) + ((1 - c) * η) * ∑ i ∈ experts, w i * g i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_of_nonpos_right hscaled

/-- Replacing the nominal value by the payoff at settlement changes the
ordinary total by the already booked gain and the new upward error. -/
theorem parked_settlement_value (parent child η g δ : ℝ) :
    ((1 + η * g) * parent + child + δ) - (parent + child) =
      η * g * parent + δ := by ring

/-- Every upward perturbation in a parked component contributes at most
`1 + η` times its size to the marked total. -/
theorem parked_perturbation_bound {ι : Type*} (experts : Finset ι) (δ g : ι → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hδ : ∀ i ∈ experts, 0 ≤ δ i)
    (hg : ∀ i ∈ experts, g i ≤ 1) :
    (∑ i ∈ experts, (1 + η * g i) * δ i) ≤
      (1 + η) * ∑ i ∈ experts, δ i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (hδ i hi)
  have h := mul_le_mul_of_nonneg_left (hg i hi) hη
  simpa using add_le_add_left h 1

/-- Rounding the coefficients of a row accumulates at most the mesh size
times its input mass. This does not require rounding signed moments. -/
theorem parked_lazy_round_row {ι : Type*} (coords : Finset ι) (a b x : ι → ℝ)
    {τ : ℝ} (hx : ∀ i ∈ coords, 0 ≤ x i) (hstep : ∀ i ∈ coords, b i - a i ≤ τ) :
    (∑ i ∈ coords, (b i - a i) * x i) ≤ τ * ∑ i ∈ coords, x i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hstep i hi) (hx i hi)

/-- A positive floor on every raw coordinate bounds a nonnegative lazy
coefficient by an observed row output divided by that floor. -/
theorem parked_lazy_entry_bound {ι : Type*} (coords : Finset ι) (a x : ι → ℝ)
    {τ U : ℝ} {k : ι} (hk : k ∈ coords) (hτ : 0 < τ)
    (ha : ∀ i ∈ coords, 0 ≤ a i) (hx : ∀ i ∈ coords, τ ≤ x i)
    (hout : ∑ i ∈ coords, a i * x i ≤ U) : a k ≤ U / τ := by
  apply (le_div_iff₀ hτ).2
  have hkterm : a k * x k ≤ ∑ i ∈ coords, a i * x i :=
    Finset.single_le_sum (f := fun i => a i * x i)
      (fun i hi => mul_nonneg (ha i hi) (hτ.le.trans (hx i hi))) hk
  exact (mul_le_mul_of_nonneg_left (hx k hk) (ha k hk)).trans (hkterm.trans hout)

/-- Per-expert failure payments remain available under upward errors. -/
theorem parked_multiplicative_payment {w p v c η g μ : ℝ}
    (hfactor : 0 ≤ 1 + η * g) (hpark : (1 - c) * w ≤ p)
    (hchild : (c * w) * μ ≤ v) :
    ((1 - c) * (1 + η * g) + c * μ) * w ≤ (1 + η * g) * p + v := by
  calc
    _ = (1 + η * g) * ((1 - c) * w) + (c * w) * μ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hpark hfactor) hchild

/-- The Stage 14 dyadic investment still fits its original root bonus cap
if the terminal wealth ceiling rises from E to 2E. -/
theorem parked_four_slot_root_bonus {E μ : ℝ} (hE : 0 ≤ E) (hμ : 0 ≤ μ)
    (hceiling : μ ≤ 2 * E) :
    Real.log (1 + ((3 / 65536 : ℝ) / (1 + 35 / 512)) * μ) ≤ Real.log (1 + E) := by
  apply Real.log_le_log
  · nlinarith only [hμ]
  · nlinarith only [hceiling, hE]

end LPBounds
