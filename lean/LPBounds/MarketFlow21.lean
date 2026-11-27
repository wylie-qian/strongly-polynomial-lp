import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Certificates for a two-sided market in which each menu has one sign.
The flow on an option is the allocated mass. Commodity conservation cancels
the price terms, and allocating only to utility-maximizing options bounds the
worst-tie gain for every feedback vector. -/

namespace LPBounds

open scoped BigOperators

private theorem marketFlow_cancel {E I : Type*} [Fintype E] [Fintype I]
    (flow : E → I → ℝ) (side : E → ℝ) (p : I → ℝ)
    (hbalance : ∀ i, ∑ e, flow e i * side e = 0) :
    ∑ e, ∑ i, flow e i * (side e * p i) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, hbalance, zero_mul]

/-- The gap equals unused wealth times indirect utility plus used wealth
    times the slack of each option. With complementary allocations both
    terms vanish, certifying the minimum of the menu potential. -/
theorem marketFlow_gap {E I : Type*} [Fintype E] [Fintype I] (w u side : E → ℝ)
    (flow bid : E → I → ℝ) (p : I → ℝ)
    (hbalance : ∀ i, ∑ e, flow e i * side e = 0) :
    (∑ e, w e * u e) - (∑ e, ∑ i, flow e i * bid e i) =
      ∑ e, ((w e - ∑ i, flow e i) * u e +
        ∑ i, flow e i * (u e - (bid e i - side e * p i))) := by
  have hc := marketFlow_cancel flow side p hbalance
  calc
    _ = (∑ e, ((w e - ∑ i, flow e i) * u e +
          ∑ i, flow e i * (u e - (bid e i - side e * p i)))) -
          ∑ e, ∑ i, flow e i * (side e * p i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [sub_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    _ = _ := by rw [hc, sub_zero]

/-- Complementarity at the returned price, together with a finite balanced
    allocation, bounds its market potential by that at any competing price.
    Bids on unused arcs need no placeholder value in the hypotheses. -/
theorem marketFlow_optimal {E I : Type*} [Fintype E] [Fintype I] (w u side : E → ℝ)
    (flow bid : E → I → ℝ) (p q : I → ℝ) (z : E → ℝ)
    (hflow : ∀ e i, 0 ≤ flow e i) (hcap : ∀ e, (∑ i, flow e i) ≤ w e)
    (hbalance : ∀ i, ∑ e, flow e i * side e = 0)
    (hexit : ∀ e, (∑ i, flow e i) < w e → u e = 0)
    (hused : ∀ e i, 0 < flow e i → u e = bid e i - side e * p i)
    (hz : ∀ e, 0 ≤ z e) (hoption : ∀ e i, 0 < flow e i → bid e i - side e * q i ≤ z e) :
    (∑ e, w e * u e) ≤ ∑ e, w e * z e := by
  have hp : (∑ e, w e * u e) - (∑ e, ∑ i, flow e i * bid e i) = 0 := by
    rw [marketFlow_gap w u side flow bid p hbalance]
    apply Finset.sum_eq_zero
    intro e _
    have skip : (w e - ∑ i, flow e i) * u e = 0 := by
      rcases (hcap e).eq_or_lt with heq | hlt
      · simp [heq]
      · simp [hexit e hlt]
    rw [skip, zero_add]
    apply Finset.sum_eq_zero
    intro i _
    rcases (hflow e i).eq_or_lt with heq | hlt
    · simp [← heq]
    · simp [hused e i hlt]
  have hq : 0 ≤ (∑ e, w e * z e) - (∑ e, ∑ i, flow e i * bid e i) := by
    rw [marketFlow_gap w z side flow bid q hbalance]
    apply Finset.sum_nonneg
    intro e _
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr (hcap e)) (hz e))
    apply Finset.sum_nonneg
    intro i _
    rcases (hflow e i).eq_or_lt with heq | hlt
    · simp [← heq]
    · exact mul_nonneg (hflow e i) (sub_nonneg.mpr (hoption e i hlt))
  linarith only [hp, hq]

/-- If unallocated wealth can exit and every allocated option attains the
    maximum utility, its signed feedback dominates the worst tied response.
    A balanced optimal flow therefore clears all such feedback vectors. -/
theorem marketFlow_clearing {E I : Type*} [Fintype E] [Fintype I] (w side g : E → ℝ)
    (flow : E → I → ℝ) (reply : I → ℝ)
    (hflow : ∀ e i, 0 ≤ flow e i) (hcap : ∀ e, (∑ i, flow e i) ≤ w e)
    (hbalance : ∀ i, ∑ e, flow e i * side e = 0)
    (hexit : ∀ e, (∑ i, flow e i) < w e → g e ≤ 0)
    (hused : ∀ e i, 0 < flow e i → g e ≤ side e * reply i) :
    ∑ e, w e * g e ≤ 0 := by
  calc
    _ ≤ ∑ e, ∑ i, flow e i * (side e * reply i) := by
      apply Finset.sum_le_sum
      intro e _
      have hunused : (w e - ∑ i, flow e i) * g e ≤ 0 := by
        rcases (hcap e).eq_or_lt with heq | hlt
        · rw [heq, sub_self, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hcap e)) (hexit e hlt)
      have hspent : (∑ i, flow e i * g e) ≤ ∑ i, flow e i * (side e * reply i) := by
        apply Finset.sum_le_sum
        intro i _
        rcases (hflow e i).eq_or_lt with heq | hlt
        · simp [← heq]
        · exact mul_le_mul_of_nonneg_left (hused e i hlt) (hflow e i)
      rw [← Finset.sum_mul] at hspent
      linarith only [hspent, hunused]
    _ = 0 := marketFlow_cancel flow side reply hbalance

end LPBounds
