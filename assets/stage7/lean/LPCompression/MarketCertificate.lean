import Mathlib.Tactic

/-!
# Allocation certificates for the extremal-price market

The market optimizer is only used to bound the weighted least active payoff.
These lemmas formalize the certificate interface: a nonnegative allocation
supported on active options bounds the gain, and coordinate balance cancels
the linear payoff.  The allocation's active support is supplied as an explicit
hypothesis.  No max-flow algorithm, implicit expert enumeration, or entire LP
solver is asserted here.
-/

namespace LPCompression.MarketCertificate

set_option autoImplicit false

/-- Any full allocation supported on options whose payoff is at least the
least active payoff gives a valid upper bound on the weighted gain. -/
theorem allocated_gain_bound {E O : Type*} [Fintype E] [Fintype O]
    (w g : E → ℝ) (a pay : E → O → ℝ)
    (ha : ∀ e o, 0 ≤ a e o)
    (hmass : ∀ e, ∑ o, a e o = w e)
    (hactive : ∀ e o, a e o ≠ 0 → g e ≤ pay e o) :
    ∑ e, w e * g e ≤ ∑ e, ∑ o, a e o * pay e o := by
  apply Finset.sum_le_sum
  intro e he
  rw [← hmass e, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro o ho
  by_cases hz : a e o = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (hactive e o hz) (ha e o)

/-- Swapping the order of the finite allocation/payoff sums exposes the
coordinate imbalance. -/
theorem allocation_payoff_eq_imbalance {E O I : Type*}
    [Fintype E] [Fintype O] [Fintype I]
    (a : E → O → ℝ) (c : E → O → I → ℝ) (v : I → ℝ) :
    (∑ e, ∑ o, a e o * (∑ i, c e o i * v i)) =
      ∑ i, (∑ e, ∑ o, a e o * c e o i) * v i := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  calc
    (∑ e, ∑ o, ∑ i, a e o * c e o i * v i) =
        ∑ e, ∑ i, ∑ o, a e o * c e o i * v i := by
      apply Finset.sum_congr rfl
      intro e he
      exact Finset.sum_comm
    _ = ∑ i, ∑ e, ∑ o, a e o * c e o i * v i := Finset.sum_comm
    _ = ∑ i, (∑ e, ∑ o, a e o * c e o i) * v i := by
      simp_rw [Finset.sum_mul]

/-- Exact coordinate balance is sufficient for nonpositive market gain for
every feedback vector for which the active-option payoff bounds hold. -/
theorem balanced_allocation_gain_nonpos {E O I : Type*}
    [Fintype E] [Fintype O] [Fintype I]
    (w g : E → ℝ) (a : E → O → ℝ)
    (c : E → O → I → ℝ) (v : I → ℝ)
    (ha : ∀ e o, 0 ≤ a e o)
    (hmass : ∀ e, ∑ o, a e o = w e)
    (hactive : ∀ e o, a e o ≠ 0 → g e ≤ ∑ i, c e o i * v i)
    (hbalance : ∀ i, ∑ e, ∑ o, a e o * c e o i = 0) :
    ∑ e, w e * g e ≤ 0 := by
  have h := allocated_gain_bound w g a
    (fun e o => ∑ i, c e o i * v i) ha hmass hactive
  rw [allocation_payoff_eq_imbalance] at h
  simpa only [hbalance, zero_mul, Finset.sum_const_zero] using h

/-- An imbalance gives a quantitative error budget; its one-norm controls
the gain against feedback of sup norm at most one. -/
theorem imbalance_dot_le_one_norm {I : Type*} [Fintype I]
    (b v : I → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    (∑ i, b i * v i) ≤ ∑ i, |b i| := by
  apply Finset.sum_le_sum
  intro i hi
  calc
    b i * v i ≤ |b i * v i| := le_abs_self _
    _ = |b i| * |v i| := abs_mul _ _
    _ ≤ |b i| * 1 := mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = |b i| := mul_one _

/-- An approximately balanced allocation is a replacement interface for an
approximate market minimizer. -/
theorem approximately_balanced_gain_bound {E O I : Type*}
    [Fintype E] [Fintype O] [Fintype I]
    (w g : E → ℝ) (a : E → O → ℝ)
    (c : E → O → I → ℝ) (v : I → ℝ) (err : ℝ)
    (ha : ∀ e o, 0 ≤ a e o)
    (hmass : ∀ e, ∑ o, a e o = w e)
    (hactive : ∀ e o, a e o ≠ 0 → g e ≤ ∑ i, c e o i * v i)
    (hv : ∀ i, |v i| ≤ 1)
    (herr : (∑ i, |∑ e, ∑ o, a e o * c e o i|) ≤ err) :
    ∑ e, w e * g e ≤ err := by
  have h := allocated_gain_bound w g a
    (fun e o => ∑ i, c e o i * v i) ha hmass hactive
  rw [allocation_payoff_eq_imbalance] at h
  exact h.trans ((imbalance_dot_le_one_norm
    (fun i => ∑ e, ∑ o, a e o * c e o i) v hv).trans herr)

end LPCompression.MarketCertificate
