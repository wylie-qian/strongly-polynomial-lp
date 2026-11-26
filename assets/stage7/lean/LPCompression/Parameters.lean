import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Exact certificates for a refined four-slot search

This module proves rational parameter identities, all numerical inequalities
needed by the previously derived transfer/charge argument, and the actual real
logarithm bounds used in those inequalities.  It also proves a rational upper
bound on the logarithmic tree exponent, without trusting floating-point output.

It does NOT formalize the recursive search algorithm, the transfer lemma, the
failure-charge induction, the LP reduction, or a running-time Big-O theorem.
Those implications remain mathematical arguments outside this module.  There
are no `sorry`s or new axioms.  The logarithm estimates below use mathlib's
proved finite-series remainder bounds; they are not assumed as axioms.
-/

namespace LPCompression.Parameters

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def delta : ℚ := 2 / 11
def gamma : ℚ := 3 / 17
def boost : ℚ := 6561 / 1600
def reserve : ℚ := 29 / 5
def rho : ℚ := 21 / 256
def eta : ℚ := 7 / 128
def invest : ℚ := 1 / 131072
def branching : ℕ := 127501
def epsilon : ℚ := 1443 / 500000
def sigma : ℚ := 283 / 400000
def massBound : ℚ := 8599 / 1175
def transferBound : ℚ := 1525
def badLogBound : ℚ := 703 / 12500
def offsetBound : ℚ := 11837 / 1000
def rootCoefficient : ℕ := 10400
def density : ℚ := boost / (1 + (boost - 1) * delta)
def leafFactor : ℚ := 180 / 139
def hitProbability : ℚ := 1 - (1 - gamma)^4

theorem parameter_ranges :
    0 < gamma ∧ gamma < delta ∧ delta < 1/2 ∧
    1 < boost ∧ 0 < reserve ∧ 0 < rho ∧ rho < 1 ∧
    0 < eta ∧ eta < 1 ∧ 0 < invest ∧ invest < 1 := by
  norm_num [gamma, delta, boost, reserve, rho, eta, invest]

theorem density_identity : density = 729 / 278 := by
  norm_num [density, boost, delta]

theorem leaf_identity :
    boost = (81/40 : ℚ)^2 ∧
    (81/40 : ℚ) / (1 + (boost - 1) * delta) = leafFactor ∧
    1 < leafFactor := by
  norm_num [boost, delta, leafFactor]

theorem mass_identity : 1 + reserve / (1-rho) = massBound := by
  norm_num [reserve, rho, massBound]

theorem hit_probability_identity : hitProbability = 45105 / 83521 := by
  norm_num [hitProbability, gamma]

/-- The three distinct components of the transfer estimate. -/
theorem transfer_components :
    density^4 < transferBound ∧
    density^4 / (reserve * (delta-gamma)) < transferBound ∧
    density^5 / rho < transferBound := by
  norm_num [density, boost, delta, gamma, reserve, rho, transferBound]

/-- The rational lower bound on the expected logarithmic gain. -/
theorem gain_rational_certificate :
    epsilon <
      hitProbability * (532445 / 10000000) -
      (1-hitProbability) * (562398 / 10000000) := by
  norm_num [epsilon, hitProbability, gamma]

theorem failed_child_certificate :
    epsilon < sigma * branching / transferBound - badLogBound := by
  norm_num [epsilon, sigma, branching, transferBound, badLogBound]

theorem failed_parent_certificate :
    sigma < epsilon/2 - massBound * invest/(1-invest) -
      massBound * offsetBound / branching := by
  norm_num [sigma, epsilon, massBound, invest, offsetBound, branching]

theorem root_budget_certificate :
    massBound < sigma * rootCoefficient := by
  norm_num [massBound, sigma, rootCoefficient]

theorem branching_odd : Odd branching := by
  refine ⟨63750, ?_⟩
  norm_num [branching]

theorem root_coefficient_even : Even rootCoefficient := by
  refine ⟨5200, ?_⟩
  norm_num [rootCoefficient]

/-- Eight Taylor terms, with mathlib's proved geometric remainder. -/
theorem log_plus_lower : (532445 / 10000000 : ℝ) < Real.log (135/128) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (-7/128 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hlo := (abs_le.mp h).1
  linarith

theorem log_plus_upper : Real.log (135/128) < (532446 / 10000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (-7/128 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hhi := (abs_le.mp h).2
  linarith

theorem log_minus_lower : -(562398 / 10000000 : ℝ) < Real.log (121/128) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (7/128 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hlo := (abs_le.mp h).1
  linarith

theorem log_two_upper : Real.log (2 : ℝ) < (13863 / 20000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add
    (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem actual_gain_bound :
    (1443 / 500000 : ℝ) <
      (45105/83521 : ℝ) * Real.log (135/128) +
      (1 - 45105/83521 : ℝ) * Real.log (121/128) := by
  have hp := log_plus_lower
  have hm := log_minus_lower
  linarith

theorem actual_bad_log_bound :
    -Real.log (121/128 : ℝ) < (703 / 12500 : ℝ) := by
  have h := log_minus_lower
  linarith

theorem actual_investment_loss_bound :
    -Real.log (131071/131072 : ℝ) ≤ (1/131071 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos
    (x := (131072/131071 : ℝ)) (by norm_num)
  rw [show (131072/131071 : ℝ) = (131071/131072 : ℝ)⁻¹ by norm_num,
    Real.log_inv] at h
  norm_num at h
  exact h

/-- K=1+eta is used in the bonus; K/c=138240. -/
theorem actual_offset_bound :
    Real.log (138240 : ℝ) < (11837 / 1000 : ℝ) := by
  have hp := log_plus_upper
  have h2 := log_two_upper
  rw [show (138240 : ℝ) = (135/128 : ℝ) * (2:ℝ)^17 by norm_num,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
  linarith

/-- The failed-child numerical inequality with the actual logarithmic loss. -/
theorem actual_failed_child_payment :
    (1443/500000 : ℝ) <
      (283/400000 : ℝ) * 127501 / 1525 + Real.log (121/128) := by
  have h := actual_bad_log_bound
  linarith

/-- The failed-parent numerical inequality with the actual investment and
    bonus-offset logarithms.  The recursion lemma using it is not formalized. -/
theorem actual_failed_parent_charge :
    (283/400000 : ℝ) < (1443/500000 : ℝ)/2 +
      (8599/1175 : ℝ) * Real.log (131071/131072) -
      (8599/1175 : ℝ) * Real.log 138240 / 127501 := by
  have hc := actual_investment_loss_bound
  have hb := actual_offset_bound
  linarith

/-- A geometric reserve profile is the smallest profile compatible with a
    fixed one-step ratio lower bound.  This does not claim global optimality
    of the search algorithm or of the numerical parameters. -/
theorem reserve_profile_lower_bound (w : ℕ → ℝ) (a q : ℝ)
    (hq : 0 ≤ q) (hzero : a ≤ w 0)
    (hstep : ∀ j : ℕ, q * w j ≤ w (j+1)) :
    ∀ j : ℕ, a * q^j ≤ w j := by
  intro j
  induction j with
  | zero => simpa using hzero
  | succ j ih =>
      calc
        a * q^(j+1) = q * (a * q^j) := by ring
        _ ≤ q * w j := mul_le_mul_of_nonneg_left ih hq
        _ ≤ w (j+1) := hstep j

/-- A pure exact-integer certificate; no numerical logarithms occur here. -/
theorem tree_power_certificate :
    (127501 : ℝ)^2 < (180/139 : ℝ)^91 := by
  norm_num

theorem tree_exponent_lt :
    Real.log (127501 : ℝ) / Real.log (180/139 : ℝ) < (91/2 : ℝ) := by
  have ha : 0 < Real.log (180/139 : ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_lt_log (by positivity : (0:ℝ) < (127501:ℝ)^2)
    tree_power_certificate
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  apply (div_lt_iff₀ ha).2
  linarith

/-- Algebraic exponent consequence for the stated new k=4, b=6 ledger only.
    This is not itself a Big-O running-time theorem. -/
theorem ledger_exponent_lt_280 :
    10 + 5 * (Real.log (127501 : ℝ) / Real.log (180/139 : ℝ)) + 7*6 < 280 := by
  have h := tree_exponent_lt
  linarith

namespace Baseline

/-- Exact certificates for the previously delivered four-slot parameters. -/
theorem failed_child :
    (1/350 : ℚ) < 131073/(1500*1400) - 1/17 := by norm_num

theorem failed_parent :
    (1/1500 : ℚ) < 1/700 - (83/11)/131071 - (83/11)*12/131073 := by
  norm_num

theorem root_budget : (83/11 : ℚ) < (1/1500)*12000 := by norm_num

end Baseline
end
end LPCompression.Parameters
