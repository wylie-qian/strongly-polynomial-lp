import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Stage 4: refined constants and analytic necessary conditions

The rational parameters below refine the previously proved quantile-tail
template. We prove the real logarithm bounds and exponent certificate, as well
as two analytic reductions used to study limitations of that fixed template:
the investment-overhead lower bound and the reserve-mass tradeoff.

The separate all-rational interval verifier is not executed or trusted by Lean
here. Its global parameter-box exclusion is an external finite certificate,
not a Lean theorem and not a lower bound for general LP algorithms. Neither
this module nor earlier local certificates formalize the complete LP Big-O.
-/

namespace LPCompression.SearchStage4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def delta : ℚ := 17/94
def boost : ℚ := 4
def reserve : ℚ := 81/100
def rho : ℚ := 19/50
def eta : ℚ := 35/512
def invest : ℚ := 3/65536
def branching : ℕ := 21805
def epsilon : ℚ := 44707/10000000
def sigma : ℚ := 10657/10000000
def massBound : ℚ := 143/62
def transferBound : ℚ := 15433/50
def badLogBound : ℚ := 708082/10000000
def offsetBound : ℚ := 1005792/100000
def rootCoefficient : ℕ := 2200
def density : ℚ := boost/(1+(boost-1)*delta)
def leafFactor : ℚ := 188/145
def hitProbability : ℚ := 1-(1-delta)^4

theorem parameter_ranges :
    0 < delta ∧ delta < 1/2 ∧ 1 < boost ∧ 0 < reserve ∧
    0 < rho ∧ rho < 1 ∧ 0 < eta ∧ eta < 1 ∧
    0 < invest ∧ invest < 1 := by
  norm_num [delta, boost, reserve, rho, eta, invest]

theorem parameter_identities :
    density = 376/145 ∧
    (2:ℚ)/(1+(boost-1)*delta) = leafFactor ∧
    1+reserve/(1-rho) = massBound ∧
    hitProbability = 42921855/78074896 := by
  norm_num [density, boost, delta, leafFactor, reserve, rho,
    massBound, hitProbability]

theorem transfer_components :
    density^4 < transferBound ∧
    density^4/(reserve*delta) < transferBound ∧
    density^5/rho < transferBound := by
  norm_num [density, boost, delta, reserve, rho, transferBound]

theorem log_plus_lower : (66124177/1000000000:ℝ) < Real.log (547/512) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (-35/512:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hlo := (abs_le.mp h).1
  linarith

theorem log_plus_upper : Real.log (547/512) < (66124178/1000000000:ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (-35/512:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hhi := (abs_le.mp h).2
  linarith

theorem log_minus_lower : -(70808135/1000000000:ℝ) < Real.log (477/512) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (35/512:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hlo := (abs_le.mp h).1
  linarith

theorem log_two_upper : Real.log (2:ℝ) < (13863/20000:ℝ) := by
  have h := Real.log_div_le_sum_range_add
    (x := (1/3:ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem log_three_lower : (109861/100000:ℝ) < Real.log 3 := by
  have h := Real.sum_range_le_log_div
    (x := (1/2:ℝ)) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem actual_gain_bound :
    (44707/10000000:ℝ) <
      (42921855/78074896:ℝ)*Real.log (547/512) +
      (1-42921855/78074896:ℝ)*Real.log (477/512) := by
  have hp := log_plus_lower
  have hm := log_minus_lower
  linarith

theorem actual_bad_log_bound :
    -Real.log (477/512:ℝ) < (708082/10000000:ℝ) := by
  have h := log_minus_lower
  linarith

theorem actual_investment_loss_bound :
    -Real.log (65533/65536:ℝ) ≤ (3/65533:ℝ) := by
  have h := Real.log_le_sub_one_of_pos
    (x := (65536/65533:ℝ)) (by norm_num)
  rw [show (65536/65533:ℝ) = (65533/65536:ℝ)⁻¹ by norm_num,
    Real.log_inv] at h
  norm_num at h
  exact h

theorem actual_offset_bound :
    Real.log (70016/3:ℝ) < (1005792/100000:ℝ) := by
  have hp := log_plus_upper
  have h2 := log_two_upper
  have h3 := log_three_lower
  rw [show (70016/3:ℝ) = ((547/512:ℝ)*(2:ℝ)^16)/3 by norm_num,
    Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
  linarith

theorem failed_child_certificate :
    epsilon < sigma*branching/transferBound-badLogBound := by
  norm_num [epsilon, sigma, branching, transferBound, badLogBound]

theorem failed_parent_certificate :
    sigma < epsilon/2-massBound*invest/(1-invest)-
      massBound*offsetBound/branching := by
  norm_num [sigma, epsilon, massBound, invest, offsetBound, branching]

theorem root_budget_certificate : massBound < sigma*rootCoefficient := by
  norm_num [massBound, sigma, rootCoefficient]

theorem branching_odd : Odd branching := by
  refine ⟨10902, ?_⟩
  norm_num [branching]

theorem root_coefficient_even : Even rootCoefficient := by
  refine ⟨1100, ?_⟩
  norm_num [rootCoefficient]

theorem actual_failed_child_payment :
    (44707/10000000:ℝ) <
      (10657/10000000:ℝ)*21805/(15433/50)+Real.log (477/512) := by
  have h := actual_bad_log_bound
  linarith

theorem actual_failed_parent_charge :
    (10657/10000000:ℝ) < (44707/10000000:ℝ)/2+
      (143/62:ℝ)*Real.log (65533/65536)-
      (143/62:ℝ)*Real.log (70016/3)/21805 := by
  have hc := actual_investment_loss_bound
  have hb := actual_offset_bound
  linarith

set_option exponentiation.threshold 1000 in
theorem tree_power_certificate : (21805:ℝ)^15 < (188/145:ℝ)^577 := by
  norm_num

theorem tree_exponent_lt :
    Real.log (21805:ℝ)/Real.log (188/145:ℝ) < (577/15:ℝ) := by
  have ha : 0 < Real.log (188/145:ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_lt_log (by positivity : (0:ℝ)<(21805:ℝ)^15)
    tree_power_certificate
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  apply (div_lt_iff₀ ha).2
  linarith

/-- Substitution into the previous b=6 shared-compression RAM ledger only. -/
theorem ram_exponent_lt_706_div_3 :
    43+5*(Real.log (21805:ℝ)/Real.log (188/145:ℝ)) < (706/3:ℝ) := by
  have h := tree_exponent_lt
  linarith

/-- The elementary minimization that eliminates the investment rate. -/
theorem investment_log_tradeoff (r c : ℝ) (hr : 1 < r) (hc : 0 < c) :
    1+Real.log (r-1) ≤ (r-1)*c-Real.log c := by
  have hx : 0 < (r-1)*c := mul_pos (sub_pos.mpr hr) hc
  have h := Real.log_le_sub_one_of_pos hx
  rw [Real.log_mul (ne_of_gt (sub_pos.mpr hr)) (ne_of_gt hc)] at h
  linarith

/-- Even using the sharper admissible bonus denominator (1-c)(1+eta), the
total investment loss plus one bonus offset costs at least 1+log(r-1). -/
theorem actual_investment_overhead_lower (r c et : ℝ)
    (hr : 1 < r) (hc0 : 0 < c) (hc1 : c < 1) (he : 0 ≤ et) :
    1+Real.log (r-1) ≤
      r*(-Real.log (1-c))+Real.log (((1-c)*(1+et))/c) := by
  have hcpos : 0 < 1-c := sub_pos.mpr hc1
  have hepos : 0 < 1+et := by linarith
  have hl := Real.log_le_sub_one_of_pos hcpos
  have helo : 0 ≤ Real.log (1+et) := Real.log_nonneg (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hl (le_of_lt (sub_pos.mpr hr))
  have hbase := investment_log_tradeoff r c hr hc0
  rw [Real.log_div (ne_of_gt (mul_pos hcpos hepos)) (ne_of_gt hc0),
    Real.log_mul (ne_of_gt hcpos) (ne_of_gt hepos)]
  nlinarith

/-- The reserve tradeoff after the componentwise constraints give
M >= 1+K/(C-G), with G=g^5 and K=g^4/delta. -/
theorem reserve_tradeoff (C G K H B M : ℝ)
    (hCG : G < C) (hK : 0 ≤ K) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hM : 1+K/(C-G) ≤ M) :
    G*H+B+2*Real.sqrt (K*B*H) ≤ C*H+M*B := by
  have hx : 0 < C-G := sub_pos.mpr hCG
  have hy : 0 ≤ (C-G)*H := mul_nonneg (le_of_lt hx) hH
  have hz : 0 ≤ K*B/(C-G) := div_nonneg (mul_nonneg hK hB) (le_of_lt hx)
  have hprod : ((C-G)*H)*(K*B/(C-G)) = K*B*H := by
    field_simp
  have hsqrt : (Real.sqrt (K*B*H))^2 = K*B*H :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hK hB) hH)
  have hsum : 2*Real.sqrt (K*B*H) ≤ (C-G)*H+K*B/(C-G) := by
    nlinarith [sq_nonneg ((C-G)*H-K*B/(C-G)), Real.sqrt_nonneg (K*B*H)]
  have hmass := mul_le_mul_of_nonneg_right hM hB
  have hmass' : B+K*B/(C-G) ≤ M*B := by
    convert hmass using 1
    ring
  nlinarith

end
end LPCompression.SearchStage4
