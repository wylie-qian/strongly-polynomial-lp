import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Numerical certificates for the four-slot search used in the Stage 5 ledger

The charged investment and the per-hit adjustment are dyadic. The leaf
growth uses the square root of the boost, whereas the transfer inequalities
use its full value. The claims concern the hypotheses and cost expressions
of the search template.
-/

namespace LPBounds

noncomputable section

private theorem searchLogPlus :
    (66124177 / 1000000000 : ℝ) < Real.log (547 / 512) ∧
      Real.log (547 / 512) < 66124178 / 1000000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-35 / 512 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith

private theorem searchLogMinus :
    -(70808135 / 1000000000 : ℝ) < Real.log (477 / 512) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (35 / 512 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hl := (abs_le.mp h).1
  linarith

private theorem searchLogOffset :
    Real.log (70016 / 3 : ℝ) < 1005792 / 100000 := by
  have h2 := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 6
  have h3 := Real.sum_range_le_log_div (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h2 h3
  have hp := searchLogPlus.2
  rw [show (70016 / 3 : ℝ) = ((547 / 512 : ℝ) * (2 : ℝ)^16) / 3 by norm_num,
    Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  norm_num
  linarith

private theorem searchLogInvestment :
    -(3 / 65533 : ℝ) ≤ Real.log (65533 / 65536) := by
  have h := Real.log_le_sub_one_of_pos (x := (65536 / 65533 : ℝ)) (by norm_num)
  rw [show (65536 / 65533 : ℝ) = (65533 / 65536 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  norm_num at h
  linarith

namespace FourSlotCandidate

def delta : ℝ := 47 / 260
def boost : ℝ := (501 / 250 : ℝ)^2
def reserve : ℝ := 81163 / 100000
def rho : ℝ := 38132 / 100000
def eta : ℝ := 35 / 512
def invest : ℝ := 3 / 65536
def branching : ℕ := 22037
def rootCoefficient : ℕ := 2200
def epsilon : ℝ := 4446078 / 1000000000
def sigma : ℝ := 1062038 / 1000000000
def transferBound : ℝ := 311
def massBound : ℝ := 2311874 / 1000000
def density : ℝ := boost / (1 + (boost - 1) * delta)
def leafFactor : ℝ := Real.sqrt boost / (1 + (boost - 1) * delta)
def hitProbability : ℝ := 1 - (1 - delta)^4
def treeExponent : ℝ := Real.log branching / Real.log leafFactor
def oldTreeExponent : ℝ := Real.log 21805 / Real.log (188 / 145)

end FourSlotCandidate

open FourSlotCandidate

/-- Domain, parity and dyadic arithmetic requirements of the four-slot candidate. -/
theorem fourSlot_parameters :
    0 < delta ∧ delta < 1 / 2 ∧ 1 < boost ∧ 0 < reserve ∧ 0 < rho ∧ rho < 1 ∧
    0 < eta ∧ eta < 1 ∧ 0 < invest ∧ invest < 1 ∧ 0 < epsilon ∧ 0 < sigma ∧
    eta = 35 / (2 : ℝ)^9 ∧ invest = 3 / (2 : ℝ)^16 ∧
    Odd branching ∧ Even rootCoefficient := by
  norm_num [delta, boost, reserve, rho, eta, invest, epsilon, sigma, branching, rootCoefficient]
  exact ⟨⟨11018, rfl⟩, ⟨1100, rfl⟩⟩

/-- The exact leaf, density, and hit probability, and conservative bounds for
the reserve mass and all three transfer terms. -/
theorem fourSlot_transfer :
    leafFactor = 10855000 / 8369849 ∧ 1 < leafFactor ∧
    density = 21753420 / 8369849 ∧ hitProbability = 2511413839 / 4569760000 ∧
    1 + reserve / (1 - rho) < massBound ∧
    density^4 < transferBound ∧ density^4 / (reserve * delta) < transferBound ∧
    density^5 / rho < transferBound := by
  have hs : Real.sqrt boost = 501 / 250 := Real.sqrt_sq (by norm_num)
  unfold leafFactor
  rw [hs]
  norm_num [density, hitProbability, delta, boost, reserve, rho, massBound, transferBound]

/-- Expected good-child log gain, failed-child payment, failed-parent charge,
and root budget with the actual logarithms in the recursion. -/
theorem fourSlot_payments :
    epsilon < hitProbability * Real.log (1 + eta) +
      (1 - hitProbability) * Real.log (1 - eta) ∧
    epsilon < sigma * branching / transferBound + Real.log (1 - eta) ∧
    sigma < epsilon / 2 + massBound * Real.log (1 - invest) -
      massBound * Real.log ((1 + eta) / invest) / branching ∧
    massBound < sigma * rootCoefficient := by
  have hp := searchLogPlus.1
  have hm := searchLogMinus
  have hi := searchLogInvestment
  have ho := searchLogOffset
  norm_num [epsilon, sigma, hitProbability, delta, eta, invest, transferBound, massBound,
    branching, rootCoefficient]
  exact ⟨by linarith, by linarith, by linarith⟩

set_option exponentiation.threshold 2000 in
private theorem searchPowerComparison :
    (22037 : ℝ)^43 < (10855000 / 8369849 : ℝ)^1654 ∧
    (188 / 145 : ℝ)^1654 < (21805 : ℝ)^43 := by
  norm_num

/-- The same rational number strictly separates the two actual log ratios. -/
theorem fourSlot_exponent_comparison :
    treeExponent < 1654 / 43 ∧ 1654 / 43 < oldTreeExponent := by
  have hnew := Real.log_lt_log (by positivity : (0 : ℝ) < (22037 : ℝ)^43)
    searchPowerComparison.1
  have hold := Real.log_lt_log (by positivity : (0 : ℝ) < (188 / 145 : ℝ)^1654)
    searchPowerComparison.2
  rw [Real.log_pow, Real.log_pow] at hnew hold
  have h1 : 0 < Real.log (10855000 / 8369849 : ℝ) := Real.log_pos (by norm_num)
  have h0 : 0 < Real.log (188 / 145 : ℝ) := Real.log_pos (by norm_num)
  rw [treeExponent, fourSlot_transfer.1, oldTreeExponent]
  change Real.log 22037 / Real.log (10855000 / 8369849 : ℝ) < 1654 / 43 ∧ _
  constructor
  · apply (div_lt_iff₀ h1).2
    linarith
  · apply (lt_div_iff₀ h0).2
    linarith

/-- Strict improvement of both Stage 5 cost expressions over their previous
parameter values, with rational separators for the scalar and bit exponents. -/
theorem fourSlot_ledger_improvement :
    39 + 4 * treeExponent < 8293 / 43 ∧
      8293 / 43 < 39 + 4 * oldTreeExponent ∧
    45 + 4 * treeExponent < 8551 / 43 ∧
      8551 / 43 < 45 + 4 * oldTreeExponent := by
  obtain ⟨hnew, hold⟩ := fourSlot_exponent_comparison
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end
end LPBounds
