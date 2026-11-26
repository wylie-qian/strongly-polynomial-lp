import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact exponent comparisons

This module proves the logarithmic search exponent comparison and the algebra
of two proposed cost ledgers. It does not derive either operation-count ledger
from a RAM implementation, nor prove the complete LP algorithm's complexity.
-/

namespace LPCompression

set_option autoImplicit false

/-- The retuned four-slot search tree's dimension exponent. -/
noncomputable def refinedTreeExponent : ℝ := Real.log 127501 / Real.log (180 / 139)

/-- Exact integer/rational certificate, with no floating-point approximation. -/
theorem refined_power_certificate : (127501 : ℝ)^2 < (180 / 139 : ℝ)^91 := by
  norm_num

/-- A rational upper bound on the actual logarithmic exponent. -/
theorem refinedTreeExponent_lt : refinedTreeExponent < 91 / 2 := by
  have hbase : (1 : ℝ) < 180 / 139 := by norm_num
  have hlog : 0 < Real.log (180 / 139) := Real.log_pos hbase
  have h := Real.log_lt_log (show (0 : ℝ) < 127501^2 by positivity)
    refined_power_certificate
  rw [Real.log_pow, Real.log_pow] at h
  dsimp [refinedTreeExponent]
  apply (div_lt_iff₀ hlog).2
  norm_num at h
  linarith

theorem direct_market_ledger_identity (a : ℝ) :
    10 + 5*(a+6) + 2*6 = 52 + 5*a := by ring

theorem direct_market_exponent_lt_280 : 52 + 5*refinedTreeExponent < 280 := by
  have h := refinedTreeExponent_lt
  linarith

theorem cached_market_ledger_identity (a : ℝ) :
    8 + 5*(a+6) + 6 = 44 + 5*a := by ring

/-- This numerical implication is independent of the still-separate proof
that the cached market implementation satisfies its stated cost ledger. -/
theorem cached_market_exponent_lt_272 : 44 + 5*refinedTreeExponent < 272 := by
  have h := refinedTreeExponent_lt
  linarith

theorem ellipsoid_control_ledger_identity (a : ℝ) :
    18 + (a+6) + 4*6 = a+48 := by ring

theorem ellipsoid_control_exponent_lt_94 : refinedTreeExponent + 48 < 94 := by
  have h := refinedTreeExponent_lt
  linarith

theorem calibration_ledger_identity (a : ℝ) :
    3 + 23 + (a+6) = a+32 := by ring

theorem calibration_exponent_lt_78 : refinedTreeExponent + 32 < 78 := by
  have h := refinedTreeExponent_lt
  linarith

end LPCompression
