import LPCompression.SearchImproved

/-!
# Combined Stage 3 exponent ledger

The shared compression argument supplies O~(N^2) trees instead of O~(N^3).
The new quantile-tail argument supplies the real exponent below. This file
checks the resulting algebra and strict exponent margins for every summand.
It does not itself prove an operation count for an implemented LP solver.
-/

namespace LPCompression.LedgerImproved

noncomputable section

def treeExponent : ℝ := Real.log 20401 / Real.log (22 / 17)

/-- All four exponents in the sequential scanning ledger after substitution. -/
theorem scanning_ledger_identities (a : ℝ) :
    9 + 5*(a+6) + 2*6 = 51+5*a ∧
    13 + (a+6) + 4*6 = a+43 ∧
    25 + (a+6) = a+31 ∧
    (2:ℝ) + 26 = 28 := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  norm_num

/-- All four exponents in the logarithmic-address-cost RAM ledger. -/
theorem ram_ledger_identities (a : ℝ) :
    7 + 5*(a+6) + 6 = 43+5*a ∧
    17 + (a+6) + 4*6 = a+47 ∧
    25 + (a+6) = a+31 ∧
    (2:ℝ) + 26 = 28 := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  norm_num

/-- Every displayed scanning-ledger exponent is strictly less than 244. -/
theorem scanning_all_exponents_lt_244 :
    51+5*treeExponent < 244 ∧ treeExponent+43 < 244 ∧
    treeExponent+31 < 244 ∧ (28:ℝ) < 244 := by
  have h : treeExponent < 77/2 := SearchImproved.tree_exponent_lt
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  norm_num

/-- Every displayed RAM-ledger exponent is strictly less than 236. -/
theorem ram_all_exponents_lt_236 :
    43+5*treeExponent < 236 ∧ treeExponent+47 < 236 ∧
    treeExponent+31 < 236 ∧ (28:ℝ) < 236 := by
  have h : treeExponent < 77/2 := SearchImproved.tree_exponent_lt
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  norm_num

/-- Query count is a separate, much smaller exponent than either time bound. -/
theorem total_query_exponent_lt_47 :
    2 + (treeExponent+6) = treeExponent+8 ∧ treeExponent+8 < 47 := by
  have h : treeExponent < 77/2 := SearchImproved.tree_exponent_lt
  constructor
  · ring
  · linarith

end

end LPCompression.LedgerImproved
