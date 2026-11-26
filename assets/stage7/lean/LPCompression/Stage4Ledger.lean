import LPCompression.SearchImproved
import LPCompression.SearchStage4

/-!
# Batched-market exponent ledger

This file checks the substitution and strict margins in the written Stage 4
operation-count proof.  The runtime of an implemented LP solver is not a
definition or a theorem in this file.

The minimax lemma is a limitation of this two-term cost expression, not a
lower bound on the runtime of LP or on all ways of implementing batching.
-/

namespace LPCompression.Stage4Ledger

noncomputable section

def oldTreeExponent : ℝ := Real.log 20401 / Real.log (22 / 17)
def treeExponent : ℝ := Real.log 21805 / Real.log (188 / 145)
def batchExponent : ℝ := 2533 / 75

theorem substitution (a k : ℝ) :
    7 + 5 * (a + 6) + 6 - k = 43 + 5 * a - k ∧
    10 + (a + 6) + 4 * k + 2 * 6 = 28 + a + 4 * k ∧
    7 + 4 * (a + 6) + 6 = 37 + 4 * a ∧
    17 + (a + 6) + 4 * 6 = 47 + a ∧
    25 + (a + 6) = 31 + a ∧
    (2 : ℝ) + 26 = 28 := by
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  norm_num

theorem balanced_batch (a : ℝ) :
    43 + 5 * a - (15 + 4 * a) / 5 = 40 + (21 / 5) * a ∧
    28 + a + 4 * ((15 + 4 * a) / 5) = 40 + (21 / 5) * a := by
  constructor <;> ring

theorem two_term_ledger_minimax (a k : ℝ) :
    40 + (21 / 5) * a ≤ max (43 + 5 * a - k) (28 + a + 4 * k) := by
  have h₁ := le_max_left (43 + 5 * a - k) (28 + a + 4 * k)
  have h₂ := le_max_right (43 + 5 * a - k) (28 + a + 4 * k)
  linarith

/-- A conditional limitation of this cost expression only.  The premise
comes from a separately stated fixed-template analysis, not an LP axiom. -/
theorem template_ledger_margin (a k : ℝ) (ha : 192 / 5 < a) :
    5032 / 25 < max (43 + 5 * a - k) (28 + a + 4 * k) := by
  have h := two_term_ledger_minimax a k
  linarith

theorem rational_batch_choice :
    (15 + 4 * (577 / 15 : ℝ)) / 5 = batchExponent ∧
    40 + (21 / 5 : ℝ) * (577 / 15) = 5039 / 25 := by
  norm_num [batchExponent]

/-- The previous search certificate already suffices for the integer 202. -/
theorem old_parameters_all_below_2017_div_10 :
    43 + 5 * oldTreeExponent - (169 / 5) < 2017 / 10 ∧
    28 + oldTreeExponent + 4 * (169 / 5) < 2017 / 10 ∧
    37 + 4 * oldTreeExponent < 2017 / 10 ∧
    47 + oldTreeExponent < 2017 / 10 ∧
    31 + oldTreeExponent < 2017 / 10 ∧
    (28 : ℝ) < 2017 / 10 := by
  have h : oldTreeExponent < 77 / 2 := SearchImproved.tree_exponent_lt
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  norm_num

/-- New rational parameters and one rational batch exponent give a common
strict bound 201.56 on all six powers, before absorbing fixed logarithms. -/
theorem all_exponents_below_5039_div_25 :
    43 + 5 * treeExponent - batchExponent < 5039 / 25 ∧
    28 + treeExponent + 4 * batchExponent < 5039 / 25 ∧
    37 + 4 * treeExponent < 5039 / 25 ∧
    47 + treeExponent < 5039 / 25 ∧
    31 + treeExponent < 5039 / 25 ∧
    (28 : ℝ) < 5039 / 25 := by
  have h : treeExponent < 577 / 15 := SearchStage4.tree_exponent_lt
  unfold batchExponent
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  norm_num

theorem all_exponents_below_202 :
    43 + 5 * treeExponent - batchExponent < 202 ∧
    28 + treeExponent + 4 * batchExponent < 202 ∧
    37 + 4 * treeExponent < 202 ∧
    47 + treeExponent < 202 ∧
    31 + treeExponent < 202 ∧
    (28 : ℝ) < 202 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := all_exponents_below_5039_div_25
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  linarith

theorem rebuilding_exponent_lt_separator :
    43 + 5 * treeExponent - batchExponent <
      28 + treeExponent + 4 * batchExponent := by
  have h : treeExponent < 577 / 15 := SearchStage4.tree_exponent_lt
  unfold batchExponent
  linarith

theorem query_exponent :
    2 + (treeExponent + 6) = treeExponent + 8 ∧
    treeExponent + 8 < 697 / 15 ∧ treeExponent + 8 < 47 := by
  have h : treeExponent < 577 / 15 := SearchStage4.tree_exponent_lt
  constructor
  · ring
  constructor <;> linarith

/-- This is only arithmetic for a stated future conditional Q^4 cost. -/
theorem conditional_fourth_power_target :
    7 + 4 * (treeExponent + 6) + 6 = 37 + 4 * treeExponent ∧
    37 + 4 * treeExponent < 191 := by
  have h : treeExponent < 577 / 15 := SearchStage4.tree_exponent_lt
  constructor
  · ring
  · linarith

/-- This is only arithmetic for a stated future conditional Q^3 cost. -/
theorem conditional_third_power_target :
    7 + 3 * (treeExponent + 6) + 6 = 31 + 3 * treeExponent ∧
    31 + 3 * treeExponent < 147 := by
  have h : treeExponent < 577 / 15 := SearchStage4.tree_exponent_lt
  constructor
  · ring
  · linarith

theorem remaining_optimizer_exponent_below_86 :
    47 + treeExponent < 86 := by
  have h : treeExponent < 577 / 15 := SearchStage4.tree_exponent_lt
  linarith

end

end LPCompression.Stage4Ledger
