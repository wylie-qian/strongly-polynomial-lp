import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic

/-! Subset-sum recovery of the capacities of a bounded-arity market cut. -/
namespace LPBounds
noncomputable section
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- A query at S gives the total mass of the hyperedges contained in S. -/
def containedWeight (a : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ S.powerset, a T

/-- All smaller subsets can be removed from the query to recover the weight
of this exact subset. This holds for zero capacities and the empty set. -/
theorem recover_containedWeight (a : Finset ι → ℝ) (S : Finset ι) :
    a S = containedWeight a S - ∑ T ∈ S.powerset.erase S, a T := by
  have h : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  apply (eq_sub_iff_add_eq).2
  rw [add_comm]
  exact Finset.sum_erase_add _ a h

/-- Only sets of cardinality at most k have to be queried when all larger
capacities are zero. -/
theorem bounded_hyperedges_identified {k : ℕ} (a b : Finset ι → ℝ)
    (ha : ∀ S, k < S.card → a S = 0) (hb : ∀ S, k < S.card → b S = 0)
    (hq : ∀ S, S.card ≤ k → containedWeight a S = containedWeight b S) :
    a = b := by
  funext S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hk : S.card ≤ k
    · rw [recover_containedWeight a S, recover_containedWeight b S, hq S hk]
      congr 1
      apply Finset.sum_congr rfl
      intro T hT
      exact ih T ((Finset.mem_powerset.mp (Finset.mem_erase.mp hT).2).ssubset_of_ne
        (Finset.mem_erase.mp hT).1)
    · rw [ha S (Nat.lt_of_not_ge hk), hb S (Nat.lt_of_not_ge hk)]

end
end LPBounds
