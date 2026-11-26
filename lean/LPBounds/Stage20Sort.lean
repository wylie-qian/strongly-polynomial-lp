import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Fin.Embedding
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# The concrete finite sorting oracle

Merge sort is applied to the finite coordinate list using decreasing
coordinate value. The resulting list is converted to a permutation and
extended by the identity outside the finite ground set. Thus the later
regret theorem does not assume that a suitable sorting oracle exists.
-/

namespace LPBounds

noncomputable section

structure Stage20Sorter (n : ℕ) where
  order : (ℕ → ℝ) → Equiv.Perm ℕ
  ground : ∀ x, (Finset.range n).image (order x) = Finset.range n
  decreasing : ∀ (x : ℕ → ℝ) (i : ℕ), i + 1 < n → x (order x (i+1)) ≤ x (order x i)

def stage20SortedList (n : ℕ) (x : ℕ → ℝ) : List (Fin n) :=
  (List.finRange n).mergeSort (fun i j => decide (x j ≤ x i))

theorem stage20_sorted_length (n : ℕ) (x : ℕ → ℝ) :
    (stage20SortedList n x).length = n := by
  simp [stage20SortedList]

theorem stage20_sorted_nodup (n : ℕ) (x : ℕ → ℝ) :
    (stage20SortedList n x).Nodup := by
  exact (List.nodup_finRange n).mergeSort

theorem stage20_sorted_mem (n : ℕ) (x : ℕ → ℝ) (i : Fin n) :
    i ∈ stage20SortedList n x := by
  simp [stage20SortedList]

theorem stage20_sorted_pairwise (n : ℕ) (x : ℕ → ℝ) :
    (stage20SortedList n x).Pairwise (fun i j : Fin n => x j ≤ x i) := by
  have h := List.pairwise_mergeSort
    (le := fun i j : Fin n => decide (x j ≤ x i))
    (fun a b c hab hbc => by simpa using (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b => by simpa using (le_total (x b) (x a))) (List.finRange n)
  simpa [stage20SortedList] using h

def stage20FiniteOrder (n : ℕ) (x : ℕ → ℝ) : Equiv.Perm (Fin n) :=
  (finCongr (stage20_sorted_length n x).symm).trans
    ((stage20_sorted_nodup n x).getEquivOfForallMemList _ (stage20_sorted_mem n x))

def stage20SortedOrder (n : ℕ) (x : ℕ → ℝ) : Equiv.Perm ℕ :=
  (stage20FiniteOrder n x).viaFintypeEmbedding Fin.valEmbedding

theorem stage20_sorted_order_apply (n : ℕ) (x : ℕ → ℝ) (i : Fin n) :
    stage20SortedOrder n x i = (stage20FiniteOrder n x i : ℕ) := by
  exact Equiv.Perm.viaFintypeEmbedding_apply_image _ _ i

theorem stage20_sorted_ground (n : ℕ) (x : ℕ → ℝ) :
    (Finset.range n).image (stage20SortedOrder n x) = Finset.range n := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi' := Finset.mem_range.mp hi
    have heq := stage20_sorted_order_apply n x ⟨i, hi'⟩
    exact Finset.mem_range.mpr (heq ▸ (stage20FiniteOrder n x ⟨i, hi'⟩).isLt)
  · rw [Finset.card_image_of_injective _ (stage20SortedOrder n x).injective]

theorem stage20_sorted_decreasing (n : ℕ) (x : ℕ → ℝ) (i : ℕ) (hi : i+1 < n) :
    x (stage20SortedOrder n x (i+1)) ≤ x (stage20SortedOrder n x i) := by
  have hilen : i < (stage20SortedList n x).length := by
    rw [stage20_sorted_length]; omega
  have hjlen : i+1 < (stage20SortedList n x).length := by
    rw [stage20_sorted_length]; exact hi
  have h := (stage20_sorted_pairwise n x).rel_get_of_lt
    (a := ⟨i, hilen⟩) (b := ⟨i+1, hjlen⟩) (by simp)
  rw [stage20_sorted_order_apply n x ⟨i+1, hi⟩,
    stage20_sorted_order_apply n x ⟨i, by omega⟩]
  exact h

def stage20CanonicalSorter (n : ℕ) : Stage20Sorter n where
  order := stage20SortedOrder n
  ground := stage20_sorted_ground n
  decreasing := stage20_sorted_decreasing n

end
end LPBounds
