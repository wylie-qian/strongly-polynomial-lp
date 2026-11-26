import Mathlib.Tactic

/-!
# Finite integer witnesses for the fixed-direction local cones

The four-dimensional market arrangement uses differences among five
coordinates, with the zeroth coordinate fixed to zero.  Every realizable
pattern of strict comparisons and equalities has an integer witness in
[-4,4]^4.  Thus rebuilding can enumerate a fixed finite set of directions;
it does not need an unimplemented constant-dimensional LP oracle.

This module proves the finite order-pattern statement.  The complete
arrangement enumeration and its runtime remain in the mathematical notes.
-/

namespace LPCompression.LocalCone

noncomputable section

variable {ι : Type*} [Fintype ι]

def lowerSet (x : ι → ℝ) (i : ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j => x j < x i)

def orderRank (x : ι → ℝ) (i : ι) : ℕ := (lowerSet x i).card

theorem mem_lowerSet (x : ι → ℝ) (i j : ι) :
    j ∈ lowerSet x i ↔ x j < x i := by
  classical
  simp [lowerSet]

theorem orderRank_mono (x : ι → ℝ) (i j : ι) (h : x i ≤ x j) :
    orderRank x i ≤ orderRank x j := by
  apply Finset.card_le_card
  intro k hk
  exact (mem_lowerSet x j k).mpr
    (lt_of_lt_of_le ((mem_lowerSet x i k).mp hk) h)

theorem orderRank_strictMono (x : ι → ℝ) (i j : ι) (h : x i < x j) :
    orderRank x i < orderRank x j := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    exact (mem_lowerSet x j k).mpr
      (lt_trans ((mem_lowerSet x i k).mp hk) h)
  · intro heq
    have hi : i ∈ lowerSet x j := (mem_lowerSet x j i).mpr h
    rw [← heq] at hi
    exact (lt_irrefl (x i)) ((mem_lowerSet x i i).mp hi)

theorem orderRank_lt_iff (x : ι → ℝ) (i j : ι) :
    orderRank x i < orderRank x j ↔ x i < x j := by
  constructor
  · intro hr
    by_contra h
    have hrev := orderRank_mono x j i (le_of_not_gt h)
    omega
  · exact orderRank_strictMono x i j

theorem orderRank_eq_iff (x : ι → ℝ) (i j : ι) :
    orderRank x i = orderRank x j ↔ x i = x j := by
  constructor
  · intro hr
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · have := orderRank_strictMono x i j h
      omega
    · exact h
    · have := orderRank_strictMono x j i h
      omega
  · intro h
    exact le_antisymm (orderRank_mono x i j h.le)
      (orderRank_mono x j i h.ge)

theorem orderRank_lt_card (x : ι → ℝ) (i : ι) :
    orderRank x i < Fintype.card ι := by
  classical
  change (lowerSet x i).card < Finset.univ.card
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  intro h
  have hi : i ∈ lowerSet x i := by rw [h]; exact Finset.mem_univ i
  exact (lt_irrefl (x i)) ((mem_lowerSet x i i).mp hi)

def centeredRank (x : ι → ℝ) (anchor i : ι) : ℤ :=
  (orderRank x i : ℤ) - (orderRank x anchor : ℤ)

theorem centeredRank_anchor (x : ι → ℝ) (anchor : ι) :
    centeredRank x anchor anchor = 0 := by simp [centeredRank]

theorem centeredRank_lt_iff (x : ι → ℝ) (anchor i j : ι) :
    centeredRank x anchor i < centeredRank x anchor j ↔ x i < x j := by
  unfold centeredRank
  rw [sub_lt_sub_iff_right]
  exact_mod_cast orderRank_lt_iff x i j

theorem centeredRank_eq_iff (x : ι → ℝ) (anchor i j : ι) :
    centeredRank x anchor i = centeredRank x anchor j ↔ x i = x j := by
  unfold centeredRank
  rw [sub_left_inj]
  exact_mod_cast orderRank_eq_iff x i j

theorem centeredRank_five_bounds (x : Fin 5 → ℝ) (i : Fin 5) :
    -4 ≤ centeredRank x 0 i ∧ centeredRank x 0 i ≤ 4 := by
  have hi := orderRank_lt_card x i
  have hzero := orderRank_lt_card x 0
  simp only [Fintype.card_fin] at hi hzero
  unfold centeredRank
  omega

/-- All strict signs and all ties among five values can be realized by a
bounded integer vector whose zeroth coordinate is zero. -/
theorem exists_bounded_integer_order_witness (x : Fin 5 → ℝ) :
    ∃ w : Fin 5 → ℤ, w 0 = 0 ∧
      (∀ i, -4 ≤ w i ∧ w i ≤ 4) ∧
      (∀ i j, w i < w j ↔ x i < x j) ∧
      (∀ i j, w i = w j ↔ x i = x j) := by
  refine ⟨centeredRank x 0, centeredRank_anchor x 0, ?_, ?_, ?_⟩
  · exact centeredRank_five_bounds x
  · exact centeredRank_lt_iff x 0
  · exact centeredRank_eq_iff x 0

end

end LPCompression.LocalCone
