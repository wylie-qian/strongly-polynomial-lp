import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compress the magnitudes in a signed two-row block by ranking the
column ratios, with the same rank assigned to equal ratios. -/

namespace LPBounds

open Finset

/-- After scaling the first entry in each column to magnitude one, give the
second the number of columns with ratio at most its own. -/
noncomputable def columnRatioRank {ι : Type*} [Fintype ι] (q : ι → ℝ) (i : ι) : ℕ :=
  (univ.filter fun j => q j ≤ q i).card

theorem columnRatioRank_bounds {ι : Type*} [Fintype ι] (q : ι → ℝ) (i : ι) :
    0 < columnRatioRank q i ∧ columnRatioRank q i ≤ Fintype.card ι := by
  classical
  constructor
  · exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  · exact card_le_card (filter_subset _ _)

theorem columnRatioRank_lt_iff {ι : Type*} [Fintype ι] (q : ι → ℝ) (i j : ι) :
    columnRatioRank q i < columnRatioRank q j ↔ q i < q j := by
  classical
  have mono {a b : ι} (h : q a ≤ q b) :
      (univ.filter fun t => q t ≤ q a) ⊆ (univ.filter fun t => q t ≤ q b) := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.trans h⟩
  constructor
  · intro hr
    by_contra! h
    exact (not_lt_of_ge (card_le_card (mono h))) hr
  · intro h
    apply card_lt_card
    refine (ssubset_iff_subset_ne).mpr ⟨mono h.le, ?_⟩
    intro heq
    have hj : j ∈ (univ.filter fun t => q t ≤ q j) := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    rw [← heq] at hj
    exact (not_le_of_gt h) (mem_filter.mp hj).2

/-- A signed minor of the normalized two-row matrix is a sum of two signed
positive magnitudes. This covers either sign of both products and exact ties. -/
theorem twoRowMinor_positive_iff {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ t, 0 < q t) (i j : ι) (s t : ℝ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    0 < s * q j - t * q i ↔
    0 < s * (columnRatioRank q j : ℝ) - t * (columnRatioRank q i : ℝ) := by
  have hi : (0 : ℝ) < columnRatioRank q i := by exact_mod_cast (columnRatioRank_bounds q i).1
  have hj : (0 : ℝ) < columnRatioRank q j := by exact_mod_cast (columnRatioRank_bounds q j).1
  have h₁ : (columnRatioRank q i : ℝ) < columnRatioRank q j ↔ q i < q j := by
    exact_mod_cast columnRatioRank_lt_iff q i j
  have h₂ : (columnRatioRank q j : ℝ) < columnRatioRank q i ↔ q j < q i := by
    exact_mod_cast columnRatioRank_lt_iff q j i
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simpa only [one_mul, sub_pos] using h₁.symm
  · constructor <;> intro _ <;> linarith [hq i, hq j]
  · constructor <;> intro h <;> linarith [hq i, hq j]
  · simpa only [neg_one_mul, neg_sub_neg, sub_pos] using h₂.symm

/-- Recover equality as well as both strict signs, so a degenerate basis is
transported without a perturbation. -/
theorem twoRowMinor_signTests {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ a, 0 < q a) (i j : ι) (s t : ℝ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    let d := s * q j - t * q i
    let e := s * (columnRatioRank q j : ℝ) - t * (columnRatioRank q i : ℝ)
    (0 < d ↔ 0 < e) ∧ (d < 0 ↔ e < 0) ∧ (d = 0 ↔ e = 0) := by
  dsimp only
  have pos := twoRowMinor_positive_iff q hq i j s t hs ht
  have rev := twoRowMinor_positive_iff q hq j i t s ht hs
  simp only [sub_pos] at pos rev
  simp only [sub_pos, sub_neg, sub_eq_zero]
  refine ⟨pos, rev, ?_⟩
  simp only [le_antisymm_iff, ← not_lt, pos, rev]

end LPBounds
