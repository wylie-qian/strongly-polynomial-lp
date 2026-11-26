import LPBounds.ChartDecision

/-! Recovery of both maximal nonnegative supports from a terminal
    projection whose inequalities carry nonnegative multipliers. -/

namespace LPBounds
noncomputable section
open scoped BigOperators

variable {I J K : Type*}

/-- A side has a witness strictly positive at the specified coordinate. -/
def frontierPositiveAt (S : (J → ℝ) → Prop) (j : J) : Prop :=
  ∃ x, S x ∧ (∀ t, 0 ≤ x t) ∧ 0 < x j

/-- The sum of the rows of the terminal multiplier matrix. -/
def frontierSum [Fintype K] (L : K → J → ℝ) (j : J) : ℝ := ∑ k, L k j

private theorem frontier_coordinate_product [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {w v : J → ℝ} (hw : chartRow A w) (hv : chartNull A v)
    (wn : ∀ j, 0 ≤ w j) (vn : ∀ j, 0 ≤ v j) (j : J) : w j * v j = 0 := by
  have h := Finset.single_le_sum (fun t _ => mul_nonneg (wn t) (vn t)) (Finset.mem_univ j)
  rw [chartRow_dot_null hw hv] at h
  exact le_antisymm h (mul_nonneg (wn j) (vn j))

/-- If the two verified witnesses cover every coordinate, each of them
    contains every coordinate attainable on its side. -/
theorem frontier_complementary_maximal [Fintype I] [Fintype J]
    {A : Matrix I J ℝ} {w v : J → ℝ} (hw : chartRow A w) (hv : chartNull A v)
    (wn : ∀ j, 0 ≤ w j) (vn : ∀ j, 0 ≤ v j) (cover : ∀ j, 0 < w j ∨ 0 < v j) :
    (∀ j, frontierPositiveAt (chartRow A) j ↔ 0 < w j) ∧
      (∀ j, frontierPositiveAt (chartNull A) j ↔ 0 < v j) := by
  constructor
  · intro j
    constructor
    · rintro ⟨z, hz, zn, zj⟩
      rcases cover j with wj | vj
      · exact wj
      · exact ((mul_pos zj vj).ne' (frontier_coordinate_product hz hv zn vn j)).elim
    · exact fun wj => ⟨w, hw, wn, wj⟩
  · intro j
    constructor
    · rintro ⟨z, hz, zn, zj⟩
      rcases cover j with wj | vj
      · exact ((mul_pos wj zj).ne' (frontier_coordinate_product hw hz wn zn j)).elim
      · exact vj
    · exact fun vj => ⟨v, hv, vn, vj⟩

/-- Given the terminal projection and its reverse substitution, one
    right-hand side recovers a row witness and the summed multipliers give
    its complementary null witness. Both supports are maximal. -/
theorem frontier_terminal_recovery [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℝ) (L : K → J → ℝ) (hL : ∀ k j, 0 ≤ L k j)
    (hker : ∀ k, chartNull A (L k))
    (recover : ∀ b : J → ℝ, (∀ k, (∑ j, L k j * b j) ≤ 0) →
      ∃ w, chartRow A w ∧ ∀ j, b j ≤ w j) :
    chartNull A (frontierSum L) ∧ (∀ j, 0 ≤ frontierSum L j) ∧
      ∃ w, chartRow A w ∧ (∀ j, 0 ≤ w j) ∧
        (∀ j, 0 < w j ↔ frontierSum L j = 0) ∧
        (∀ j, frontierPositiveAt (chartRow A) j ↔ 0 < w j) ∧
        (∀ j, frontierPositiveAt (chartNull A) j ↔ 0 < frontierSum L j) := by
  classical
  let v := frontierSum L
  have vn : ∀ j, 0 ≤ v j := fun j => Finset.sum_nonneg fun k _ => hL k j
  have hv : chartNull A v := by
    intro i
    change (∑ j, A i j * ∑ k, L k j) = 0
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => hker k i
  have hs (k : K) (j : J) : L k j ≤ v j :=
    Finset.single_le_sum (fun t _ => hL t j) (Finset.mem_univ k)
  let b : J → ℝ := fun j => if v j = 0 then 1 else 0
  have allowed (k : K) : (∑ j, L k j * b j) ≤ 0 := by
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : v j = 0
    · have eq : L k j = 0 := le_antisymm (by simpa only [h] using hs k j) (hL k j)
      rw [eq, zero_mul]
    · simp [b, h]
  obtain ⟨w, hw, wb⟩ := recover b allowed
  have wn (j : J) : 0 ≤ w j := by
    apply le_trans _ (wb j)
    by_cases h : v j = 0 <;> simp [b, h]
  have strict (j : J) : 0 < w j ↔ v j = 0 := by
    constructor
    · intro hj
      exact (mul_eq_zero.mp (frontier_coordinate_product hw hv wn vn j)).resolve_left hj.ne'
    · intro hj
      have h₁ : 1 ≤ w j := by simpa [b, hj] using wb j
      exact zero_lt_one.trans_le h₁
  have cover (j : J) : 0 < w j ∨ 0 < v j := by
    by_cases h : v j = 0
    · exact Or.inl ((strict j).2 h)
    · exact Or.inr (lt_of_le_of_ne (vn j) (Ne.symm h))
  exact ⟨hv, vn, w, hw, wn, strict, frontier_complementary_maximal hw hv wn vn cover⟩

end
end LPBounds
