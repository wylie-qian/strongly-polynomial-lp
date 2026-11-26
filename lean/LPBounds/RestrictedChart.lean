import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Determinant identities used to share one fixed mother matrix across
coordinate-restriction trials. The sum indices put retained basis columns
first and replaced basis columns last. -/

namespace LPBounds

open scoped BigOperators Matrix

variable {I J K E : Type*} {F : Type*} [Field F]
variable [Fintype I] [Fintype J]

/-- Reading the retained pivot coordinates recovers exactly the matching
coefficients of a row-space vector in the normalized chart. -/
theorem restrictedChart_zero_pivots [DecidableEq I] (C : Matrix (I ⊕ J) K F) (keep : I → K)
    (h₁ : ∀ i k, C (.inl i) (keep k) = (1 : Matrix I I F) i k)
    (h₂ : ∀ j k, C (.inr j) (keep k) = 0) (u : I ⊕ J → F) :
    (∀ k, (∑ r, u r * C r (keep k)) = 0) ↔ ∀ k, u (.inl k) = 0 := by
  have hp (k : I) : (∑ r, u r * C r (keep k)) = u (.inl k) := by
    rw [Fintype.sum_sum_type]
    simp [h₁, h₂, Matrix.one_apply]
  simp_rw [hp]

/-- After fixing the first pivot coefficients to zero, all remaining
coordinates are evaluated using only the surviving chart rows. -/
theorem restrictedChart_surviving_rows (C : Matrix (I ⊕ J) K F) (u : I ⊕ J → F)
    (hu : ∀ i, u (.inl i) = 0) (k : K) :
    (∑ r, u r * C r k) = ∑ j, u (.inr j) * C (.inr j) k := by
  rw [Fintype.sum_sum_type]
  simp [hu]

variable [DecidableEq I] [DecidableEq J]

/-- Select retained pivot columns and arbitrary replacement columns in the
actual mother matrix `H * C`. The ordered maximal determinant is `det H`
times the corresponding minor of the chart. No invertibility is required. -/
theorem restrictedChart_replace_columns (H : Matrix (I ⊕ J) (I ⊕ J) F)
    (C : Matrix (I ⊕ J) K F) (keep : I → K) (takeCol : J → K)
    (h₁ : ∀ i k, C (.inl i) (keep k) = (1 : Matrix I I F) i k)
    (h₂ : ∀ j k, C (.inr j) (keep k) = 0) :
    ((H * C).submatrix id (Sum.elim keep takeCol)).det =
      H.det * (C.submatrix Sum.inr takeCol).det := by
  have hmul : (H * C).submatrix id (Sum.elim keep takeCol) =
      H * C.submatrix id (Sum.elim keep takeCol) := rfl
  have hblock : C.submatrix id (Sum.elim keep takeCol) =
      Matrix.fromBlocks (1 : Matrix I I F) (C.submatrix Sum.inl takeCol)
        (0 : Matrix J I F) (C.submatrix Sum.inr takeCol) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact h₁ i j
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => exact h₂ i j
      | inr j => rfl
  rw [hmul, hblock, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- In an invertible chart the smaller determinant is a ratio of two
maximal mother determinants. The replacement columns may repeat. -/
theorem restrictedChart_minor_ratio (H : Matrix (I ⊕ J) (I ⊕ J) F)
    (hH : H.det ≠ 0) (C : Matrix (I ⊕ J) K F) (keep : I → K) (takeCol : J → K)
    (h₁ : ∀ i k, C (.inl i) (keep k) = (1 : Matrix I I F) i k)
    (h₂ : ∀ j k, C (.inr j) (keep k) = 0) :
    (C.submatrix Sum.inr takeCol).det =
      ((H * C).submatrix id (Sum.elim keep takeCol)).det / H.det := by
  apply (eq_div_iff hH).2
  rw [restrictedChart_replace_columns H C keep takeCol h₁ h₂, mul_comm]

/-- The non-unit part of a minor of the canonical dual chart has the
signed determinant of the transposed primal submatrix. -/
theorem restrictedChart_dual_minor (X : Matrix K E F) (rows : I → E) (cols : I → K) :
    ((-Xᵀ).submatrix rows cols).det =
      (-1 : F) ^ Fintype.card I * (X.submatrix cols rows).det := by
  have hm : (-Xᵀ).submatrix rows cols = -(X.submatrix cols rows)ᵀ := rfl
  rw [hm, Matrix.det_neg, Matrix.det_transpose]

/-- With the selected unit columns first, a dual minor reduces to the
signed determinant of its remaining primal submatrix. -/
theorem restrictedChart_dual_with_units (X : Matrix K E F) (rows : J → E) (cols : J → K)
    (cross : Matrix I J F) :
    (Matrix.fromBlocks (1 : Matrix I I F) cross (0 : Matrix J I F)
      ((-Xᵀ).submatrix rows cols)).det =
      (-1 : F) ^ Fintype.card J * (X.submatrix cols rows).det := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, restrictedChart_dual_minor]

/-- Unequal numbers of selected positive-side rows and columns force the
paired minor to vanish. This also covers a selected unit column missing
its own row. -/
theorem restrictedChart_unbalanced_minor (A : Matrix I I F) (leftRows leftCols : Finset I)
    (hsize : leftRows.card ≠ leftCols.card)
    (hz : ∀ r c, ¬ (r ∈ leftRows ↔ c ∈ leftCols) → A r c = 0) : A.det = 0 := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have noMatch : ¬ ∀ i, σ i ∈ leftRows ↔ i ∈ leftCols := by
    intro h
    have him : leftCols.map σ.toEmbedding = leftRows := by
      ext j
      constructor
      · intro hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        exact (h i).2 hi
      · intro hj
        refine Finset.mem_map.mpr ⟨σ.symm j, (h _).1 ?_, ?_⟩
        · simpa using hj
        · exact σ.apply_symm_apply j
    apply hsize
    rw [← him, Finset.card_map]
  obtain ⟨i, hi⟩ := not_forall.mp noMatch
  rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ i) (hz _ _ hi), mul_zero]

/-- Selecting matching numbers of rows and columns from each side of a
paired block basis gives the product of the two actual minors. -/
theorem restrictedChart_paired_minor {A B C D : Type*}
    (P : Matrix A B F) (V : Matrix C D F) (rp : I → A) (cp : I → B)
    (rd : J → C) (cd : J → D) :
    ((Matrix.fromBlocks P (0 : Matrix A D F) (0 : Matrix C B F) V).submatrix
      (Sum.map rp rd) (Sum.map cp cd)).det = (P.submatrix rp cp).det * (V.submatrix rd cd).det := by
  have hm : (Matrix.fromBlocks P (0 : Matrix A D F) (0 : Matrix C B F) V).submatrix
      (Sum.map rp rd) (Sum.map cp cd) =
      Matrix.fromBlocks (P.submatrix rp cp) (0 : Matrix I J F) (0 : Matrix J I F)
        (V.submatrix rd cd) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [hm, Matrix.det_fromBlocks_zero₂₁]

end LPBounds
