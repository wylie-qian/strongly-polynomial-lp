import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Affine cofactor compression for an apex block

The graph recognition and the Frank--Tardos algorithm are external interfaces.
This module checks the actual determinant's linear dependence on its replaced
first row, the bounded-integer-cofactor sign transfer, and the common positive
denominator used to turn an affine surrogate into a matrix.

In an apex-forest block the paper argument supplies integer cofactors in
`{-1, 0, 1}`.  The same interface applies to a row whose complementary minors
are totally unimodular.  None of the theorems assumes that arbitrary linear
compression of several independent rows preserves determinant signs.
-/

namespace LPBounds.CycleCompression

open scoped BigOperators

noncomputable section

def SameSign (x y : ℝ) : Prop :=
  (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y)

theorem sameSign_refl (x : ℝ) : SameSign x x := by
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem sameSign_trans {x y z : ℝ} (hxy : SameSign x y) (hyz : SameSign y z) :
    SameSign x z := by
  exact ⟨hxy.1.trans hyz.1, hxy.2.1.trans hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem sameSign_symm {x y : ℝ} (h : SameSign x y) : SameSign y x := by
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem sameSign_div_positive (x d : ℝ) (hd : 0 < d) : SameSign (x / d) x := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (div_lt_iff₀ hd : x / d < 0 ↔ x < 0 * d)
  · simp [div_eq_zero_iff, ne_of_gt hd]
  · simpa using (lt_div_iff₀ hd : 0 < x / d ↔ 0 * d < x)

variable {ι : Type*} [Fintype ι]

def intDot (b : ι → ℤ) (w : ι → ℝ) : ℝ := ∑ i, (b i : ℝ) * w i

def PreservesLinearSigns (w z : ι → ℝ) (radius : ℤ) : Prop :=
  ∀ b : ι → ℤ, (∑ i, |b i|) ≤ radius → SameSign (intDot b w) (intDot b z)

/-- The norm radius required by all affine apex-minor coefficient rows. -/
theorem trit_l1_bound (b : ι → ℤ) (hb : ∀ i, |b i| ≤ 1) :
    (∑ i, |b i|) ≤ (Fintype.card ι : ℤ) := by
  calc
    (∑ i, |b i|) ≤ ∑ _i : ι, (1 : ℤ) := Finset.sum_le_sum fun i _ => hb i
    _ = (Fintype.card ι : ℤ) := by simp

theorem trit_sign_transfer (w z : ι → ℝ)
    (hpres : PreservesLinearSigns w z (Fintype.card ι))
    (b : ι → ℤ) (hb : ∀ i, |b i| ≤ 1) :
    SameSign (intDot b w) (intDot b z) := by
  exact hpres b (trit_l1_bound b hb)

/-- Coordinate tests are included, so a positive constant/chord coordinate
cannot become zero or negative after a valid linear-sign compression. -/
theorem compressed_coordinate_positive (w z : ι → ℝ)
    (hpres : PreservesLinearSigns w z (Fintype.card ι))
    (i : ι) (hi : 0 < w i) : 0 < z i := by
  classical
  let b : ι → ℤ := fun j => if j = i then 1 else 0
  have hb : ∀ j, |b j| ≤ 1 := by
    intro j
    by_cases hji : j = i <;> simp [b, hji]
  have h := trit_sign_transfer w z hpres b hb
  have hw : intDot b w = w i := by simp [intDot, b]
  have hz : intDot b z = z i := by simp [intDot, b]
  rw [hw, hz] at h
  exact h.2.2.mp hi

theorem intDot_div (b : ι → ℤ) (z : ι → ℝ) (d : ℝ) :
    intDot b (fun i => z i / d) = intDot b z / d := by
  simp only [intDot, mul_div_assoc, Finset.sum_div]

/-- Division by the compressed constant coordinate is legitimate because it is
positive; the compressed matrix's affine determinant has the original sign. -/
theorem normalized_trit_sign_transfer (w z : ι → ℝ)
    (hpres : PreservesLinearSigns w z (Fintype.card ι))
    (b : ι → ℤ) (hb : ∀ i, |b i| ≤ 1)
    (d : ℝ) (hd : 0 < d) :
    SameSign (intDot b w) (intDot b (fun i => z i / d)) := by
  rw [intDot_div]
  exact sameSign_trans (trit_sign_transfer w z hpres b hb)
    (sameSign_symm (sameSign_div_positive (intDot b z) d hd))

section ActualDeterminants

variable {n : ℕ}

def firstRowCofactor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) : ℝ :=
  (-1) ^ (j : ℕ) * (A.submatrix Fin.succ j.succAbove).det

/-- These are actual complementary submatrices. Replacing row zero cannot
change any cofactor obtained by deleting row zero. -/
theorem first_row_complement_unchanged
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ((A.updateRow 0 u).submatrix Fin.succ j.succAbove) =
      A.submatrix Fin.succ j.succAbove := by
  ext i k
  change (A.updateRow 0 u) i.succ (j.succAbove k) = A i.succ (j.succAbove k)
  rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]

/-- Laplace expansion identifies the actual determinant with an integer-linear
sign test once its complementary cofactors are certified as small integers. -/
theorem det_replace_first_row
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u : Fin (n + 1) → ℝ) :
    (A.updateRow 0 u).det = ∑ j, firstRowCofactor A j * u j := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [first_row_complement_unchanged]
  simp only [Matrix.updateRow_self, firstRowCofactor]
  ring

theorem det_replace_first_row_integer_linear
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u : Fin (n + 1) → ℝ) (c : Fin (n + 1) → ℤ)
    (hc : ∀ j, firstRowCofactor A j = (c j : ℝ)) :
    (A.updateRow 0 u).det = intDot c u := by
  rw [det_replace_first_row]
  simp only [hc, intDot]

/-- Exact determinant-sign transfer for a genuinely replaced matrix row. The
bounded cofactor hypothesis is supplied by the apex-forest/TU argument. -/
theorem det_sign_transfer_of_bounded_cofactors
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u v : Fin (n + 1) → ℝ) (c : Fin (n + 1) → ℤ)
    (hc : ∀ j, firstRowCofactor A j = (c j : ℝ))
    (hbound : ∀ j, |c j| ≤ 1)
    (hpres : PreservesLinearSigns u v (n + 1)) :
    SameSign (A.updateRow 0 u).det (A.updateRow 0 v).det := by
  rw [det_replace_first_row_integer_linear A u c hc,
      det_replace_first_row_integer_linear A v c hc]
  apply hpres c
  simpa using trit_l1_bound c hbound

/-- A 3×3 theta block really has the three-term determinant used by the finite
catalogue. Its rank need not be at most two. -/
theorem theta_three_term_det (x y : ℝ) :
    Matrix.det !![1, x, y; 1, 1, 0; 1, 0, 1] = 1 - x - y := by
  rw [Matrix.det_fin_three]
  norm_num

end ActualDeterminants

section MatrixFamily

variable {R C κ : Type*} [Fintype κ]

/-- Exact downstream interface for an affine minor formula. The constant
coordinate is one in both the input and the normalized compressed vector. -/
theorem actual_minor_normalized_sign_transfer
    (family : (κ → ℝ) → Matrix R C ℝ)
    (w z : κ → ℝ) (anchor : κ)
    (hw : w anchor = 1) (hz : 0 < z anchor)
    (hpres : PreservesLinearSigns w z (Fintype.card κ))
    (k : ℕ) (rows : Fin k → R) (cols : Fin k → C)
    (b : κ → ℤ) (hb : ∀ i, |b i| ≤ 1)
    (hformula : ∀ t : κ → ℝ, t anchor = 1 →
      ((family t).submatrix rows cols).det = intDot b t) :
    SameSign ((family w).submatrix rows cols).det
      ((family (fun i => z i / z anchor)).submatrix rows cols).det := by
  have hnormalized : z anchor / z anchor = 1 := div_self (ne_of_gt hz)
  rw [hformula w hw, hformula (fun i => z i / z anchor) hnormalized]
  exact normalized_trit_sign_transfer w z hpres b hb (z anchor) hz

end MatrixFamily

end

end LPBounds.CycleCompression
