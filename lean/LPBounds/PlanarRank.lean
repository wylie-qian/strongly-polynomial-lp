import LPBounds.TwoRowRatios
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A rank-two factorization can be written as cross determinants of one
finite family of planar vectors. A common shear deals with vertical vectors;
the ranks of the resulting slopes give an integer realization. -/

namespace LPBounds

open Finset SignType

/-- The determinant of two planar vectors, in the given order. -/
def planarBracket {K : Type*} [Ring K] (u v : K × K) : K :=
  u.1 * v.2 - u.2 * v.1

theorem planarBracket_cross_minor {K : Type*} [CommRing K] (a b c d : K × K) :
    planarBracket a c * planarBracket b d - planarBracket a d * planarBracket b c =
    planarBracket a b * planarBracket c d := by
  unfold planarBracket
  ring

def planarCrossMatrix {K ι κ : Type*} [Ring K] (u : ι → K × K) (v : κ → K × K) :
    Matrix ι κ K := Matrix.of fun i j => planarBracket (u i) (v j)

theorem planarCrossMatrix_rank_le_two {K ι κ : Type*} [CommRing K] [IsDomain K] [Fintype κ]
    (u : ι → K × K) (v : κ → K × K) : (planarCrossMatrix u v).rank ≤ 2 := by
  let A : Matrix ι (Fin 2) K := Matrix.of fun i k => if k = 0 then (u i).1 else (u i).2
  let B : Matrix (Fin 2) κ K := Matrix.of fun k j => if k = 0 then (v j).2 else -(v j).1
  have h : planarCrossMatrix u v = A * B := by
    ext i j
    simp [A, B, planarCrossMatrix, planarBracket, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)

theorem planarCrossMatrix_large_minor_zero {K ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι]
    (u v : ι → K × K) (hn : 2 < Fintype.card ι) : (planarCrossMatrix u v).det = 0 := by
  by_contra h
  exact (not_lt_of_ge (planarCrossMatrix_rank_le_two u v))
    ((Matrix.rank_of_det_ne_zero h).symm ▸ hn)

/-- Any nonzero vector has nonzero first component after this determinant-one shear. -/
noncomputable def planarShear {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) : ℝ :=
  1 + ∑ i, |(v i).1 / (v i).2|

noncomputable def planarFirst {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) (i : ι) : ℝ :=
  (v i).1 + planarShear v * (v i).2

theorem planarFirst_zero_implies_zero {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) (i : ι)
    (h : planarFirst v i = 0) : (v i).1 = 0 ∧ (v i).2 = 0 := by
  have hv : |(v i).1 / (v i).2| < planarShear v := by
    have hh := Finset.single_le_sum (f := fun j => |(v j).1 / (v j).2|)
      (fun j _ => abs_nonneg _) (mem_univ i)
    unfold planarShear
    linarith
  have hpos : 0 < planarShear v := (abs_nonneg _).trans_lt hv
  by_cases hz : (v i).2 = 0
  · exact ⟨by simpa [planarFirst, hz] using h, hz⟩
  · have hq : (v i).1 / (v i).2 = -(planarShear v) := by
      apply (div_eq_iff hz).2
      unfold planarFirst at h
      linarith
    rw [hq, abs_neg, abs_of_pos hpos] at hv
    exact (lt_irrefl _ hv).elim

noncomputable def planarSlope {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) (i : ι) : ℝ :=
  (v i).2 / planarFirst v i

theorem planarBracket_slope_factor {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) (i j : ι) :
    planarBracket (v i) (v j) =
    (planarFirst v i * planarFirst v j) * (planarSlope v j - planarSlope v i) := by
  have hprod (k : ι) : planarFirst v k * planarSlope v k = (v k).2 := by
    by_cases h : planarFirst v k = 0
    · simp [h, (planarFirst_zero_implies_zero v k h).2]
    · unfold planarSlope
      field_simp
  calc
    planarBracket (v i) (v j) = planarFirst v i * (v j).2 - planarFirst v j * (v i).2 := by
      unfold planarFirst planarBracket
      ring
    _ = _ := by rw [← hprod j, ← hprod i]; ring

/-- The first coordinate carries orientation; its value is -1, 0 or 1. -/
noncomputable def planarIntegerVector {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ)
    (i : ι) : ℤ × ℤ :=
  let s : ℤ := sign (planarFirst v i)
  (s, s * (columnRatioRank (planarSlope v) i : ℤ))

private theorem short_bracket {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) (i j : ι) :
    planarBracket (planarIntegerVector v i) (planarIntegerVector v j) =
      ((sign (planarFirst v i) : ℤ) * (sign (planarFirst v j) : ℤ)) *
      ((columnRatioRank (planarSlope v) j : ℤ) - (columnRatioRank (planarSlope v) i : ℤ)) := by
  unfold planarBracket planarIntegerVector
  ring

private theorem sign_integer_orientation (s : SignType) : sign (s : ℤ) = s := by
  cases s <;> decide

private theorem sign_slope_difference {ι : Type*} [Fintype ι] (a : ι → ℝ) (i j : ι) :
    sign (a j - a i) = sign ((columnRatioRank a j : ℤ) - (columnRatioRank a i : ℤ)) := by
  have hij : (columnRatioRank a i : ℤ) < columnRatioRank a j ↔ a i < a j := by
    exact_mod_cast columnRatioRank_lt_iff a i j
  have hji : (columnRatioRank a j : ℤ) < columnRatioRank a i ↔ a j < a i := by
    exact_mod_cast columnRatioRank_lt_iff a j i
  simp only [sign_apply, sub_pos, sub_neg, hij, hji]

/-- All pairwise determinant signs are preserved, including zero and antipodal pairs. -/
theorem planarIntegerVector_bracket_sign {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) (i j : ι) :
    sign (planarBracket (v i) (v j)) =
    sign (planarBracket (planarIntegerVector v i) (planarIntegerVector v j)) := by
  rw [planarBracket_slope_factor, short_bracket]
  simp only [sign_mul, sign_integer_orientation, sign_slope_difference]

theorem planarIntegerVector_bracket_bounds {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ) (i j : ι) :
    let d := planarBracket (planarIntegerVector v i) (planarIntegerVector v j)
    (-(Fintype.card ι : ℤ) ≤ d ∧ d ≤ Fintype.card ι) := by
  dsimp only
  rw [short_bracket]
  have hi := (columnRatioRank_bounds (planarSlope v) i).2
  have hj := (columnRatioRank_bounds (planarSlope v) j).2
  cases sign (planarFirst v i) <;> cases sign (planarFirst v j) <;>
    simp [SignType.zero_eq_zero, SignType.neg_eq_neg_one, SignType.pos_eq_one] <;> omega

/-- Form each matrix entry by pairing a row vector with a column vector in the
same ranked family. All second-order minors have the same three-valued sign. -/
theorem planarIntegerVector_second_minor_sign {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ)
    (i k j l : ι) :
    let m := planarCrossMatrix v v
    let q := planarIntegerVector v
    let n := planarCrossMatrix q q
    sign (m i j * m k l - m i l * m k j) = sign (n i j * n k l - n i l * n k j) := by
  dsimp [planarCrossMatrix]
  rw [planarBracket_cross_minor, planarBracket_cross_minor, sign_mul, sign_mul,
    planarIntegerVector_bracket_sign v i k, planarIntegerVector_bracket_sign v j l]

/-- This also permits repeated row or column indices. -/
theorem planarIntegerVector_all_minors {ι : Type*} [Fintype ι] (v : ι → ℝ × ℝ)
    (k : ℕ) (a b : Fin k → ι) :
    sign (planarCrossMatrix (v ∘ a) (v ∘ b)).det = sign (planarCrossMatrix
      (planarIntegerVector v ∘ a) (planarIntegerVector v ∘ b)).det := by
  match k with
  | 0 => simp
  | 1 => simpa [Matrix.det_fin_one, planarCrossMatrix] using planarIntegerVector_bracket_sign v (a 0) (b 0)
  | 2 => simpa [Matrix.det_fin_two, planarCrossMatrix] using
      planarIntegerVector_second_minor_sign v (a 0) (a 1) (b 0) (b 1)
  | t + 3 =>
      have h : 2 < Fintype.card (Fin (t + 3)) := by simp
      simp [planarCrossMatrix_large_minor_zero _ _ h]

theorem rankTwo_planarFactorization {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (hM : M.rank ≤ 2) :
    ∃ (u : ι → ℝ × ℝ) (v : κ → ℝ × ℝ), M = planarCrossMatrix u v := by
  classical
  let T := M.mulVecLin
  let S := LinearMap.range T
  have hdim : Module.finrank ℝ S ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
    simpa [S, T, Matrix.rank, Module.finrank_pi] using hM
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let U := LinearMap.toMatrix' (S.subtype.comp g)
  let V := LinearMap.toMatrix' (f.comp T.rangeRestrict)
  have hT : T = (S.subtype.comp g).comp (f.comp T.rangeRestrict) := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun z : S => (z : ι → ℝ))
      (LinearMap.congr_fun hg (T.rangeRestrict x)).symm
  have hUV : M = U * V := calc
    M = LinearMap.toMatrix' T := (LinearMap.toMatrix'_toLin' M).symm
    _ = U * V := by rw [hT, LinearMap.toMatrix'_comp]
  refine ⟨fun i => (U i 0, U i 1), fun j => (-(V 1 j), V 0 j), ?_⟩
  rw [hUV]
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, planarCrossMatrix, planarBracket]

/-- A short integer representative of every real matrix of rank at most two,
preserving the signs of every square subdeterminant. -/
theorem rankTwo_short_all_minors {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (hM : M.rank ≤ 2) :
    ∃ C : Matrix ι κ ℤ,
      (∀ i j, -((Fintype.card ι + Fintype.card κ : ℕ) : ℤ) ≤ C i j ∧
        C i j ≤ (Fintype.card ι + Fintype.card κ : ℕ)) ∧
      ∀ (k : ℕ) (a : Fin k → ι) (b : Fin k → κ),
        sign (M.submatrix a b).det = sign (C.submatrix a b).det := by
  obtain ⟨u, w, h⟩ := rankTwo_planarFactorization M hM
  let v : ι ⊕ κ → ℝ × ℝ := Sum.elim u w
  let q := planarIntegerVector v
  refine ⟨planarCrossMatrix (q ∘ Sum.inl) (q ∘ Sum.inr), ?_, ?_⟩
  · intro i j
    simpa [planarCrossMatrix, q] using planarIntegerVector_bracket_bounds v (Sum.inl i) (Sum.inr j)
  · intro k a b
    rw [h]
    exact planarIntegerVector_all_minors v k (Sum.inl ∘ a) (Sum.inr ∘ b)

end LPBounds
