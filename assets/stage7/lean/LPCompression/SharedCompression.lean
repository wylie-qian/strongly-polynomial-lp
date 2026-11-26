import Mathlib.Tactic
import LPCompression.GraphPotential

/-!
# Algebra used by a shared compression oracle

The handwritten determinant argument supplies an integer substitution matrix
whose row 1-norm is at most four. This module proves evaluation, coefficient
norm, affine nonnegativity, precision, and common-denominator consequences of
that hypothesis. It does not prove the determinant representation or implement
the LP wrapper. The final counting lemma explicitly assumes the charging bounds
for completed and failed searches.
-/

namespace LPCompression.SharedCompression

open scoped BigOperators
open LPCompression.GraphPotential (evaluate coefficientNorm)

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A derived logarithm is an integer linear combination of base logarithms. -/
def substitute (H : J → I → ℤ) (x : I → ℝ) (j : J) : ℝ :=
  evaluate (H j) x

/-- Pull a derived integer linear form back to the fixed base family. -/
def pullback (H : J → I → ℤ) (c : J → ℤ) (i : I) : ℤ :=
  ∑ j : J, c j * H j i

theorem evaluate_pullback (H : J → I → ℤ) (c : J → ℤ) (x : I → ℝ) :
    evaluate (pullback H c) x = evaluate c (substitute H x) := by
  classical
  simp only [evaluate, pullback, substitute, Int.cast_sum, Int.cast_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum, mul_assoc]

theorem coefficientNorm_pullback_le_sum (H : J → I → ℤ) (c : J → ℤ) :
    coefficientNorm (pullback H c) ≤
      ∑ j : J, |(c j : ℝ)| * coefficientNorm (H j) := by
  classical
  simp only [coefficientNorm, pullback, Int.cast_sum, Int.cast_mul]
  calc
    (∑ i : I, |∑ j : J, (c j : ℝ) * (H j i : ℝ)|) ≤
        ∑ i : I, ∑ j : J, |(c j : ℝ) * (H j i : ℝ)| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [abs_mul, Finset.mul_sum]

theorem coefficientNorm_pullback_le (H : J → I → ℤ) (c : J → ℤ)
    (L : ℝ) (hH : ∀ j : J, coefficientNorm (H j) ≤ L) :
    coefficientNorm (pullback H c) ≤ L * coefficientNorm c := by
  calc
    coefficientNorm (pullback H c) ≤
        ∑ j : J, |(c j : ℝ)| * coefficientNorm (H j) :=
      coefficientNorm_pullback_le_sum H c
    _ ≤ ∑ j : J, |(c j : ℝ)| * L :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hH j) (abs_nonneg _))
    _ = L * coefficientNorm c := by
      simp only [coefficientNorm, Finset.mul_sum, mul_comm]

def affineNorm (c₀ : ℤ) (c : I → ℤ) : ℝ :=
  |(c₀ : ℝ)| + coefficientNorm c

def affineEvaluate (c₀ : ℤ) (c : I → ℤ) (x : I → ℝ) : ℝ :=
  (c₀ : ℝ) + evaluate c x

theorem affineNorm_pullback_le_four (H : J → I → ℤ) (c₀ : ℤ) (c : J → ℤ)
    (hH : ∀ j : J, coefficientNorm (H j) ≤ 4) :
    affineNorm c₀ (pullback H c) ≤ 4 * affineNorm c₀ c := by
  have h := coefficientNorm_pullback_le H c 4 hH
  unfold affineNorm
  nlinarith [abs_nonneg (c₀ : ℝ)]

theorem affineEvaluate_pullback (H : J → I → ℤ) (c₀ : ℤ) (c : J → ℤ)
    (x : I → ℝ) :
    affineEvaluate c₀ (pullback H c) x =
      affineEvaluate c₀ c (substitute H x) := by
  simp only [affineEvaluate, evaluate_pullback]

/-- A precise bounded-affine-type statement, expressed by nonnegativity tests.
Strict tests and equality are also determined because negated forms are allowed. -/
def AffineNonnegAgreement (M : ℝ) (f g : I → ℝ) : Prop :=
  ∀ (c₀ : ℤ) (c : I → ℤ), affineNorm c₀ c ≤ M →
    (0 ≤ affineEvaluate c₀ c f ↔ 0 ≤ affineEvaluate c₀ c g)

theorem affine_nonneg_agreement_transfer (H : J → I → ℤ)
    (hH : ∀ j : J, coefficientNorm (H j) ≤ 4)
    (M : ℝ) (f g : I → ℝ) (htype : AffineNonnegAgreement (4 * M) f g) :
    AffineNonnegAgreement M (substitute H f) (substitute H g) := by
  intro c₀ c hc
  have hb : affineNorm c₀ (pullback H c) ≤ 4 * M :=
    (affineNorm_pullback_le_four H c₀ c hH).trans
      (mul_le_mul_of_nonneg_left hc (by norm_num))
  have h := htype c₀ (pullback H c) hb
  simpa only [affineEvaluate_pullback] using h

omit [Fintype J] in
theorem substitute_sub (H : J → I → ℤ) (x y : I → ℝ) (j : J) :
    substitute H x j - substitute H y j =
      ∑ i : I, (H j i : ℝ) * (x i - y i) := by
  simp only [substitute, evaluate, mul_sub, Finset.sum_sub_distrib]

omit [Fintype J] in
theorem substitute_error_le (H : J → I → ℤ) (L ε : ℝ)
    (hH : ∀ j : J, coefficientNorm (H j) ≤ L) (hε : 0 ≤ ε)
    (x y : I → ℝ) (hxy : ∀ i : I, |x i - y i| ≤ ε) :
    ∀ j : J, |substitute H x j - substitute H y j| ≤ L * ε := by
  intro j
  rw [substitute_sub]
  calc
    |∑ i : I, (H j i : ℝ) * (x i - y i)| ≤
        ∑ i : I, |(H j i : ℝ) * (x i - y i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : I, |(H j i : ℝ)| * |x i - y i| := by simp only [abs_mul]
    _ ≤ ∑ i : I, |(H j i : ℝ)| * ε :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hxy i) (abs_nonneg _))
    _ = coefficientNorm (H j) * ε := by
      simp only [coefficientNorm, Finset.sum_mul]
    _ ≤ L * ε := mul_le_mul_of_nonneg_right (hH j) hε

omit [Fintype J] in
theorem substitute_error_le_four (H : J → I → ℤ)
    (hH : ∀ j : J, coefficientNorm (H j) ≤ 4)
    (εbase εtarget : ℝ) (hε : 0 ≤ εbase) (hgrid : εbase ≤ εtarget / 4)
    (x y : I → ℝ) (hxy : ∀ i : I, |x i - y i| ≤ εbase) :
    ∀ j : J, |substitute H x j - substitute H y j| ≤ εtarget := by
  intro j
  have h := substitute_error_le H 4 εbase hH hε x y hxy j
  linarith

theorem four_mul_two_pow (K : ℕ) : (4 : ℝ) * 2 ^ K = 2 ^ (K + 2) := by
  rw [pow_add]
  norm_num
  ring

theorem precision_shift_identity (K : ℕ) :
    (4 : ℝ) * ((2 : ℝ) ^ (K + 2))⁻¹ = ((2 : ℝ) ^ K)⁻¹ := by
  rw [← four_mul_two_pow]
  simp only [mul_inv]
  ring

def derivedNumerator (H : J → I → ℤ) (z : I → ℤ) (j : J) : ℤ :=
  ∑ i : I, H j i * z i

omit [Fintype J] in
theorem substitute_common_denominator (H : J → I → ℤ) (z : I → ℤ)
    (q : ℝ) (j : J) :
    substitute H (fun i => (z i : ℝ) / q) j = (derivedNumerator H z j : ℝ) / q := by
  simp only [substitute, evaluate, derivedNumerator, Int.cast_sum, Int.cast_mul,
    mul_div_assoc, Finset.sum_div]

omit [Fintype J] in
theorem derived_numerator_bound (H : J → I → ℤ) (z : I → ℤ)
    (hH : ∀ j : J, coefficientNorm (H j) ≤ 4)
    (F : ℝ) (hF : 0 ≤ F) (hz : ∀ i : I, |(z i : ℝ)| ≤ F) :
    ∀ j : J, |(derivedNumerator H z j : ℝ)| ≤ 4 * F := by
  intro j
  have he := substitute_error_le H 4 F hH hF
    (fun i => (z i : ℝ)) (fun _ => 0) (by simpa using hz) j
  simpa only [substitute, evaluate, derivedNumerator, Int.cast_sum, Int.cast_mul,
    mul_zero, Finset.sum_const_zero, sub_zero] using he

/-- Abstract two-epoch accounting. The caller must prove that each interrupted
search is charged to a distinct compressor enlargement and that each completed
restriction trial contributes at most one successful search. -/
theorem two_epoch_tree_bound
    (firstTrees secondTrees completed failedFirst failedSecond D N : ℕ)
    (hfirst : firstTrees ≤ failedFirst + 1)
    (hsecond : secondTrees ≤ completed + failedSecond)
    (hcompleted : completed ≤ N)
    (hfailedFirst : failedFirst < D)
    (hfailedSecond : failedSecond < D) :
    firstTrees + secondTrees ≤ N + 2 * D := by
  omega

end

end LPCompression.SharedCompression
