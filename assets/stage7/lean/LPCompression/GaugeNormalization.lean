import Mathlib.Tactic

/-!
# Local algebra for positive diagonal gauge normalization

This file verifies support/positivity preservation, reciprocal orthogonality,
the local normalization step on a forest edge, and invariance of a four-cycle
ratio. It also verifies elementary strict-inequality obstructions used in the
Stage 6 note. It does NOT prove the spanning-forest construction, the matching
expansion of determinants, total unimodularity, a complete LP implementation,
or a running-time bound.
-/

namespace LPCompression.GaugeNormalization

open scoped BigOperators

noncomputable section

variable {I : Type*}

/-- Multiply each coordinate by its corresponding positive scale. -/
def scale (d x : I → ℝ) : I → ℝ := fun i => x i * d i

def reciprocal (d : I → ℝ) : I → ℝ := fun i => (d i)⁻¹

def support (x : I → ℝ) : Set I := {i | x i ≠ 0}

def scaledSet (d : I → ℝ) (C : Set (I → ℝ)) : Set (I → ℝ) :=
  scale d '' C

def positiveSide (C : Set (I → ℝ)) (i : I) : Prop :=
  ∃ x ∈ C, (∀ j, 0 ≤ x j) ∧ 0 < x i

theorem scale_zero_iff (d x : I → ℝ) (hd : ∀ i, 0 < d i) (i : I) :
    scale d x i = 0 ↔ x i = 0 := by
  simp [scale, ne_of_gt (hd i)]

theorem scale_support (d x : I → ℝ) (hd : ∀ i, 0 < d i) :
    support (scale d x) = support x := by
  ext i
  change scale d x i ≠ 0 ↔ x i ≠ 0
  exact not_congr (scale_zero_iff d x hd i)

theorem scale_nonneg_iff (d x : I → ℝ) (hd : ∀ i, 0 < d i) (i : I) :
    0 ≤ scale d x i ↔ 0 ≤ x i := by
  exact mul_nonneg_iff_of_pos_right (hd i)

theorem scale_pos_iff (d x : I → ℝ) (hd : ∀ i, 0 < d i) (i : I) :
    0 < scale d x i ↔ 0 < x i := by
  exact mul_pos_iff_of_pos_right (hd i)

theorem reciprocal_pos (d : I → ℝ) (hd : ∀ i, 0 < d i) :
    ∀ i, 0 < reciprocal d i := by
  intro i
  exact inv_pos.mpr (hd i)

theorem scale_reciprocal_cancel (d x : I → ℝ) (hd : ∀ i, 0 < d i) :
    scale (reciprocal d) (scale d x) = x := by
  funext i
  simp [scale, reciprocal, ne_of_gt (hd i)]

theorem scale_reciprocal_cancel_reverse (d x : I → ℝ) (hd : ∀ i, 0 < d i) :
    scale d (scale (reciprocal d) x) = x := by
  funext i
  simp [scale, reciprocal, ne_of_gt (hd i)]

theorem positiveSide_scaled_iff (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (C : Set (I → ℝ)) (i : I) :
    positiveSide (scaledSet d C) i ↔ positiveSide C i := by
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, hy, hpos⟩
    exact ⟨x, hx, fun j => (scale_nonneg_iff d x hd j).mp (hy j),
      (scale_pos_iff d x hd i).mp hpos⟩
  · rintro ⟨x, hx, hn, hp⟩
    exact ⟨scale d x, ⟨x, hx, rfl⟩,
      fun j => (scale_nonneg_iff d x hd j).mpr (hn j),
      (scale_pos_iff d x hd i).mpr hp⟩

variable [Fintype I]

def pairing (x y : I → ℝ) : ℝ := ∑ i : I, x i * y i

def orthogonalTo (C : Set (I → ℝ)) (y : I → ℝ) : Prop :=
  ∀ x ∈ C, pairing x y = 0

theorem reciprocal_pairing (d x y : I → ℝ) (hd : ∀ i, 0 < d i) :
    pairing (scale d x) (scale (reciprocal d) y) = pairing x y := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  dsimp [scale, reciprocal]
  field_simp [ne_of_gt (hd i)]

theorem reciprocal_orthogonal_iff (d : I → ℝ) (hd : ∀ i, 0 < d i)
    (C : Set (I → ℝ)) (y : I → ℝ) :
    orthogonalTo (scaledSet d C) (scale (reciprocal d) y) ↔
      orthogonalTo C y := by
  constructor
  · intro h x hx
    have hp := h (scale d x) ⟨x, hx, rfl⟩
    simpa only [reciprocal_pairing d x y hd] using hp
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := hz
    simpa only [reciprocal_pairing d x y hd] using h x hx

theorem tree_edge_factor_pos (a x : ℝ) (ha : 0 < a) (hx : x ≠ 0) :
    0 < (a * |x|)⁻¹ := by
  exact inv_pos.mpr (mul_pos ha (abs_pos.mpr hx))

theorem tree_edge_normalized (a x : ℝ) (ha : 0 < a) (hx : x ≠ 0) :
    a * x * (a * |x|)⁻¹ = x / |x| := by
  field_simp [ne_of_gt ha, abs_ne_zero.mpr hx]

theorem tree_edge_abs_one (a x : ℝ) (ha : 0 < a) (hx : x ≠ 0) :
    |a * x * (a * |x|)⁻¹| = 1 := by
  rw [tree_edge_normalized a x ha hx, abs_div, abs_abs,
    div_self (abs_ne_zero.mpr hx)]

theorem pivot_column_preserved (a : ℝ) (ha : 0 < a) :
    a * (1 * a⁻¹) = 1 := by
  simp [ne_of_gt ha]

/-- A four-cycle ratio is unchanged by any positive row and column scaling. -/
theorem four_cycle_ratio_invariant (a b c d r₁ r₂ s₁ s₂ : ℝ)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    ((r₁ * a * s₁) * (r₂ * d * s₂)) /
      ((r₁ * b * s₂) * (r₂ * c * s₁)) = (a * d) / (b * c) := by
  field_simp [hb, hc, ne_of_gt hr₁, ne_of_gt hr₂, ne_of_gt hs₁, ne_of_gt hs₂]

/-- The three small affine inequalities cannot extend the frozen first answer. -/
theorem small_affine_extension_obstruction (x z : ℝ) :
    ¬ (0 < x - 3 * (1 / 4 : ℝ) ∧ 0 < z - 3 * x ∧ 0 < 1 - z) := by
  rintro ⟨hx, hz, htop⟩
  linarith

/-- All one-variable integer affine nonnegativity tests of norm at most four
agree throughout the chamber `(0, 1/3)`. Negating the coefficients also gives
agreement of strict signs and zeros. -/
theorem small_affine_local_agreement (y : ℝ) (hy₀ : 0 < y) (hy₁ : y < 1 / 3)
    (a b : ℤ) (hab : |a| + |b| ≤ 4) :
    (0 ≤ (a : ℝ) + (b : ℝ) * y ↔
      0 ≤ (a : ℝ) + (b : ℝ) * (1 / 4 : ℝ)) := by
  have haabs : |a| ≤ 4 :=
    (le_add_of_nonneg_right (abs_nonneg b)).trans hab
  have hbabs : |b| ≤ 4 := by
    have h := abs_nonneg a
    omega
  obtain ⟨ha₀, ha₁⟩ := abs_le.mp haabs
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hbabs
  interval_cases a <;> interval_cases b <;> norm_num at hab <;> norm_num <;> linarith

/-- Exact rational evidence for the corresponding true-minor-log inequalities.
Taking increasing logarithms supplies the handwritten bridge in the note. -/
theorem rational_minor_product_chain :
    (33 / 32 : ℚ) ^ 3 < 9 / 8 ∧ (9 / 8 : ℚ) ^ 3 < 3 / 2 ∧
      (3 / 2 : ℚ) < 2 := by
  norm_num

theorem negative_cycle_obstruction (q₁ q₂ q₃ : ℝ) :
    ¬ (q₂ - q₁ ≤ 1 ∧ q₃ - q₂ ≤ 1 ∧ q₁ - q₃ ≤ -3) := by
  rintro ⟨h₁, h₂, h₃⟩
  linarith

end

end LPCompression.GaugeNormalization
