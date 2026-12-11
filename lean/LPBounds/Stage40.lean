import Mathlib.Tactic

/-! Stage 40. Local lemmas for lazy sign cuts and support transfer.
The finite-dimensional arrangement and complexity arguments are in the paper. -/
namespace LPBounds

theorem pencil40_positive_ratio (p q p' q' : ℝ)
    (hp : (0 < p ↔ 0 < p') ∧ (p < 0 ↔ p' < 0))
    (hq : (0 < q ↔ 0 < q') ∧ (q < 0 ↔ q' < 0))
    (h : 0 < p/q) : 0 < p'/q' := by
  rcases (div_pos_iff.mp h) with ⟨a,b⟩ | ⟨a,b⟩
  · exact div_pos (hp.1.mp a) (hq.1.mp b)
  · exact div_pos_of_neg_of_neg (hp.2.mp a) (hq.2.mp b)

/-- If a proxy fails a true equality, the new row cannot be generated
by any linear combination of equations already imposed. -/
theorem pencil40_new_row {ι V : Type} [Fintype ι] [AddCommMonoid V] [Module ℝ V]
    (x : V) (a : V →ₗ[ℝ] ℝ) (rows : ι → V →ₗ[ℝ] ℝ)
    (h : ∀ i, rows i x = 0) (ha : a x ≠ 0) (c : ι → ℝ) :
    a ≠ ∑ i, c i • rows i := by
  intro e
  apply ha
  rw [e, LinearMap.sum_apply]
  simp [h]

/-- The retained interior still lies on the correct side of the stored
central cut after rounding the test point and the normal. -/
theorem pencil40_cut (atTest atCenter atTarget roundedGap eps : ℝ)
    (he : 0 < eps) (bad : atTest ≤ 0) (err : atCenter - atTest ≤ eps)
    (margin : 3*eps ≤ atTarget)
    (err' : atTarget - atCenter - roundedGap ≤ eps) : 0 < roundedGap := by
  linarith

/-- Exact central cut in coordinates where the old ellipsoid is the unit
ball, u lies along the retaining normal and v is squared transverse norm. -/
theorem pencil40_ellipsoid (n u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hn : 2 ≤ n) (ball : u^2 + v ≤ 1) :
    ((n+1)*u-1)^2 + (n^2-1)*v ≤ n^2 := by
  have w : 0 ≤ n^2-1 := by nlinarith
  nlinarith [mul_nonneg w (show 0 ≤ 1-u^2-v by linarith),
    mul_nonneg (show 0 ≤ n+1 by linarith) (mul_nonneg hu (sub_nonneg.mpr hu'))]

/-- Separate homogeneous pieces preserve a strict support under addition. -/
theorem pencil40_support {ι : Type} [Fintype ι] (x : ι → ℝ) (θ : ℝ)
    (hx : ∀ i, 0 ≤ x i) (ht : 0 < θ) :
    (0 < (∑ i, x i) / θ ↔ ∃ i, 0 < x i) := by
  rw [div_pos_iff_of_pos_right ht]
  constructor
  · intro h
    by_contra! hn
    exact (not_le.mpr h) (Finset.sum_nonpos (fun i _ => hn i))
  · rintro ⟨i,hi⟩
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i))

theorem pencil40_disjoint (x s u v : ℝ)
    (hx : 0 ≤ x) (hs : 0 ≤ s)
    (h1 : 0 < x ↔ 0 < u) (h2 : 0 < s ↔ 0 < v)
    (disj : u*v = 0) (cover : 0 < u+v) : x*s = 0 ∧ 0 < x+s := by
  rcases mul_eq_zero.mp disj with hu | hv
  · have a := h2.mpr (by linarith)
    have b : x = 0 := le_antisymm (le_of_not_gt (fun h => by linarith [h1.mp h])) hx
    exact ⟨by rw [b,zero_mul],by linarith⟩
  · have a := h1.mpr (by linarith)
    have b : s = 0 := le_antisymm (le_of_not_gt (fun h => by linarith [h2.mp h])) hs
    exact ⟨by rw [b,mul_zero],by linarith⟩

end LPBounds
