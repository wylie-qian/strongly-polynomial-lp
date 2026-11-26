import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact supporting inequalities of linear images of boxes with finite lower
bounds and optional upper bounds. Normals in the same sign chamber attain
their support at a common corner, so positive generators suffice there. -/

namespace LPBounds

open Finset

def inProjectionBox {ι : Type*} (lo : ι → ℝ) (hi : ι → Option ℝ) (x : ι → ℝ) : Prop :=
  ∀ j, lo j ≤ x j ∧ ∀ u, hi j = some u → x j ≤ u

noncomputable def projectionDot {ι : Type*} [Fintype ι] (a x : ι → ℝ) : ℝ :=
  ∑ j, a j * x j

noncomputable def projectBoxPoint {ι κ : Type*} [Fintype ι]
    (V : ι → κ → ℝ) (x : ι → ℝ) (i : κ) : ℝ := ∑ j, V j i * x j

theorem projectionDot_image {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ℝ) (V : ι → κ → ℝ) (x : ι → ℝ) :
    projectionDot p (projectBoxPoint V x) = projectionDot (fun j => projectionDot p (V j)) x := by
  unfold projectionDot projectBoxPoint
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- `top j` selects the finite upper endpoint. The complementary coordinates
include every unbounded interval and select their lower endpoints. -/
noncomputable def projectionCorner {ι : Type*} (lo : ι → ℝ) (hi : ι → Option ℝ)
    (top : ι → Bool) (j : ι) : ℝ :=
  if top j then (hi j).getD (lo j) else lo j

def inBoxSignChamber {ι : Type*} (hi : ι → Option ℝ) (top : ι → Bool) (a : ι → ℝ) : Prop :=
  ∀ j, (top j = true → 0 ≤ a j ∧ ∃ u, hi j = some u) ∧ (top j = false → a j ≤ 0)

theorem projectionCorner_mem {ι : Type*} (lo : ι → ℝ) (hi : ι → Option ℝ)
    (hlo : inProjectionBox lo hi lo) (top : ι → Bool) :
    inProjectionBox lo hi (projectionCorner lo hi top) := by
  intro j
  cases ht : top j <;> cases hh : hi j with
  | none => simp_all [projectionCorner]
  | some u => simpa [projectionCorner, ht, hh] using (hlo j).2 u hh

theorem projectionCorner_max {ι : Type*} [Fintype ι] (lo : ι → ℝ) (hi : ι → Option ℝ)
    (top : ι → Bool) (a x : ι → ℝ) (hc : inBoxSignChamber hi top a)
    (hx : inProjectionBox lo hi x) :
    projectionDot a x ≤ projectionDot a (projectionCorner lo hi top) := by
  apply Finset.sum_le_sum
  intro j _
  cases ht : top j with
  | false => simpa [projectionCorner, ht] using mul_le_mul_of_nonpos_left (hx j).1 ((hc j).2 ht)
  | true =>
    obtain ⟨ha, u, hu⟩ := (hc j).1 ht
    simpa [projectionCorner, ht, hu] using mul_le_mul_of_nonneg_left ((hx j).2 u hu) ha

/-- An admissible box normal has nonpositive coefficients in every direction
whose upper endpoint is infinite. -/
def boxFiniteDirection {ι : Type*} (hi : ι → Option ℝ) (a : ι → ℝ) : Prop :=
  ∀ j, hi j = none → a j ≤ 0

private theorem positive_chamber {ι : Type*} (hi : ι → Option ℝ) (a : ι → ℝ)
    (hf : boxFiniteDirection hi a) : inBoxSignChamber hi (fun j => decide (0 < a j)) a := by
  intro j
  constructor
  · intro h
    have hp : 0 < a j := of_decide_eq_true h
    refine ⟨hp.le, ?_⟩
    cases hj : hi j with
    | none => exact (not_lt_of_ge (hf j hj) hp).elim
    | some b => exact ⟨b, rfl⟩
  · simp

private theorem dot_bump {ι : Type*} [Fintype ι] [DecidableEq ι] (a lo : ι → ℝ)
    (j : ι) (t : ℝ) :
    projectionDot a (fun k => lo k + if k = j then t else 0) = projectionDot a lo + a j * t := by
  unfold projectionDot
  simp [mul_add, Finset.sum_add_distrib, mul_ite]

/-- This characterizes a finite supporting inequality, including when an
uncapped coordinate makes the objective unbounded. -/
theorem projectionBox_support_iff {ι : Type*} [Fintype ι] (lo : ι → ℝ) (hi : ι → Option ℝ)
    (hlo : inProjectionBox lo hi lo) (a : ι → ℝ) (b : ℝ) :
    (∀ x, inProjectionBox lo hi x → projectionDot a x ≤ b) ↔
    boxFiniteDirection hi a ∧ projectionDot a
      (projectionCorner lo hi (fun j => decide (0 < a j))) ≤ b := by
  classical
  constructor
  · intro h
    refine ⟨?_, h _ (projectionCorner_mem lo hi hlo _)⟩
    intro j hj
    by_contra! ha
    let w := max 0 (b - projectionDot a lo) + 1
    have hw : 0 < w := by dsimp [w]; linarith [le_max_left 0 (b - projectionDot a lo)]
    have ht : 0 ≤ w / a j := (div_pos hw ha).le
    let x := fun k => lo k + if k = j then w / a j else 0
    have hx : inProjectionBox lo hi x := by
      intro k
      by_cases hk : k = j
      · subst k; simp [x, hj, ht]
      · simpa [x, hk] using hlo k
    have hb := h x hx
    rw [show projectionDot a x = projectionDot a lo + a j * (w / a j) from dot_bump a lo j _] at hb
    have hcancel : a j * (w / a j) = w := by field_simp
    rw [hcancel] at hb
    dsimp [w] at hb
    linarith [le_max_right 0 (b - projectionDot a lo)]
  · rintro ⟨hf, hcorner⟩ x hx
    exact (projectionCorner_max lo hi _ a x (positive_chamber hi a hf) hx).trans hcorner

theorem projectedBox_support_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lo : ι → ℝ) (hi : ι → Option ℝ) (hlo : inProjectionBox lo hi lo)
    (V : ι → κ → ℝ) (p : κ → ℝ) (b : ℝ) :
    let a := fun j => projectionDot p (V j)
    (∀ x, inProjectionBox lo hi x → projectionDot p (projectBoxPoint V x) ≤ b) ↔
    boxFiniteDirection hi a ∧ projectionDot a (projectionCorner lo hi (fun j => decide (0 < a j))) ≤ b := by
  simp only [projectionDot_image]
  exact projectionBox_support_iff lo hi hlo _ _

private theorem reaches_higher {ι : Type*} [Fintype ι] (lo : ι → ℝ) (hi : ι → Option ℝ)
    (hlo : inProjectionBox lo hi lo) (a : ι → ℝ) (t : ℝ)
    (h : boxFiniteDirection hi a → t ≤ projectionDot a
      (projectionCorner lo hi (fun j => decide (0 < a j)))) :
    ∃ x, inProjectionBox lo hi x ∧ t ≤ projectionDot a x := by
  by_cases hf : boxFiniteDirection hi a
  · exact ⟨_, projectionCorner_mem lo hi hlo _, h hf⟩
  · by_contra! hc
    have hall : ∀ x, inProjectionBox lo hi x → projectionDot a x ≤ t := fun x hx => (hc x hx).le
    exact hf ((projectionBox_support_iff lo hi hlo a t).mp hall).1

private theorem dot_neg_normal {ι : Type*} [Fintype ι] (a x : ι → ℝ) :
    projectionDot (fun j => -a j) x = -projectionDot a x := by
  simp [projectionDot, Finset.sum_neg_distrib]

private theorem box_interpolate {ι : Type*} [Fintype ι] (lo : ι → ℝ) (hi : ι → Option ℝ)
    (a x y : ι → ℝ) (hx : inProjectionBox lo hi x) (hy : inProjectionBox lo hi y)
    (t : ℝ) (hxt : projectionDot a x ≤ t) (hty : t ≤ projectionDot a y) :
    ∃ z, inProjectionBox lo hi z ∧ projectionDot a z = t := by
  by_cases he : projectionDot a x = projectionDot a y
  · exact ⟨x, hx, le_antisymm hxt (he ▸ hty)⟩
  have d : 0 < projectionDot a y - projectionDot a x := sub_pos.mpr (lt_of_le_of_ne (hxt.trans hty) he)
  let w := (t - projectionDot a x) / (projectionDot a y - projectionDot a x)
  have h₁ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hxt) d.le
  have h₂ : w ≤ 1 := (div_le_one d).mpr (by linarith)
  refine ⟨fun j => (1-w)*x j + w*y j, ?_, ?_⟩
  · intro j
    constructor
    · calc
        lo j = (1-w)*lo j + w*lo j := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx j).1 (sub_nonneg.mpr h₂))
          (mul_le_mul_of_nonneg_left (hy j).1 h₁)
    · intro u hu
      calc
        _ ≤ (1-w)*u + w*u := add_le_add
          (mul_le_mul_of_nonneg_left ((hx j).2 u hu) (sub_nonneg.mpr h₂))
          (mul_le_mul_of_nonneg_left ((hy j).2 u hu) h₁)
        _ = u := by ring
  · have hdot : projectionDot a (fun j => (1-w)*x j + w*y j) =
        (1-w)*projectionDot a x + w*projectionDot a y := by
      unfold projectionDot
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros; ring
    rw [hdot]
    have hw : w * (projectionDot a y - projectionDot a x) = t - projectionDot a x :=
      div_mul_cancel₀ _ d.ne'
    linarith only [hw]

/-- Exact one-dimensional image, with no constraint for an infinite endpoint
and with each finite endpoint included. -/
theorem projectionBox_attained_iff {ι : Type*} [Fintype ι] (lo : ι → ℝ) (hi : ι → Option ℝ)
    (hlo : inProjectionBox lo hi lo) (a : ι → ℝ) (t : ℝ) :
    (∃ x, inProjectionBox lo hi x ∧ projectionDot a x = t) ↔
    (boxFiniteDirection hi a → t ≤ projectionDot a
      (projectionCorner lo hi (fun j => decide (0 < a j)))) ∧
    (boxFiniteDirection hi (fun j => -a j) → -t ≤ projectionDot (fun j => -a j)
      (projectionCorner lo hi (fun j => decide (0 < -a j)))) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor
    · intro hf
      exact projectionCorner_max lo hi _ _ x (positive_chamber hi a hf) hx
    · intro hf
      rw [← dot_neg_normal]
      exact projectionCorner_max lo hi _ _ x (positive_chamber hi _ hf) hx
  · rintro ⟨h₁, h₂⟩
    obtain ⟨y, hy, hty⟩ := reaches_higher lo hi hlo a t h₁
    obtain ⟨x, hx, hxt⟩ := reaches_higher lo hi hlo (fun j => -a j) (-t) h₂
    rw [dot_neg_normal] at hxt
    exact box_interpolate lo hi a x y hx hy t (neg_le_neg_iff.mp hxt) hty

private theorem dot_combination {κ σ : Type*} [Fintype κ] [Fintype σ] (g : σ → κ → ℝ)
    (w : σ → ℝ) (z : κ → ℝ) :
    projectionDot (fun i => ∑ r, w r * g r i) z = ∑ r, w r * projectionDot (g r) z := by
  unfold projectionDot
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- If a normal is positively generated by tested normals from one sign chamber,
every upper cut of the true image in that normal holds for the candidate point.
The geometric construction of a generating set is a separate input. -/
theorem projectedBox_generated_cut {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (lo : ι → ℝ) (hi : ι → Option ℝ) (hlo : inProjectionBox lo hi lo)
    (V : ι → κ → ℝ) (top : ι → Bool) (g : σ → κ → ℝ) (w : σ → ℝ) (z p : κ → ℝ)
    (hc : ∀ r, inBoxSignChamber hi top (fun j => projectionDot (g r) (V j)))
    (hw : ∀ r, 0 ≤ w r) (hp : ∀ i, p i = ∑ r, w r * g r i)
    (hz : ∀ r b, (∀ x, inProjectionBox lo hi x → projectionDot (g r) (projectBoxPoint V x) ≤ b) →
      projectionDot (g r) z ≤ b) (b : ℝ)
    (hb : ∀ x, inProjectionBox lo hi x → projectionDot p (projectBoxPoint V x) ≤ b) :
    projectionDot p z ≤ b := by
  let corner := projectionCorner lo hi top
  have hr (r : σ) : projectionDot (g r) z ≤ projectionDot (g r) (projectBoxPoint V corner) := by
    apply hz r
    intro x hx
    simp only [projectionDot_image]
    exact projectionCorner_max lo hi top _ x (hc r) hx
  calc
    projectionDot p z = ∑ r, w r * projectionDot (g r) z := by
      rw [funext hp, dot_combination]
    _ ≤ ∑ r, w r * projectionDot (g r) (projectBoxPoint V corner) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hr r) (hw r)
    _ = projectionDot p (projectBoxPoint V corner) := by rw [funext hp, dot_combination]
    _ ≤ b := hb corner (projectionCorner_mem lo hi hlo _)

end LPBounds
