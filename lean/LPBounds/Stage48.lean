import Mathlib.Tactic

/-! Local algebra of skew charts, source elimination and dense blow-ups. -/

namespace LPBounds

variable {ι : Type} [Fintype ι]

theorem source48_nonneg (c x : ι → ℝ) (h : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ i, c i * x i :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hx i)

theorem source48_zero (c x : ι → ℝ) (h : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i)
    (hz : ∑ i, c i * x i = 0) (j : ι) (hp : 0 < x j) : c j = 0 := by
  have t := Finset.single_le_sum
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (h i) (hx i)) (Finset.mem_univ j)
  rw [hz] at t
  exact le_antisymm (nonpos_of_mul_nonpos_left t hp) (h j)

theorem source48_forced (c x : ι → ℝ) (h : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i)
    (j : ι) (hc : 0 < c j) (hp : 0 < x j) : 0 < ∑ i, c i * x i := by
  exact lt_of_lt_of_le (mul_pos hc hp) (Finset.single_le_sum
    (fun i (_ : i ∈ Finset.univ) => mul_nonneg (h i) (hx i)) (Finset.mem_univ j))

theorem source48_exchange (a b v p q : ℝ) (hv : v ≠ 0) :
    (-( -v*a+q)+q)/v = a ∧ ((v*b+p)-p)/v = b := by
  constructor <;> field_simp <;> ring

theorem source48_restore (a b h u v : ℝ) (ha : 0 < a) (hb : b = 0)
    (hh : 0 < h) (hu : 0 ≤ u) (hv : v = 0) :
    0 < h*a+u ∧ h*b+v = 0 := by
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos hh ha) hu, by simp [hb,hv]⟩

theorem source48_descend (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a^2+b^2 < (a+b)^2 := by
  nlinarith [Nat.mul_pos ha hb]

theorem source48_support (k : ι → ℕ) (p : ℕ) (h : ∑ i, k i ≤ p) (q : ℕ) :
    ∑ i, k i^(q+1) ≤ p^(q+1) := by
  calc
    ∑ i, k i^(q+1) ≤ ∑ i, p^q*k i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_succ]
      have t := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (k j)) hi
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (t.trans h) q)
    _ ≤ _ := by rw [← Finset.mul_sum, pow_succ]; exact Nat.mul_le_mul_left _ h

theorem source48_clone (x y a b u v t : ℝ) :
    x*(1+t*u*a)*(y*(1+t*v*b))-x*(1+t*v*a)*(y*(1+t*u*b)) =
    x*y*t*(u-v)*(a-b) := by ring

theorem source48_minor (a b c d e f g h : ℝ) :
    (a+e)*(b+f)-(c+g)*(d+h)-(a*b-c*d) =
      e*(b+f)+a*f-g*(d+h)-c*h := by ring

theorem source48_cost :
    let total := fun e : ℚ => 1 + (7/10)*(e-1)
    total (40687233546/10^9) = 287810634822/10^10 ∧
    total (41687233546/10^9) = 294810634822/10^10 ∧
    total (34687232546/10^9) = 245810627822/10^10 := by norm_num

theorem source48_step (a b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : a < 0 → t ≤ b/(-a)) : 0 ≤ b+t*a := by
  by_cases ha : a < 0
  · have hf := (le_div_iff₀ (neg_pos.mpr ha)).mp (h ha)
    linarith
  · exact add_nonneg hb (mul_nonneg ht (le_of_not_gt ha))

theorem source48_hit (a b : ℝ) (ha : a < 0) :
    b + b/(-a)*a = 0 := by
  have hn : a ≠ 0 := ne_of_lt ha
  field_simp
  ring

theorem source48_live (x y : ι → ℝ) (T : ι → ι → ℝ)
    (h : ∀ i, y i = ∑ j, T i j * x j)
    (hx : ∀ j, 0 ≤ x j) (i : ι) (hi : 0 < y i) : ∃ j, 0 < x j := by
  by_contra! hn
  have hz : ∀ j, x j = 0 := fun j => le_antisymm (hn j) (hx j)
  rw [h i] at hi
  simp [hz] at hi

omit [Fintype ι] in
theorem source48_drop (old new : Finset ι) (j : ι)
    (hs : new ⊆ old) (ho : j ∈ old) (hn : j ∉ new) : new.card < old.card :=
  Finset.card_lt_card ⟨hs, fun h => hn (h ho)⟩

end LPBounds
