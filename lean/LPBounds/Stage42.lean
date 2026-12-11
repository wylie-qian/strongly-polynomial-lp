import Mathlib.Tactic

/-! Arbitrary-subspace peeling. These lemmas are local, not a termination theorem. -/
namespace LPBounds

theorem peel42_dual (u v cost δ error : ℝ)
    (h : δ*cost + v < 1/2)
    (h1 : 1 ≤ u + v + error) (h2 : error ≤ δ*cost) : 1/2 < u := by
  linarith

theorem peel42_gap (K pos neg loss : ℝ)
    (hk : 1 ≤ K) (hp : 1/2 - loss ≤ pos) (hn : neg ≤ loss)
    (hl : loss ≤ 1/(32*K)) : K*neg < pos := by
  have a : 0 < K := by linarith
  have b := (le_div_iff₀ (by positivity : 0 < 32*K)).mp hl
  have c : loss ≤ 1/32 := hl.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hn a.le]

theorem peel42_bad_atom {ι : Type} [Fintype ι] (p m : ι → ℝ) (K : ℝ)
    (h : K * (∑ i, m i) < ∑ i, p i) : ∃ i, K*m i < p i := by
  by_contra! hn
  rw [Finset.mul_sum] at h
  exact (not_le.mpr h) (Finset.sum_le_sum (fun i _ => hn i))

theorem peel42_distinct {ι : Type} [Fintype ι] (g h : ι → ℝ)
    (ortho : (∑ i, g i * h i) = 0)
    (gn : ∃ i, g i < 0) (hn : ∃ i, h i < 0) :
    ∃ i j, g i < 0 ∧ h j < 0 ∧ i ≠ j := by
  obtain ⟨i,hi⟩ := gn
  obtain ⟨j,hj⟩ := hn
  by_cases hij : i = j
  · subst j
    by_contra! he
    have nonneg : ∀ k, 0 ≤ g k * h k := by
      intro k
      by_cases e : k = i
      · subst k
        exact (mul_pos_of_neg_of_neg hi hj).le
      · have u : 0 ≤ g k := le_of_not_gt (fun a => e (he k i a hj))
        have v : 0 ≤ h k := le_of_not_gt (fun a => e (he i k hi a).symm)
        exact mul_nonneg u v
    have u := Finset.single_le_sum (fun k _ => nonneg k) (Finset.mem_univ i)
    exact (not_le.mpr (mul_pos_of_neg_of_neg hi hj)) (u.trans_eq ortho)
  · exact ⟨i,j,hi,hj,hij⟩

theorem peel42_replace (a b di dj n : ℝ) (ha : 0 < a) (hb : b ≠ 0)
    (hi : 0 < di) (hj : 0 < dj) (hn : 0 < n) :
    di * (-(n*(dj*a))/(di*b)) = dj * (-(n*a)/b) := by
  field_simp

theorem peel42_lift (x y r : ℝ) (hy : 0 < y) (hr : (1-x)/y ≤ r) :
    1 ≤ x + r*y := by
  linarith [(div_le_iff₀ hy).mp hr]

theorem peel42_two_rays (x y t : ℝ)
    (hp : 0 < y → -x / y ≤ t)
    (hn : y < 0 → t ≤ -x / y)
    (hz : y = 0 → 0 ≤ x) : 0 ≤ x + t*y := by
  rcases lt_trichotomy y 0 with h | h | h
  · linarith [(le_div_iff_of_neg h).mp (hn h)]
  · rw [h,mul_zero,add_zero]
    exact hz h
  · linarith [(div_le_iff₀ h).mp (hp h)]

end LPBounds
