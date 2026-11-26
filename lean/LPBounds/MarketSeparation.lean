import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic

namespace LPBounds
set_option autoImplicit false

private def thresholdWealth (n : ℕ) (u v : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => if j < i then u else v

private theorem thresholdWealth_diff (n : ℕ) (u v : ℝ) (x : Fin (n+1) → ℝ) (i : Fin n) :
    (thresholdWealth n u v).mulVec x i.succ -
        (thresholdWealth n u v).mulVec x i.castSucc = (u - v) * x i.castSucc := by
  change (∑ j, (if j < i.succ then u else v) * x j) -
    (∑ j, (if j < i.castSucc then u else v) * x j) = _
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin (n+1), (if j = i.castSucc then (u - v) * x i.castSucc else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases heq : j = i.castSucc
      · subst j
        simp [show i.castSucc < i.succ by exact Fin.castSucc_lt_succ, sub_mul]
      · by_cases hlt : j < i.castSucc
        · have hsu : j < i.succ := lt_trans hlt Fin.castSucc_lt_succ
          simp [hlt, hsu, heq]
        · have hns : ¬ j < i.succ := by
            intro hsu
            have h1 : j.val < i.val + 1 := hsu
            have h2 : ¬ j.val < i.val := hlt
            apply heq
            apply Fin.ext
            change j.val = i.val
            omega
          simp [hlt, hns, heq]
    _ = _ := by simp

private theorem thresholdWealth_kernel (n : ℕ) (u v : ℝ) (huv : u ≠ v) (hv : v ≠ 0)
    (x : Fin (n+1) → ℝ) (hx : (thresholdWealth n u v).mulVec x = 0) : x = 0 := by
  have first (i : Fin n) : x i.castSucc = 0 := by
    have hdiff := thresholdWealth_diff n u v x i
    rw [hx] at hdiff
    simp only [Pi.zero_apply, sub_zero] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left (sub_ne_zero.mpr huv)
  have hzero := congrFun hx (0 : Fin (n+1))
  change (∑ j : Fin (n+1), (if j < (0 : Fin (n+1)) then u else v) * x j) = 0 at hzero
  simp only [not_lt_zero, ite_false] at hzero
  rw [← Finset.mul_sum] at hzero
  have hsum := (mul_eq_zero.mp hzero).resolve_left hv
  rw [Fin.sum_univ_castSucc] at hsum
  have last : x (Fin.last n) = 0 := by simpa [first] using hsum
  funext i
  exact Fin.lastCases last first i

/-- A two-sided strict comparison in an expert's gain already forces full exact rank.
The four original slots can repeat the positive options as (a,a,b,b). -/
theorem first_probe_separation_rank (n : ℕ) (u v : ℝ) (huv : u ≠ v) (hv : v ≠ 0)
    (s : ℕ) (A : Matrix (Fin (n+1)) (Fin s) ℝ) (B : Matrix (Fin s) (Fin (n+1)) ℝ)
    (hab : ∀ i j, (A * B) i j = if j < i then u else v) : n+1 ≤ s := by
  have hmat : A * B = thresholdWealth n u v := Matrix.ext hab
  have inj : Function.Injective (thresholdWealth n u v).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact thresholdWealth_kernel n u v huv hv x hx
  have hrank : (thresholdWealth n u v).rank = n + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj inj]
    simp
  simpa [hmat, hrank] using
    ((Matrix.rank_mul_le_left A B).trans A.rank_le_card_width)

end LPBounds
