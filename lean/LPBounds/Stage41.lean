import Mathlib.Tactic

/-! Support recovery for the homogeneous proxy and a support reduction step. -/
namespace LPBounds

theorem pencil41_inactive (n K x residual : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ K) (hd : x ≤ n*K^2*residual)
    (he : residual ≤ 1/(64*n^4*K^6)) : x ≤ 1/(64*n^3*K^4) := by
  have a : 0 < n := by linarith
  have b : 0 < K := by linarith
  calc
    _ ≤ n*K^2*(1/(64*n^4*K^6)) := hd.trans (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by field_simp

theorem pencil41_active (m total rest v x spill : ℝ)
    (h : m ≤ total) (hb : total ≤ v + rest + spill)
    (hr : rest ≤ m - 1) (hs : spill ≤ 1/64) (hv : v ≤ x) :
    63/64 ≤ x := by linarith

theorem pencil41_projection (n K : ℝ) (hn : 1 ≤ n) (hk : 1 ≤ K) :
    n*K^2*(1/(64*n^4*K^6) + n*K*(1/(64*n^3*K^4))) ≤ 1/32 := by
  have a : 0 < n := by linarith
  have b : 0 < K := by linarith
  have a1 : 1 ≤ n^3 := one_le_pow₀ hn
  have b1 : 1 ≤ K^4 := one_le_pow₀ hk
  have u := one_le_mul_of_one_le_of_one_le a1 b1
  have v := one_le_mul_of_one_le_of_one_le hn hk
  calc
    _ = 1/(64*(n^3*K^4)) + 1/(64*(n*K)) := by field_simp
    _ ≤ 1/64 + 1/64 := by
      exact add_le_add (one_div_le_one_div_of_le (by norm_num) (by linarith))
        (one_div_le_one_div_of_le (by norm_num) (by linarith))
    _ = _ := by norm_num

theorem pencil41_repaired (x delta : ℝ) (hx : 63/64 ≤ x)
    (hd : |delta| ≤ 1/32) : 1/2 < x - delta := by
  linarith [(le_abs_self delta).trans hd]

theorem pencil41_strip (x q step : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ step)
    (h : 0 < q → step ≤ x / q) : 0 ≤ x - step*q := by
  by_cases hq : 0 < q
  · exact sub_nonneg.mpr ((le_div_iff₀ hq).mp (h hq))
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hq)).trans hx)

theorem pencil41_drop (x q : ℝ) (hq : 0 < q) : x - (x / q)*q = 0 := by
  rw [div_mul_cancel₀ _ hq.ne', sub_self]

end LPBounds
