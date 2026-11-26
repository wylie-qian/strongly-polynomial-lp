import LPBounds.UpperParameters
import LPBounds.PriceSymmetry
import LPBounds.CertificateFrontier
import LPBounds.OnlineRecode
import LPBounds.RebuildBudget
import LPBounds.ParkedWealth
import LPBounds.RestrictedChart
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace LPBounds

/-- On a closed directed walk the change in prices telescopes. Hence every
    feasible common spread bounds the mean weight on each registered cycle. -/
theorem chartPrice_cycle_certificate {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    (w p : ι → ℚ) (spread : ℚ) (h : ∀ i, w i - (p (next i) - p i) ≤ spread) :
    ∑ i, w i ≤ Fintype.card ι * spread := by
  calc
    _ = ∑ i, (w i - (p (next i) - p i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp]
      ring
    _ ≤ ∑ _ : ι, spread := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- In the finite reference oracle the two opposite-surplus generators
    can be mixed without losing the nonnegative strict target. -/
theorem chartSlice_opposite_generators {g h x y : ℚ}
    (hg : 0 < g) (hh : h < 0) (hx : 0 < x) (hy : 0 ≤ y) :
    (-h)*g + g*h = 0 ∧ 0 < (-h)*x + g*y := by
  exact ⟨by ring, add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hh) hx)
    (mul_nonneg hg.le hy)⟩

/-- Sum the per-proposal cubic crossing budget over the actual proposal
    sequence in one segment, including visits after a sibling's return. -/
theorem chartPrice_history_visits (visits : ℕ → ℕ) (q c : ℕ)
    (localBound : ∀ j < q, visits j ≤ c*(j+1)^3) :
    ∑ j ∈ Finset.range q, visits j ≤ c*q^4 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range q, c*q^3 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjq := Finset.mem_range.mp hj
      exact (localBound j hjq).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hjq 3))
    _ = _ := by simp; ring

/-- Combine all search segments with the per-quote and one-time calibration
    budgets. Multiplicative prefactors may carry the suppressed logarithms. -/
theorem chartPrice_total_cost {n w q setup price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq*n^7) (hs : setup ≤ cs*n^28)
    (hw : price ≤ cw*n^w) (hc : calibration ≤ cc*n^23) :
    setup + q*(price+calibration) ≤ (cs+cq*cw+cq*cc)*n^(max 30 (7+w)) := by
  have h28 : n^28 ≤ n^(max 30 (7+w)) :=
    Nat.pow_le_pow_right hn (le_trans (by decide : 28 ≤ 30) (le_max_left ..))
  have h30 : n^30 ≤ n^(max 30 (7+w)) := Nat.pow_le_pow_right hn (le_max_left ..)
  have h7w : n^(7+w) ≤ n^(max 30 (7+w)) := Nat.pow_le_pow_right hn (le_max_right ..)
  calc
    _ ≤ cs*n^28 + (cq*n^7)*(cw*n^w+cc*n^23) :=
      Nat.add_le_add hs (Nat.mul_le_mul hq (Nat.add_le_add hw hc))
    _ = cs*n^28 + (cq*cw)*n^(7+w) + (cq*cc)*n^30 := by rw [pow_add]; ring
    _ ≤ cs*n^(max 30 (7+w)) + (cq*cw)*n^(max 30 (7+w)) +
        (cq*cc)*n^(max 30 (7+w)) := by gcongr
    _ = _ := by ring

private theorem chartPrice_logTwo :
    (693147180559 : ℝ)/10^12 < Real.log 2 ∧ Real.log 2 < 693147180561 / 10^12 := by
  have lo := Real.sum_range_le_log_div (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 14
  have hi := Real.log_div_le_sum_range_add (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 14
  norm_num [Finset.sum_range_succ] at lo hi
  constructor <;> linarith

private theorem chartPrice_logBranchRatio :
    (296417610010 : ℝ)/10^12 < Real.log (22037/16384) ∧
      Real.log (22037/16384) < 296417610011 / 10^12 := by
  have lo := Real.sum_range_le_log_div (x := (5653/38421 : ℝ)) (by norm_num) (by norm_num) 9
  have hi := Real.log_div_le_sum_range_add (x := (5653/38421 : ℝ)) (by norm_num) (by norm_num) 9
  norm_num [Finset.sum_range_succ] at lo hi
  constructor <;> linarith

private theorem chartPrice_logLeaf :
    (259989959612 : ℝ)/10^12 < Real.log (10855000/8369849) ∧
      Real.log (10855000/8369849) < 259989959614 / 10^12 := by
  have lo := Real.sum_range_le_log_div (x := (2485151/19224849 : ℝ)) (by norm_num) (by norm_num) 8
  have hi := Real.log_div_le_sum_range_add (x := (2485151/19224849 : ℝ)) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at lo hi
  constructor <;> linarith

/-- A rational enclosure for the actual tree exponent in the published ledger. -/
theorem chartPrice_tree_exponent :
    (3846486284 : ℝ)/10^8 < FourSlotCandidate.treeExponent ∧
      FourSlotCandidate.treeExponent < 3846486285 / 10^8 := by
  rcases chartPrice_logTwo with ⟨ltwo, utwo⟩
  rcases chartPrice_logBranchRatio with ⟨lb, ub⟩
  rcases chartPrice_logLeaf with ⟨lf, uf⟩
  have hid : Real.log 22037 = Real.log (22037/16384) + 14 * Real.log 2 := by
    rw [show (22037 : ℝ) = (22037 / 16384) * (2^14) by norm_num,
      Real.log_mul (by norm_num : (22037/16384 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
    norm_num
  have pos : 0 < Real.log (10855000/8369849 : ℝ) := Real.log_pos (by norm_num)
  rw [FourSlotCandidate.treeExponent, fourSlot_transfer.1]
  change _ < Real.log 22037 / _ ∧ Real.log 22037 / _ < _
  constructor
  · apply (lt_div_iff₀ pos).2
    linarith
  · apply (div_lt_iff₀ pos).2
    linarith

/-- The shared index consumes N^8 B Q^4 scalar and N^8 B² Q^4 short-bit
    work. Here B has degree four, Q has degree a+4. The old exponents were
    39+4a and 45+4a. These identities do not assume direct pricing in N^23. -/
theorem chartPrice_fallback_exponents (a : ℝ) :
    8 + 4 + 4*(a+4) = 28 + 4*a ∧
    8 + 2*4 + 4*(a+4) = 32 + 4*a ∧
    (39+4*a) - (28+4*a) = 11 ∧ (45+4*a) - (32+4*a) = 13 := by
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Both decimal ceilings are outward rounded. -/
theorem chartPrice_general_ceilings :
    28 + 4*FourSlotCandidate.treeExponent < (18186 : ℝ)/100 ∧
      32 + 4*FourSlotCandidate.treeExponent < (18586 : ℝ)/100 := by
  obtain ⟨_, upper⟩ := chartPrice_tree_exponent
  constructor <;> linarith

end LPBounds
