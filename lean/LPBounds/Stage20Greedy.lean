import LPBounds.Stage20Regret
import LPBounds.Stage20Sort

/-!
# Actual sorted greedy calls and their queried-chain values

The ordered greedy vector is derived from actual set-value differences.
The minimum queried chain value is bounded by the iterate's linear value
using finite summation by parts and the descending order of the iterate.
-/

namespace LPBounds

open scoped BigOperators
noncomputable section

def stage20GreedyOracle (n : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n)
    (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  stage19Greedy (fun s => f (s.image (sorter.order x))) ((sorter.order x).symm i)

theorem stage20_sorter_mem (n : ℕ) (sorter : Stage20Sorter n)
    (x : ℕ → ℝ) (i : ℕ) (hi : i < n) : sorter.order x i < n := by
  have h : sorter.order x i ∈ (Finset.range n).image (sorter.order x) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  rw [sorter.ground] at h
  exact Finset.mem_range.mp h

theorem stage20_sorter_inverse_mem (n : ℕ) (sorter : Stage20Sorter n)
    (x : ℕ → ℝ) (i : ℕ) (hi : i < n) : (sorter.order x).symm i < n := by
  have h : i ∈ (Finset.range n).image (sorter.order x) := by
    rw [sorter.ground]
    exact Finset.mem_range.mpr hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
  simpa using Finset.mem_range.mp hj

theorem stage20_greedy_base (n : ℕ) (f : Finset ℕ → ℝ)
    (sorter : Stage20Sorter n) (x : ℕ → ℝ)
    (hsub : stage19Submodular f) (hzero : f ∅ = 0) :
    stage19Base n f (stage20GreedyOracle n f sorter x) :=
  stage19_ordered_greedy_base n f hsub hzero (sorter.order x) (sorter.ground x)

theorem stage20_greedy_norm (n : ℕ) (f : Finset ℕ → ℝ)
    (sorter : Stage20Sorter n) (x : ℕ → ℝ)
    (hsub : stage19Submodular f) (hzero : f ∅ = 0)
    (htotal : f (Finset.range n) = 0)
    (hupper : ∀ s, s ⊆ Finset.range n → f s ≤ 1) :
    stage20NormSq n (stage20GreedyOracle n f sorter x) ≤ 4 :=
  stage19_base_norm_sq n f _ (stage20_greedy_base n f sorter x hsub hzero) htotal hupper

theorem stage20_sum_by_parts (n : ℕ) (a F : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, a i * (F (i+1) - F i)) =
      a n * F n - a 0 * F 0 +
        ∑ i ∈ Finset.range n, (a i - a (i+1)) * F (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring

theorem stage20_difference_sum (n : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (a i - a (i+1))) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem stage20_greedy_dot_ordered (n : ℕ) (f : Finset ℕ → ℝ)
    (sorter : Stage20Sorter n) (x : ℕ → ℝ) :
    stage20Dot n (stage20GreedyOracle n f sorter x) x =
      ∑ i ∈ Finset.range n, x (sorter.order x i) *
        stage19Greedy (fun s => f (s.image (sorter.order x))) i := by
  unfold stage20Dot
  calc
    _ = ∑ i ∈ (Finset.range n).image (sorter.order x),
        stage20GreedyOracle n f sorter x i * x i := by rw [sorter.ground]
    _ = ∑ i ∈ Finset.range n,
        stage20GreedyOracle n f sorter x (sorter.order x i) * x (sorter.order x i) := by
      apply Finset.sum_image
      intro i _ j _ hij
      exact (sorter.order x).injective hij
    _ = _ := by simp [stage20GreedyOracle, mul_comm]

/-- The least actually queried chain value lies below the sorted greedy
linear value. This is proved from its chain values, without a Lovasz
extension or primal-dual-gap premise. -/
theorem stage20_chain_linear_bound (n : ℕ) (hn : 0 < n)
    (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n) (x : ℕ → ℝ)
    (hzero : f ∅ = 0) (hbox : ∀ i < n, 0 ≤ x i ∧ x i ≤ 1)
    (U : ℝ) (hU0 : U ≤ 0)
    (hU : ∀ k ≤ n, U ≤ f ((Finset.range k).image (sorter.order x))) :
    U ≤ stage20Dot n (stage20GreedyOracle n f sorter x) x := by
  let a : ℕ → ℝ := fun i => if i < n then x (sorter.order x i) else 0
  let F : ℕ → ℝ := fun k => f ((Finset.range k).image (sorter.order x))
  have haN : a n = 0 := by simp [a]
  have ha0 : a 0 ≤ 1 := by
    simpa [a, hn] using (hbox _ (stage20_sorter_mem n sorter x 0 hn)).2
  have hdiff : ∀ i ∈ Finset.range n, 0 ≤ a i - a (i+1) := by
    intro i hi
    have hin := Finset.mem_range.mp hi
    by_cases hh : i+1 < n
    · simp only [a, ite_eq_left hin, ite_eq_left hh]
      exact sub_nonneg.mpr (sorter.decreasing x i hh)
    · simp only [a, ite_eq_left hin, ite_eq_right hh, sub_zero]
      exact (hbox _ (stage20_sorter_mem n sorter x i hin)).1
  have hparts := stage20_sum_by_parts n a F
  have hF0 : F 0 = 0 := by simpa [F] using hzero
  rw [haN, hF0] at hparts
  simp only [zero_mul, mul_zero, sub_zero, zero_add] at hparts
  have hlin : stage20Dot n (stage20GreedyOracle n f sorter x) x =
      ∑ i ∈ Finset.range n, (a i - a (i+1)) * F (i+1) := by
    rw [stage20_greedy_dot_ordered, ← hparts]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [a, ite_eq_left (Finset.mem_range.mp hi), stage19Greedy, F]
  rw [hlin]
  calc
    U ≤ U * a 0 := by nlinarith
    _ = ∑ i ∈ Finset.range n, (a i - a (i+1)) * U := by
      rw [← Finset.sum_mul, stage20_difference_sum, haN]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left (hU (i+1) (by
        have := Finset.mem_range.mp hi
        omega)) (hdiff i hi)

/-- Averaging the bases of the actual finite run remains a valid base. -/
theorem stage20_average_base (n T : ℕ) (hT : 0 < T)
    (f : Finset ℕ → ℝ) (gradient : ℕ → ℕ → ℝ)
    (hb : ∀ t < T, stage19Base n f (gradient t)) :
    stage19Base n f (stage20Average T gradient) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have exchange (s : Finset ℕ) :
      (∑ i ∈ s, stage20Average T gradient i) =
        (∑ t ∈ Finset.range T, ∑ i ∈ s, gradient t i) / (T : ℝ) := by
    unfold stage20Average
    rw [← Finset.sum_div, Finset.sum_comm]
  refine ⟨?_, ?_⟩
  · rw [exchange]
    have hsum : (∑ t ∈ Finset.range T, ∑ i ∈ Finset.range n, gradient t i) =
        (T : ℝ) * f (Finset.range n) := by
      calc
        _ = ∑ _t ∈ Finset.range T, f (Finset.range n) := by
          apply Finset.sum_congr rfl
          intro t ht
          exact (hb t (Finset.mem_range.mp ht)).1
        _ = _ := by simp
    rw [hsum]
    field_simp
  · intro s hs
    rw [exchange]
    apply (div_le_iff₀ hTr).mpr
    calc
      _ ≤ ∑ _t ∈ Finset.range T, f s :=
        Finset.sum_le_sum fun t ht => (hb t (Finset.mem_range.mp ht)).2 s hs
      _ = _ := by simp [mul_comm]

end
end LPBounds
