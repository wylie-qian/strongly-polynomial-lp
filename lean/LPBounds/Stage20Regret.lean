import LPBounds.Stage19Submodular

/-!
# Finite projected-gradient regret with an explicit recursive trajectory

The trajectory starts at zero and applies coordinatewise clipping to
`[0,1]` after each gradient update. Projection, telescoping, averaging,
and the final 256*n bound are proved here. No regret or duality-gap
inequality is assumed. The oracle norm bound is discharged for actual
greedy submodular bases in the companion Stage20 module.
-/

namespace LPBounds

open scoped BigOperators
noncomputable section

def stage20Clip (x : ℝ) : ℝ := max 0 (min 1 x)

def stage20Dot (n : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, x i * y i

def stage20Distance (n : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (x i - y i) ^ 2

def stage20NormSq (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (g i) ^ 2

def stage20Iterate (eta : ℝ) (oracle : (ℕ → ℝ) → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun i =>
      stage20Clip (stage20Iterate eta oracle t i -
        eta * oracle (stage20Iterate eta oracle t) i)

def stage20Gradient (eta : ℝ) (oracle : (ℕ → ℝ) → ℕ → ℝ) (t : ℕ) : ℕ → ℝ :=
  oracle (stage20Iterate eta oracle t)

def stage20Average (T : ℕ) (gradient : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, gradient t i) / (T : ℝ)

def stage20NegativeChoice (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  if g i < 0 then 1 else 0

def stage20DualValue (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, min (0 : ℝ) (g i)

theorem stage20_clip_box (x : ℝ) : 0 ≤ stage20Clip x ∧ stage20Clip x ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Clipping cannot increase distance to any comparator in the cube. -/
theorem stage20_clip_distance (x y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (stage20Clip x - y) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total x 0 with hx | hx
  · rw [stage20Clip, min_eq_right (hx.trans (by norm_num)), max_eq_left hx]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy0, sq_nonneg x]
  · rcases le_total 1 x with hh | hh
    · rw [stage20Clip, min_eq_left hh, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      have he : 0 ≤ 1 - y := by linarith
      have hu : 1 - y ≤ x - y := by linarith
      simpa only [pow_two] using mul_self_le_mul_self he hu
    · rw [stage20Clip, min_eq_right hh, max_eq_right hx]

/-- A single coordinate of the projected update pays for its linear
regret using the drop in squared distance and the squared gradient. -/
theorem stage20_coordinate_step (eta x g y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 * eta * (g * x - g * y) ≤
      (x - y) ^ 2 - (stage20Clip (x - eta * g) - y) ^ 2 + eta ^ 2 * g ^ 2 := by
  have h := stage20_clip_distance (x - eta * g) y hy0 hy1
  nlinarith

theorem stage20_projected_step (n : ℕ) (eta : ℝ) (x g y : ℕ → ℝ)
    (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1) :
    2 * eta * (stage20Dot n g x - stage20Dot n g y) ≤
      stage20Distance n x y -
        stage20Distance n (fun i => stage20Clip (x i - eta * g i)) y +
          eta ^ 2 * stage20NormSq n g := by
  have h := Finset.sum_le_sum (s := Finset.range n) fun i hi =>
    stage20_coordinate_step eta (x i) (g i) (y i)
      (hy i (Finset.mem_range.mp hi)).1 (hy i (Finset.mem_range.mp hi)).2
  simpa only [stage20Dot, stage20Distance, stage20NormSq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum] using h

theorem stage20_iterate_box (eta : ℝ) (oracle : (ℕ → ℝ) → ℕ → ℝ) (t i : ℕ) :
    0 ≤ stage20Iterate eta oracle t i ∧ stage20Iterate eta oracle t i ≤ 1 := by
  cases t with
  | zero => simp [stage20Iterate]
  | succ t => exact stage20_clip_box _

/-- The finite sum telescopes on the actual recursively defined trajectory. -/
theorem stage20_regret_telescope (n T : ℕ) (eta : ℝ)
    (oracle : (ℕ → ℝ) → ℕ → ℝ) (y : ℕ → ℝ)
    (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1) :
    2 * eta * (∑ t ∈ Finset.range T,
      (stage20Dot n (stage20Gradient eta oracle t) (stage20Iterate eta oracle t) -
        stage20Dot n (stage20Gradient eta oracle t) y)) +
      stage20Distance n (stage20Iterate eta oracle T) y ≤
    stage20Distance n (fun _ => 0) y +
      eta ^ 2 * (∑ t ∈ Finset.range T, stage20NormSq n (stage20Gradient eta oracle t)) := by
  induction T with
  | zero => simp [stage20Iterate]
  | succ T ih =>
      have h := stage20_projected_step n eta (stage20Iterate eta oracle T)
        (stage20Gradient eta oracle T) y hy
      change 2 * eta * (_ - _) ≤ _ -
        stage20Distance n (stage20Iterate eta oracle (T + 1)) y + _ at h
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith

/-- A zero start lies within squared distance n of every cube comparator. -/
theorem stage20_initial_distance (n : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1) :
    stage20Distance n (fun _ => 0) y ≤ (n : ℝ) := by
  unfold stage20Distance
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨lo, hi⟩ := hy i (Finset.mem_range.mp hi)
      nlinarith
    _ = _ := by simp

/-- The accumulated regret bound follows from projection and a concrete
bound on each observed gradient norm. -/
theorem stage20_regret_bound (n T : ℕ) (eta C : ℝ)
    (oracle : (ℕ → ℝ) → ℕ → ℝ) (y : ℕ → ℝ)
    (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1)
    (hg : ∀ t < T, stage20NormSq n (stage20Gradient eta oracle t) ≤ C) :
    2 * eta * (∑ t ∈ Finset.range T,
      (stage20Dot n (stage20Gradient eta oracle t) (stage20Iterate eta oracle t) -
        stage20Dot n (stage20Gradient eta oracle t) y)) ≤
      (n : ℝ) + eta ^ 2 * ((T : ℝ) * C) := by
  have ht := stage20_regret_telescope n T eta oracle y hy
  have hstart := stage20_initial_distance n y hy
  have hend : 0 ≤ stage20Distance n (stage20Iterate eta oracle T) y :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : (∑ t ∈ Finset.range T, stage20NormSq n (stage20Gradient eta oracle t)) ≤
      (T : ℝ) * C := by
    calc
      _ ≤ ∑ _t ∈ Finset.range T, C :=
        Finset.sum_le_sum fun t ht => hg t (Finset.mem_range.mp ht)
      _ = _ := by simp
  have hweighted := mul_le_mul_of_nonneg_left hsum (sq_nonneg eta)
  linarith

/-- Averaging commutes with the actual finite-coordinate dot product. -/
theorem stage20_average_dot (n T : ℕ) (gradient : ℕ → ℕ → ℝ) (y : ℕ → ℝ) :
    stage20Dot n (stage20Average T gradient) y =
      (∑ t ∈ Finset.range T, stage20Dot n (gradient t) y) / (T : ℝ) := by
  unfold stage20Dot stage20Average
  simp only [div_mul_eq_mul_div, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem stage20_negative_choice_box (g : ℕ → ℝ) (i : ℕ) :
    0 ≤ stage20NegativeChoice g i ∧ stage20NegativeChoice g i ≤ 1 := by
  unfold stage20NegativeChoice
  split <;> norm_num

/-- The comparator chosen from negative coordinates attains the exact
minimum of the averaged linear form on the cube. -/
theorem stage20_negative_choice_value (n : ℕ) (g : ℕ → ℝ) :
    stage20Dot n g (stage20NegativeChoice g) = stage20DualValue n g := by
  unfold stage20Dot stage20DualValue
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : g i < 0
  · simp [stage20NegativeChoice, h, min_eq_right h.le]
  · simp [stage20NegativeChoice, h, min_eq_left (le_of_not_gt h)]

/-- Applying finite regret to the negative-coordinate comparator bounds
the average greedy value minus the explicitly computed dual lower bound. -/
theorem stage20_average_gap (n T : ℕ) (hT : 0 < T) (eta : ℝ) (heta : 0 < eta)
    (oracle : (ℕ → ℝ) → ℕ → ℝ)
    (hg : ∀ t < T, stage20NormSq n (stage20Gradient eta oracle t) ≤ 4) :
    (∑ t ∈ Finset.range T,
      stage20Dot n (stage20Gradient eta oracle t) (stage20Iterate eta oracle t)) / (T : ℝ) -
        stage20DualValue n (stage20Average T (stage20Gradient eta oracle)) ≤
      (n : ℝ) / (2 * eta * (T : ℝ)) + 2 * eta := by
  let y := stage20NegativeChoice (stage20Average T (stage20Gradient eta oracle))
  have hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ 1 := fun i _ => stage20_negative_choice_box _ i
  have hreg := stage20_regret_bound n T eta 4 oracle y hy hg
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hdual : (∑ t ∈ Finset.range T, stage20Dot n (stage20Gradient eta oracle t) y) / (T : ℝ) =
      stage20DualValue n (stage20Average T (stage20Gradient eta oracle)) := by
    rw [← stage20_average_dot]
    exact stage20_negative_choice_value n _
  rw [← hdual, ← sub_div, ← Finset.sum_sub_distrib]
  have hdiv := div_le_div_of_nonneg_right hreg
    (show (0 : ℝ) ≤ 2 * eta * (T : ℝ) by positivity)
  convert hdiv using 1 <;> field_simp
  ring

/-- The advertised constants are obtained from the full iteration proof,
not inserted as a gap assumption. -/
theorem stage20_gap_256 (n : ℕ) (hn : 0 < n)
    (oracle : (ℕ → ℝ) → ℕ → ℝ)
    (hg : ∀ t < 256*n, stage20NormSq n (stage20Gradient (1/32) oracle t) ≤ 4) :
    (∑ t ∈ Finset.range (256*n),
      stage20Dot n (stage20Gradient (1/32) oracle t) (stage20Iterate (1/32) oracle t)) /
        ((256*n : ℕ) : ℝ) -
      stage20DualValue n (stage20Average (256*n) (stage20Gradient (1/32) oracle)) ≤ 1/8 := by
  have h := stage20_average_gap n (256*n) (by omega) (1/32) (by norm_num) oracle hg
  have hnr : (n : ℝ) ≠ 0 := by positivity
  have heq : (n : ℝ) / (2 * (1/32) * ((256*n : ℕ) : ℝ)) + 2*(1/32) = 1/8 := by
    push_cast
    field_simp
    ring
  rw [heq] at h
  exact h

end
end LPBounds
