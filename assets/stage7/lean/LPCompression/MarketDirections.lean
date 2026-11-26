import LPCompression.MarketCertificate

/-!
# Exact market direction certificates

Finite-sum and affine-support interfaces for Stage 7. The graph, max-flow/min-cut
algorithm, active-option extraction, threshold sorting, and complete LP solver
are NOT formalized here. Cut lower bounds and residual budgets are explicit
hypotheses. All support and residual statements concern a fixed objective.
-/

namespace LPCompression.MarketDirections
set_option autoImplicit false

/-- Pairing is bounded by coordinate radius times one-norm. -/
theorem dot_le_radius_one_norm {I : Type*} [Fintype I]
    (p v : I → ℝ) (r : ℝ) (hv : ∀ i, |v i| ≤ r) :
    (∑ i, p i * v i) ≤ r * ∑ i, |p i| := by
  calc
    (∑ i, p i * v i) ≤ ∑ i, |p i| * r := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        p i * v i ≤ |p i * v i| := le_abs_self _
        _ = |p i| * |v i| := abs_mul _ _
        _ ≤ |p i| * r := mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = r * ∑ i, |p i| := by simp_rw [mul_comm _ r]; rw [Finset.mul_sum]

/-- Leftover mass assigned to options of one-norm at most one gives a matching
one-norm imbalance budget; this is the partial-flow completion interface. -/
theorem residual_one_norm_le_mass {E I : Type*} [Fintype E] [Fintype I]
    (r : E → ℝ) (q : E → I → ℝ)
    (hr : ∀ e, 0 ≤ r e) (hq : ∀ e, ∑ i, |q e i| ≤ 1) :
    (∑ i, |∑ e, r e * q e i|) ≤ ∑ e, r e := by
  calc
    (∑ i, |∑ e, r e * q e i|) ≤ ∑ i, ∑ e, |r e * q e i| := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ e, ∑ i, r e * |q e i| := by
      simp_rw [abs_mul, abs_of_nonneg (hr _)]
      exact Finset.sum_comm
    _ = ∑ e, r e * ∑ i, |q e i| := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ e, r e := by
      apply Finset.sum_le_sum
      intro e he
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq e) (hr e)

/-- Cut lower bound plus allocation residual upper bound close to equality. -/
theorem allocation_cut_closes {E O I : Type*}
    [Fintype E] [Fintype O] [Fintype I]
    (w g : E → ℝ) (a : E → O → ℝ)
    (c : E → O → I → ℝ) (d : I → ℝ) (delta : ℝ)
    (ha : ∀ e o, 0 ≤ a e o)
    (hmass : ∀ e, ∑ o, a e o = w e)
    (hactive : ∀ e o, a e o ≠ 0 → g e ≤ ∑ i, c e o i * d i)
    (hd : ∀ i, |d i| ≤ 1)
    (hres : (∑ i, |∑ e, ∑ o, a e o * c e o i|) ≤ delta)
    (hcut : delta ≤ ∑ e, w e * g e) :
    (∑ e, w e * g e) = delta ∧
      (∑ i, |∑ e, ∑ o, a e o * c e o i|) = delta := by
  have hgain := MarketCertificate.allocated_gain_bound w g a
    (fun e o => ∑ i, c e o i * d i) ha hmass hactive
  rw [MarketCertificate.allocation_payoff_eq_imbalance] at hgain
  have hnorm := MarketCertificate.imbalance_dot_le_one_norm
    (fun i => ∑ e, ∑ o, a e o * c e o i) d hd
  exact ⟨le_antisymm ((hgain.trans hnorm).trans hres) hcut,
    le_antisymm hres (hcut.trans (hgain.trans hnorm))⟩

/-- The cut direction lower-bounds the norm of every full active allocation. -/
theorem cut_lower_bounds_all_allocations {E O I : Type*}
    [Fintype E] [Fintype O] [Fintype I]
    (w g : E → ℝ) (a : E → O → ℝ)
    (c : E → O → I → ℝ) (d : I → ℝ) (delta : ℝ)
    (ha : ∀ e o, 0 ≤ a e o)
    (hmass : ∀ e, ∑ o, a e o = w e)
    (hactive : ∀ e o, a e o ≠ 0 → g e ≤ ∑ i, c e o i * d i)
    (hd : ∀ i, |d i| ≤ 1)
    (hcut : delta ≤ ∑ e, w e * g e) :
    delta ≤ ∑ i, |∑ e, ∑ o, a e o * c e o i| := by
  have hgain := MarketCertificate.allocated_gain_bound w g a
    (fun e o => ∑ i, c e o i * d i) ha hmass hactive
  rw [MarketCertificate.allocation_payoff_eq_imbalance] at hgain
  exact hcut.trans (hgain.trans (MarketCertificate.imbalance_dot_le_one_norm
    (fun i => ∑ e, ∑ o, a e o * c e o i) d hd))

/-- A common minimizing option stays minimizing under nonnegative layer sums.
Signed threshold layers provide this hypothesis; arbitrary layers need not. -/
theorem common_minimizer_of_layers {O J : Type*} [Fintype J]
    (pay : O → J → ℝ) (lam : J → ℝ) (o0 : O)
    (hlam : ∀ j, 0 ≤ lam j)
    (hmin : ∀ o j, pay o0 j ≤ pay o j) :
    ∀ o, (∑ j, lam j * pay o0 j) ≤ ∑ j, lam j * pay o j := by
  intro o
  exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hmin o j) (hlam j))

/-- A unit mass layer decomposition transfers a nonnegative layer bound. -/
theorem layer_gain_bound {J : Type*} [Fintype J]
    (lam gain : J → ℝ) (delta : ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hmass : (∑ j, lam j) ≤ 1)
    (hdelta : 0 ≤ delta) (hgain : ∀ j, gain j ≤ delta) :
    (∑ j, lam j * gain j) ≤ delta := by
  calc
    (∑ j, lam j * gain j) ≤ ∑ j, lam j * delta :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hgain j) (hlam j))
    _ = (∑ j, lam j) * delta := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * delta := mul_le_mul_of_nonneg_right hmass hdelta
    _ = delta := one_mul _

/-- Positive gain of a layer sum forces a positive layer. -/
theorem positive_layer_exists {J : Type*} [Fintype J]
    (lam gain : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpos : 0 < ∑ j, lam j * gain j) :
    ∃ j, 0 < gain j := by
  by_contra h
  push Not at h
  have hn : (∑ j, lam j * gain j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos (hlam j) (h j)
  linarith

/-- The supporting plane condition, without assuming an optimization oracle. -/
def SupportsAt {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) (y p : I → ℝ) : Prop :=
  ∀ x, f y + (∑ i, p i * (x i - y i)) ≤ f x

/-- If the same support plane touches another point, its vector remains a
support vector there. This proves first-affine-step residual monotonicity. -/
theorem support_transfers_along_affine_segment {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) (y z p : I → ℝ)
    (hsupport : SupportsAt f y p)
    (htouch : f z = f y + ∑ i, p i * (z i - y i)) :
    SupportsAt f z p := by
  intro x
  have hsum : (∑ i, p i * (z i - y i)) + (∑ i, p i * (x i - z i)) =
      ∑ i, p i * (x i - y i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    f z + (∑ i, p i * (x i - z i)) =
        f y + (∑ i, p i * (x i - y i)) := by rw [htouch]; linarith [hsum]
    _ ≤ f x := hsupport x

/-- A support vector and a coordinate radius certify the objective gap. -/
theorem suboptimality_le_radius_residual {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) (y z p : I → ℝ) (r delta : ℝ)
    (hsupport : SupportsAt f y p) (hr : 0 ≤ r)
    (hdist : ∀ i, |y i - z i| ≤ r)
    (hres : (∑ i, |p i|) ≤ delta) :
    f y - f z ≤ r * delta := by
  have hs := hsupport z
  have hneg : (∑ i, p i * (z i - y i)) = -(∑ i, p i * (y i - z i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hneg] at hs
  have hdot := dot_le_radius_one_norm p (fun i => y i - z i) r hdist
  have hmul := mul_le_mul_of_nonneg_left hres hr
  linarith

/-- Clipping cannot increase a scalar option above its old utility or zero
when its bid is at most the clipping radius. -/
theorem clipped_option_le_outside_max (b t B : ℝ)
    (hB : 0 ≤ B) (hb : b ≤ B) :
    b - max (-B) (min B t) ≤ max 0 (b - t) := by
  by_cases hlo : t < -B
  · rw [min_eq_right (by linarith : t ≤ B), max_eq_left (le_of_lt hlo)]
    exact (by linarith : b - -B ≤ b - t).trans (le_max_right _ _)
  · have hlo' : -B ≤ t := le_of_not_gt hlo
    by_cases hhi : B < t
    · rw [min_eq_left (le_of_lt hhi), max_eq_right (by linarith : -B ≤ B)]
      exact (sub_nonpos.mpr hb).trans (le_max_left _ _)
    · rw [min_eq_right (le_of_not_gt hhi), max_eq_right hlo']
      exact le_max_right _ _

/-- Two points in the same centered price box are at most twice its radius apart. -/
theorem same_box_distance_le (y z B : ℝ)
    (hy : |y| ≤ B) (hz : |z| ≤ B) :
    |y - z| ≤ 2 * B := by
  calc
    |y - z| ≤ |y| + |z| := abs_sub _ _
    _ ≤ B + B := add_le_add hy hz
    _ = 2 * B := by ring

/-- A support vector attaining the old minimum norm survives an affine step,
so the new minimum support norm cannot be larger. -/
theorem first_affine_step_residual_nonincreasing {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) (y z p : I → ℝ) (delta delta' : ℝ)
    (hsupport : SupportsAt f y p)
    (htouch : f z = f y + ∑ i, p i * (z i - y i))
    (hnorm : (∑ i, |p i|) = delta)
    (hminimum : ∀ q, SupportsAt f z q → delta' ≤ ∑ i, |q i|) :
    delta' ≤ delta := by
  rw [← hnorm]
  exact hminimum p (support_transfers_along_affine_segment f y z p hsupport htouch)

/-- On a support-face plateau, the sum of nonnegative weighted option slacks
vanishes, hence every positive-mass option remains active. -/
theorem positive_mass_has_zero_slack {J : Type*} [Fintype J]
    (a slack : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hslack : ∀ j, 0 ≤ slack j)
    (hsum : (∑ j, a j * slack j) = 0) (j : J) (hpos : 0 < a j) :
    slack j = 0 := by
  have hterm : a j * slack j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => mul_nonneg (ha k) (hslack k))).mp hsum j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos)

end LPCompression.MarketDirections
