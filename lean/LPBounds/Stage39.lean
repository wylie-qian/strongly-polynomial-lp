import Mathlib.Tactic

/-! Stage 39. Joint failed-band accounting and two-model clocks.
The occupancy estimates, market implementation and recursive LP reduction
are separate obligations described in research/stage39. -/
namespace LPBounds

/-- Conditional pivot hits after up to a fraction a of the old band was removed.
Here t is the test mass inside the old band and y is its surviving mass. -/
theorem band39_surviving (p a x t y : ℝ)
    (hp : 0 < p) (ha : a < 1) (hx : x ≤ a)
    (ht : t ≤ p) (hy : t - x*p ≤ y) (hn : 0 ≤ y) :
    max 0 ((t-a*p) / ((1-a)*p)) ≤ y / ((1-x)*p) := by
  have da : 0 < (1-a)*p := mul_pos (by linarith) hp
  have dx : 0 < (1-x)*p := mul_pos (by linarith) hp
  refine max_le (div_nonneg hn dx.le) ?_
  rw [div_le_div_iff₀ da dx]
  calc
    _ ≤ (t-x*p)*((1-a)*p) := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ht)) hp.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hy da.le

/-- The fraction of failed pivots multiplies only the active part.
The shared nonnegative future term is credited once. -/
theorem band39_transfer (x a C active future incoming promise : ℝ)
    (hx : x ≤ 1) (ha : a < 1) (hf : 0 ≤ future)
    (hact : 0 ≤ active) (hb : promise ≤ active + future)
    (hpay : (1-x)*active + (1-a)*future ≤ (1-a)*(C*incoming)) :
    min 1 ((1-x)/(1-a)) * promise ≤ C*incoming := by
  have d : 0 < 1-a := by linarith
  have h : 0 ≤ min 1 ((1-x)/(1-a)) :=
    le_min zero_le_one (div_nonneg (sub_nonneg.mpr hx) d.le)
  have hm := mul_le_mul_of_nonneg_left hb h
  refine hm.trans ?_
  rcases le_total x a with hxa | hax
  · rw [min_eq_left ((le_div_iff₀ d).mpr (by linarith))]
    apply le_of_mul_le_mul_left _ d
    nlinarith [mul_nonneg (sub_nonneg.mpr hxa) hact]
  · rw [min_eq_right ((div_le_iff₀ d).mpr (by linarith)), div_mul_eq_mul_div]
    apply (div_le_iff₀ d).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hax) hf]

/-- A common set of failed probes gets the improved bound. On remaining
probes we may fall back to the ordinary nonnegative guarantee. -/
theorem band39_common_probes {ι : Type*} (s good : Finset ι)
    (f : ι → ℝ) (e : ℝ) (he : 0 ≤ e) (hg : good ⊆ s)
    (hm : s.card ≤ 2 * good.card)
    (hgood : ∀ i ∈ good, e ≤ f i) (hrest : ∀ i ∈ s, 0 ≤ f i) :
    (s.card : ℝ) * (e/2) ≤ ∑ i ∈ s, f i := by
  have hcast : (s.card : ℝ) ≤ 2 * (good.card : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ ∑ _i ∈ good, e := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hcast he]
    _ ≤ ∑ i ∈ good, f i := Finset.sum_le_sum hgood
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hg (fun i hi _ => hrest i hi)

/-- Convex combination of two menu payouts. -/
theorem band39_gain (m b tau h g : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ tau)
    (hb : h ≤ b) (hg : 0 ≤ g) :
    g * (1 - m * (1-tau*h)) ≤ g * (1 - m * (1-tau*b)) := by
  apply mul_le_mul_of_nonneg_left _ hg
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hb ht) _) hm) _

/-- Interpolating a hit minorant and an affine refund preserves both
endpoint tests. Includes the cut where the flat promise takes over. -/
theorem band39_interpolate (w l r u v g h b e : ℝ)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hg : 0 ≤ g)
    (hh : (1-w)*l+w*r ≤ h) (hb : (1-w)*u+w*v ≤ b)
    (hl : e ≤ g*l+u) (hr : e ≤ g*r+v) : e ≤ g*h+b := by
  nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hw'),
    mul_le_mul_of_nonneg_left hr hw, mul_le_mul_of_nonneg_left hh hg]

theorem band39_bucket_cost (b n : ℕ) (q : ℕ) (h : q*b = n) :
    q^7 * (b^3 * b^4) = n^7 := by rw [← h, mul_pow, ← pow_add]

/-- Even when different pivots have different thresholds, use the coordinate
witness for the largest threshold to obtain one common set of probes. -/
theorem band39_same_subset {ι β : Type*} (s : Finset ι)
    (t : β → ℝ) (returned : ℝ) (probe : ι → ℝ) (b : β)
    (hmax : ∀ j, t j ≤ t b) (hfail : t b < returned)
    (hmedian : ∀ u < returned, s.card ≤ 2 * (s.filter fun i => u < probe i).card) :
    ∃ good ⊆ s, s.card ≤ 2 * good.card ∧ ∀ i ∈ good, ∀ j, t j < probe i := by
  refine ⟨s.filter fun i => t b < probe i, Finset.filter_subset _ _, hmedian _ hfail, ?_⟩
  intro i hi j
  exact lt_of_le_of_lt (hmax j) (Finset.mem_filter.mp hi).2

/-- An expectation of pointwise bounds charges the same future reserve once. -/
theorem band39_shared {ι : Type*} (s : Finset ι) (w active : ι → ℝ)
    (future target : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, target ≤ active i + future) :
    target ≤ (∑ i ∈ s, w i * active i) + future := by
  have hh := Finset.sum_le_sum (s := s) (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi))
  simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm, one_mul] using hh

theorem band39_credit :
    (1 : ℚ) < (28083237796 / 10^9) / (29027285864 / 10^9) +
      1 / (30747677812 / 10^9) := by norm_num

theorem band39_clocks :
    let q : ℚ := 28083237796 / 10^9
    let slack : ℚ := 1 / 10^6
    let total := fun c : ℚ => max (89/4) (max (6+q+c+slack) (6+q+1+(c-1)+slack))
    6+q+1 = 35083237796/10^9 ∧
    total 7 = 41083238796/10^9 ∧ total 8 = 42083238796/10^9 := by
  norm_num [max_def]

end LPBounds
