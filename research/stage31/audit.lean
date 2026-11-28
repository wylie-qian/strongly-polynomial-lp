import LPBounds.FundedCharge24
import Mathlib.Tactic

namespace Stage31Audit

/-- The negative logarithmic lengths are paid by the positive lengths in a
chain whose terminal covolume is at least its starting covolume. -/
theorem negativeLengthCharge {ι : Type*} (s : Finset ι) (h : ι → ℝ) (cap : ℝ)
    (hchain : 0 ≤ ∑ i ∈ s, h i) (hupper : ∀ i ∈ s, max (h i) 0 ≤ cap) :
    ∑ i ∈ s, max (-h i) 0 ≤ s.card * cap := by
  have split (i : ι) : max (-h i) 0 = max (h i) 0 - h i := by
    by_cases hi : 0 ≤ h i
    · rw [max_eq_right (by linarith : -h i ≤ 0), max_eq_left hi]; ring
    · rw [max_eq_left (by linarith : 0 ≤ -h i), max_eq_right (by linarith)]; ring
  simp_rw [split]
  rw [Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, max (h i) 0 := by linarith
    _ ≤ ∑ _i ∈ s, cap := Finset.sum_le_sum hupper
    _ = _ := by simp

/-- Product of projected lengths along a flag, before taking logarithms. -/
theorem covolumeFlag (v : ℕ → ℝ) (h : ℕ → ℝ) (n : ℕ)
    (hs : ∀ i < n, v (i+1) = v i * h i) :
    v n = v 0 * ∏ i ∈ Finset.range n, h i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [hs k (by omega), ih (fun i hi => hs i (by omega)), Finset.prod_range_succ, mul_assoc]

/-- A paid digit changes the residual by an integral multiple of the
representative. Changing the representative modulo the prefix is harmless. -/
theorem retainedCoset {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : Submodule R M) (x b r : M) (a : R)
    (hx : x - a • b ∈ P) (hr : b - r ∈ P) : x - a • r ∈ P := by
  have hr' : a • b - a • r ∈ P := by
    rw [← smul_sub]
    exact P.smul_mem a hr
  rw [← sub_add_sub_cancel x (a • b) (a • r)]
  exact P.add_mem hx hr'

/-- A certified approximation within less than a third of one unit
distinguishes all integer quotient candidates. -/
theorem uniqueRoundedQuotient (a b t D : ℤ) (hD : 0 < D)
    (ha : |3*(t-D*a)| ≤ D) (hb : |3*(t-D*b)| ≤ D) : a = b := by
  rw [abs_le] at ha hb
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have h := mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) hD.le
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) hD.le
    nlinarith

/-- A nonzero finite-field evaluation separates an eliminated row from
the integer span of the rows retained by this prime. -/
theorem strictRowSpan {V W : Type*} [AddCommGroup V] [Module ℤ V]
    [AddCommGroup W] [Module ℤ W] (φ : V →ₗ[ℤ] W) (rows : Set V) (v : V)
    (hrows : ∀ u ∈ rows, φ u = 0) (hv : φ v ≠ 0) :
    Submodule.span ℤ rows < Submodule.span ℤ (insert v rows) := by
  have hk : Submodule.span ℤ rows ≤ LinearMap.ker φ := Submodule.span_le.mpr hrows
  apply lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert v rows))
  intro he
  have hmem : v ∈ Submodule.span ℤ (insert v rows) := Submodule.subset_span (Set.mem_insert v rows)
  rw [← he] at hmem
  exact hv (hk hmem)

/-- Equal-rank sieve passes consume at least one bit of log-covolume.
Increasing rank supplies at most H bits, so both pass types sum linearly. -/
theorem sievePassBudget (same growth d : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hr : growth ≤ d) (hvol : (same : ℝ) ≤ growth * H) :
    (same : ℝ) + growth ≤ d * (1+H) := by
  have hg : (growth : ℝ) ≤ d := by exact_mod_cast hr
  have hm := mul_le_mul_of_nonneg_right hg hH
  linarith

/-- An alias of a small predicted prefix cannot be another small true prefix. -/
theorem resolvedAlias (M a b H : ℤ) (hM : 2*H < M) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (hd : M ∣ a-b) : a = b := by
  rw [abs_le] at ha hb
  obtain ⟨c,hc⟩ := hd
  rcases lt_trichotomy c 0 with h | h | h
  · have hm := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (by omega : 0 ≤ M)
    nlinarith
  · subst c; simp at hc; omega
  · have hm := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (by omega : 0 ≤ M)
    nlinarith

/-- The amount by which a new true leaf is wider contributes to retained-root
accounting only through the positive logarithmic difference. -/
theorem leafSwitchCharge (before after : ℝ) :
    after - before ≤ max (after-before) 0 ∧ (after ≤ before → max (after-before) 0 = 0) := by
  exact ⟨le_max_left _ _, fun h => max_eq_right (sub_nonpos.mpr h)⟩

/-- Subtracting an affine secant cancels under zero mass and first moment.
It suffices to bound the signed secant gap on each count. -/
theorem activationSecant {ι : Type*} (s : Finset ι) (w x f : ι → ℝ) (a b : ℝ)
    (hm : ∑ i ∈ s, w i = 0) (hx : ∑ i ∈ s, w i*x i = 0)
    (hs : ∀ i ∈ s, w i*(f i-(a+b*x i)) ≤ 0) :
    ∑ i ∈ s, w i*f i ≤ 0 := by
  have decomp (i) : w i*f i = w i*(f i-(a+b*x i)) + a*w i + b*(w i*x i) := by ring
  simp_rw [decomp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm, hx]
  simpa using Finset.sum_nonpos hs

theorem sixSlotSlope :
    let z : ℝ := 496681457/250000000
    let δ : ℝ := 644135173/5000000000
    let g := z/(1+(z^2-1)*δ)
    Real.log 41713 / Real.log g < 6506/223 := by
  dsimp
  set g : ℝ := (496681457/250000000)/(1+((496681457/250000000)^2-1)*(644135173/5000000000))
  have hg : 1 < g := by norm_num [g]
  have hl : (7681 : ℝ)/5334 ≤ g := by norm_num [g]
  have hi : (41713 : ℕ)^223 * 5334^6506 < 7681^6506 := by decide +kernel
  have hr : (41713 : ℝ)^223 * 5334^6506 < 7681^6506 := by exact_mod_cast hi
  have hp : (41713 : ℝ)^223 < ((7681 : ℝ)/5334)^6506 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact hr
  have ha := hp.trans_le (pow_le_pow_left₀ (by positivity) hl 6506)
  have ht := Real.log_lt_log (by positivity : (0 : ℝ) < 41713^223) ha
  rw [Real.log_pow, Real.log_pow] at ht
  apply (div_lt_iff₀ (Real.log_pos hg)).mpr
  norm_num only [Nat.cast_ofNat] at ht
  linarith

theorem fiveSlotSlope :
    let z : ℝ := 1992228767/1000000000
    let δ : ℝ := 382173699/2500000000
    let g := z/(1+(z^2-1)*δ)
    Real.log 16409 / Real.log g < 3543/115 := by
  dsimp
  set g : ℝ := (1992228767/1000000000)/(1+((1992228767/1000000000)^2-1)*(382173699/2500000000))
  have hg : 1 < g := by norm_num [g]
  have hl : (692 : ℝ)/505 ≤ g := by norm_num [g]
  have hi : (16409 : ℕ)^115 * 505^3543 < 692^3543 := by decide +kernel
  have hr : (16409 : ℝ)^115 * 505^3543 < 692^3543 := by exact_mod_cast hi
  have hp : (16409 : ℝ)^115 < ((692 : ℝ)/505)^3543 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact hr
  have ha := hp.trans_le (pow_le_pow_left₀ (by positivity) hl 3543)
  have ht := Real.log_lt_log (by positivity : (0 : ℝ) < 16409^115) ha
  rw [Real.log_pow, Real.log_pow] at ht
  apply (div_lt_iff₀ (Real.log_pos hg)).mpr
  norm_num only [Nat.cast_ofNat] at ht
  linarith

theorem mixedSchedule :
    let q : ℚ := 29174887893/10^9
    let T := max (89/4) (2+4+q+(7+1/10^6))
    q/(6506/223) > 1 ∧ 64*(q/1867192826) ≤ 1/10^6 ∧
      T = 42174888893/10^9 ∧ 43274725275/10^9 - T ≥ 1 ∧ (81/4 : ℚ) < 23 := by
  norm_num

theorem explicitSchedule :
    let q : ℚ := 28227918627/10^9
    let fee : ℚ := 1/10^6
    let head := 2+4+q+8+fee
    let tail := 2+4+q+1+7+fee
    q/(6506/223)+1/(3543/115) > 1 ∧ 64*(q/1806586793) ≤ fee ∧
      64*(1/64000000) ≤ fee ∧ head = tail ∧
      max (89/4) (max head tail) = 42227919627/10^9 ∧
      43274726275/10^9 - max (89/4) (max head tail) ≥ 1 := by
  norm_num

theorem revocationTarget :
    (42174888893/10^9 : ℚ) - 1 = 41174888893/10^9 ∧
    (42227919627/10^9 : ℚ) - 1 = 41227919627/10^9 := by norm_num

#print axioms negativeLengthCharge
#print axioms covolumeFlag
#print axioms retainedCoset
#print axioms uniqueRoundedQuotient
#print axioms strictRowSpan
#print axioms sievePassBudget
#print axioms resolvedAlias
#print axioms leafSwitchCharge
#print axioms activationSecant
#print axioms sixSlotSlope
#print axioms fiveSlotSlope
#print axioms mixedSchedule
#print axioms explicitSchedule
#print axioms revocationTarget

end Stage31Audit
