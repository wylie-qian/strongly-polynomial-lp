import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Whole-quantile-tail charging: exact local certificates

This independent module proves the four-slot hit-probability chord, the
algebraic tail-compensation lemma, a finite weighted tail-charge inequality,
all exact rational/logarithmic parameter certificates, and the resulting
strict real exponent bounds.

The finite expert model, the componentwise transfer construction, the
universal admissible-prefix induction on the actual recursive search, the LP
reduction, and the complete algorithmic Big-O theorem remain outside this
module.  The local tail lemmas expose their hypotheses explicitly.  There
are no `sorry`s or new axioms. Earlier delivered modules are unchanged.
-/

namespace LPCompression.SearchImproved

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def delta : ℚ := 2/11
def boost : ℚ := 4
def reserve : ℚ := 4/5
def rho : ℚ := 3/8
def eta : ℚ := 9/128
def invest : ℚ := 1/16384
def branching : ℕ := 20401
def epsilon : ℚ := 4828/1000000
def sigma : ℚ := 1182/1000000
def massBound : ℚ := 57/25
def transferBound : ℚ := 310
def badLogBound : ℚ := 72907/1000000
def offsetBound : ℚ := 97721/10000
def rootCoefficient : ℕ := 2000
def density : ℚ := boost/(1+(boost-1)*delta)
def leafFactor : ℚ := 22/17
def hitProbability : ℚ := 1-(1-delta)^4

theorem parameter_ranges :
    0 < delta ∧ delta < 1/2 ∧ 1 < boost ∧ 0 < reserve ∧
    0 < rho ∧ rho < 1 ∧ 0 < eta ∧ eta < 1 ∧
    0 < invest ∧ invest < 1 := by
  norm_num [delta, boost, reserve, rho, eta, invest]

theorem parameter_identities :
    density = 44/17 ∧
    (2:ℚ)/(1+(boost-1)*delta) = leafFactor ∧
    1+reserve/(1-rho) = massBound ∧
    hitProbability = 8080/14641 := by
  norm_num [density, boost, delta, leafFactor, reserve, rho,
    massBound, hitProbability]

/-- Whole-interval transfer: no narrow-band `delta-gamma` denominator. -/
theorem transfer_components :
    density^4 < transferBound ∧
    density^4/(reserve*delta) < transferBound ∧
    density^5/rho < transferBound := by
  norm_num [density, boost, delta, reserve, rho, transferBound]

/-- Exact polynomial factorization of the four-slot probability chord. -/
theorem hit_chord_factorization (q d : ℝ) :
    d*(1-(1-q)^4)-q*(1-(1-d)^4) =
      d*q*(d-q)*(6-4*(d+q)+d^2+d*q+q^2) := by
  ring

/-- For the adopted delta, the probability of a hit lies above its chord. -/
theorem hit_chord (q : ℝ) (hq0 : 0 ≤ q) (hqd : q ≤ 2/11) :
    (q/(2/11))*(8080/14641) ≤ 1-(1-q)^4 := by
  have hfactor := hit_chord_factorization q (2/11)
  have hbracket : 0 ≤ 6-4*((2/11:ℝ)+q)+(2/11:ℝ)^2+(2/11:ℝ)*q+q^2 := by
    nlinarith [sq_nonneg q]
  have hprod : 0 ≤ (2/11:ℝ)*q*((2/11:ℝ)-q)*
      (6-4*((2/11:ℝ)+q)+(2/11:ℝ)^2+(2/11:ℝ)*q+q^2) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq0)
      (sub_nonneg.mpr hqd)) hbracket
  norm_num at hfactor
  nlinarith

/-- A finite weighted version of charging only a tail of the pivot interval.
The interval construction supplies nonnegative weights `length`, a sum equal
to the tail length, and the charge inequality wherever the weight is positive.
No measure-theory or limiting argument is hidden in this local statement. -/
theorem finite_tail_charge {ι : Type*} (s : Finset ι)
    (length charge : ι → ℝ) (S tailLength : ℝ)
    (hl : ∀ i ∈ s, 0 ≤ length i)
    (hcharge : ∀ i ∈ s, 0 < length i → S ≤ charge i)
    (hsum : ∑ i ∈ s, length i = tailLength) :
    S*tailLength ≤ ∑ i ∈ s, length i*charge i := by
  calc
    S*tailLength = ∑ i ∈ s, length i*S := by
      rw [← hsum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ s, length i*charge i := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hz : length i = 0
      · simp [hz]
      · have hp : 0 < length i := lt_of_le_of_ne (hl i hi) (Ne.symm hz)
        exact mul_le_mul_of_nonneg_left (hcharge i hi hp) (hl i hi)

/-- Finite whole-interval transfer and nonnegative bonuses allow us to retain
only the failed tail. The weights are interval-intersection lengths in the
mathematical construction; that construction itself is not assumed proved
by this abstract finite-sum lemma. -/
theorem finite_tail_parent_bonus {ι : Type*} (s : Finset ι)
    (whole tail charge : ι → ℝ) (S tailLength width C bonus : ℝ)
    (hw : 0 < width) (hC : 0 < C)
    (ht0 : ∀ i ∈ s, 0 ≤ tail i)
    (htw : ∀ i ∈ s, tail i ≤ whole i)
    (hc0 : ∀ i ∈ s, 0 ≤ charge i)
    (hcS : ∀ i ∈ s, 0 < tail i → S ≤ charge i)
    (hsum : ∑ i ∈ s, tail i = tailLength)
    (htransfer : ∑ i ∈ s, whole i*charge i ≤ width*C*bonus) :
    (S/C)*(tailLength/width) ≤ bonus := by
  have htail := finite_tail_charge s tail charge S tailLength ht0 hcS hsum
  have hwhole : (∑ i ∈ s, tail i*charge i) ≤ ∑ i ∈ s, whole i*charge i := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (htw i hi) (hc0 i hi)
  have htotal : S*tailLength ≤ (C*width)*bonus := by
    nlinarith
  have hquot : S*tailLength/(C*width) ≤ bonus :=
    (div_le_iff₀ (mul_pos hC hw)).2 (by nlinarith)
  calc
    (S/C)*(tailLength/width) = S*tailLength/(C*width) := by ring
    _ ≤ bonus := hquot

/-- Once transfer bounds the whole interval, a charged tail pays the precise
shortfall. `S/C >= eps+h` is the same failed-child numerical requirement as
before, but the hit gain is taken at delta rather than at a narrow-band floor. -/
theorem tail_compensation (G eps h S C bonus : ℝ)
    (hH : 0 < eps+h) (_hC : 0 < C)
    (_hGlow : -h ≤ G) (hGhi : G ≤ eps)
    (hpay : eps+h ≤ S/C)
    (hbonus : (S/C)*((eps-G)/(eps+h)) ≤ bonus) :
    eps ≤ G+bonus := by
  have hratio : 0 ≤ (eps-G)/(eps+h) :=
    div_nonneg (sub_nonneg.mpr hGhi) (le_of_lt hH)
  have hmul := mul_le_mul_of_nonneg_right hpay hratio
  have hcancel : (eps+h)*((eps-G)/(eps+h)) = eps-G := by
    field_simp
  rw [hcancel] at hmul
  linarith

/-- The cutoff lies in the closed admissible interval; when G<eps its right
endpoint is strictly below delta. -/
theorem cutoff_range (G eps h d : ℝ)
    (hd : 0 < d) (hH : 0 < eps+h)
    (hGlow : -h ≤ G) (hGhi : G < eps) :
    0 ≤ d*(G+h)/(eps+h) ∧ d*(G+h)/(eps+h) < d := by
  constructor
  · exact div_nonneg (mul_nonneg (le_of_lt hd) (by linarith)) (le_of_lt hH)
  · apply (div_lt_iff₀ hH).2
    nlinarith

/-- All quantiles strictly above the cutoff exceed the observed gain under
the chord lower bound. This supplies the contraposition of child success. -/
theorem tail_chord_strict (G eps h d q : ℝ)
    (hd : 0 < d) (hH : 0 < eps+h)
    (hq : d*(G+h)/(eps+h) < q) :
    G < -h+(eps+h)*q/d := by
  have hcut := (div_lt_iff₀ hH).1 hq
  have hdiv : G+h < (eps+h)*q/d := by
    apply (lt_div_iff₀ hd).2
    nlinarith
  linarith

theorem log_plus_lower : (679506/10000000:ℝ) < Real.log (137/128) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (-9/128:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hlo := (abs_le.mp h).1
  linarith

theorem log_plus_upper : Real.log (137/128) < (679507/10000000:ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (-9/128:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hhi := (abs_le.mp h).2
  linarith

theorem log_minus_lower : -(729068/10000000:ℝ) < Real.log (119/128) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (x := (9/128:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have hlo := (abs_le.mp h).1
  linarith

theorem log_two_upper : Real.log (2:ℝ) < (13863/20000:ℝ) := by
  have h := Real.log_div_le_sum_range_add
    (x := (1/3:ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem actual_gain_bound :
    (4828/1000000:ℝ) <
      (8080/14641:ℝ)*Real.log (137/128) +
      (1-8080/14641:ℝ)*Real.log (119/128) := by
  have hp := log_plus_lower
  have hm := log_minus_lower
  linarith

theorem actual_bad_log_bound :
    -Real.log (119/128:ℝ) < (72907/1000000:ℝ) := by
  have h := log_minus_lower
  linarith

/-- The actual logarithmic gain curve lies above the rational endpoint chord.
This is the strict-tail test used by the new proof, not a floating estimate. -/
theorem actual_gain_chord (q : ℝ) (hq0 : 0 ≤ q) (hqd : q ≤ 2/11) :
    -(72907/1000000:ℝ)+((4828/1000000:ℝ)+(72907/1000000:ℝ))*(q/(2/11)) ≤
      (1-(1-q)^4)*Real.log (137/128)+(1-q)^4*Real.log (119/128) := by
  have ht0 : 0 ≤ q/(2/11:ℝ) := div_nonneg hq0 (by norm_num)
  have ht1 : q/(2/11:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2/11)).2
    nlinarith
  have hp := hit_chord q hq0 hqd
  have hdiff : 0 ≤ Real.log (137/128:ℝ)-Real.log (119/128:ℝ) := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ)<119/128)
      (by norm_num : (119/128:ℝ)<137/128)
    linarith
  have hprob := mul_le_mul_of_nonneg_right hp hdiff
  have hminus : -(72907/1000000:ℝ) ≤ Real.log (119/128:ℝ) := by
    have h := actual_bad_log_bound
    linarith
  have hm := mul_le_mul_of_nonneg_left hminus (sub_nonneg.mpr ht1)
  have he := mul_le_mul_of_nonneg_left (le_of_lt actual_gain_bound) ht0
  nlinarith

theorem actual_investment_loss_bound :
    -Real.log (16383/16384:ℝ) ≤ (1/16383:ℝ) := by
  have h := Real.log_le_sub_one_of_pos
    (x := (16384/16383:ℝ)) (by norm_num)
  rw [show (16384/16383:ℝ) = (16383/16384:ℝ)⁻¹ by norm_num,
    Real.log_inv] at h
  norm_num at h
  exact h

theorem actual_offset_bound :
    Real.log (17536:ℝ) < (97721/10000:ℝ) := by
  have hp := log_plus_upper
  have h2 := log_two_upper
  rw [show (17536:ℝ) = (137/128:ℝ)*(2:ℝ)^14 by norm_num,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
  linarith

theorem failed_child_certificate :
    epsilon < sigma*branching/transferBound-badLogBound := by
  norm_num [epsilon, sigma, branching, transferBound, badLogBound]

theorem failed_parent_certificate :
    sigma < epsilon/2-massBound*invest/(1-invest)-
      massBound*offsetBound/branching := by
  norm_num [sigma, epsilon, massBound, invest, offsetBound, branching]

theorem root_budget_certificate : massBound < sigma*rootCoefficient := by
  norm_num [massBound, sigma, rootCoefficient]

theorem branching_odd : Odd branching := by
  refine ⟨10200, ?_⟩
  norm_num [branching]

theorem root_coefficient_even : Even rootCoefficient := by
  refine ⟨1000, ?_⟩
  norm_num [rootCoefficient]

theorem actual_failed_child_payment :
    (4828/1000000:ℝ) <
      (1182/1000000:ℝ)*20401/310+Real.log (119/128) := by
  have h := actual_bad_log_bound
  linarith

theorem actual_failed_parent_charge :
    (1182/1000000:ℝ) < (4828/1000000:ℝ)/2+
      (57/25:ℝ)*Real.log (16383/16384)-
      (57/25:ℝ)*Real.log 17536/20401 := by
  have hc := actual_investment_loss_bound
  have hb := actual_offset_bound
  linarith

theorem tree_power_certificate : (20401:ℝ)^2 < (22/17:ℝ)^77 := by
  norm_num

theorem tree_exponent_lt :
    Real.log (20401:ℝ)/Real.log (22/17:ℝ) < (77/2:ℝ) := by
  have ha : 0 < Real.log (22/17:ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_lt_log (by positivity : (0:ℝ) < (20401:ℝ)^2)
    tree_power_certificate
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  apply (div_lt_iff₀ ha).2
  linarith

/-- Local exponent substitution into the previously stated b=6 scan ledger. -/
theorem scan_exponent_lt_245 :
    52+5*(Real.log (20401:ℝ)/Real.log (22/17:ℝ)) < 245 := by
  have h := tree_exponent_lt
  linarith

/-- Local exponent substitution into the previously stated b=6 RAM ledger. -/
theorem ram_exponent_lt_237 :
    44+5*(Real.log (20401:ℝ)/Real.log (22/17:ℝ)) < 237 := by
  have h := tree_exponent_lt
  linarith

end
end LPCompression.SearchImproved
