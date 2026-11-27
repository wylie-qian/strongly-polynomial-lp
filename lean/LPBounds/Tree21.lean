import LPBounds.UpperParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Dormant future-pivot experts and their retained capital. -/

namespace LPBounds
noncomputable section

/-- An inactive expert has zero gain before settlement fees. -/
theorem tree21_dormant_multiplier {c μ : ℝ} (hc : c < 1) :
    (1-c) * (1 + c/(1-c)*μ) = (1-c) + c*μ := by
  field_simp [ne_of_gt (sub_pos.mpr hc)]

/-- With a fee or an active gain, a uniform upper bound on the market
    multiplier still gives a lower bound on the return from the child. -/
theorem tree21_bonus_multiplier {park cap c μ : ℝ} (hm : park ≤ cap)
    (hc : 0 ≤ c) (hμ : 0 ≤ μ) (hk : 0 < cap) :
    park * (1 + c/cap*μ) ≤ park + c*μ := by
  have h := mul_le_mul_of_nonneg_right hm (mul_nonneg (div_nonneg hc hk.le) hμ)
  calc
    _ = park + park*(c/cap*μ) := by ring
    _ ≤ park + cap*(c/cap*μ) := by linarith only [h]
    _ = _ := by field_simp

/-- A normalized regular-child return of at least one third permits one
    rational credit for each future-pivot expert in the child. -/
theorem tree21_dormant_credit {c μ : ℝ} (hc : 0 < c) (h1 : c < 1)
    (hμ : 1/3 ≤ μ) :
    c/(3-2*c) ≤ Real.log (1 + c/(1-c)*μ) := by
  have hd : 0 < 1-c := sub_pos.mpr h1
  have ha : 0 < c/(1-c) := div_pos hc hd
  have hp : 0 < 1 + c/(1-c)*(1/3) := by positivity
  calc
    c/(3-2*c) = 1 - (1+c/(1-c)*(1/3))⁻¹ := by
      have hx : 1+c/(1-c)*(1/3) = (3-2*c)/(3*(1-c)) := by
        field_simp [hd.ne']
        ring
      rw [hx, inv_div]
      apply (div_eq_iff (ne_of_gt (by linarith : 0 < 3-2*c))).2
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt (by linarith : 0 < 3-2*c))]
      ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos hp
    _ ≤ _ := Real.log_le_log hp (by linarith [mul_le_mul_of_nonneg_left hμ ha.le])

/-- Per-probe parked wealth guarantees the floor at every ordinary child. -/
theorem tree21_regular_floor {r loss fee μ : ℝ} (hm : 0 < μ)
    (h₁ : -(r*(loss+fee)) ≤ Real.log μ) (h₂ : r*(loss+fee) ≤ Real.log 3) :
    1/3 ≤ μ := by
  apply (Real.log_le_log_iff (by norm_num) hm).1
  rw [show (1/3:ℝ) = (3:ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith

/-- Enlarging a finite reserve mass to its infinite geometric-series bound
    decreases the centered lower bound, for every permitted probe count. -/
theorem tree21_mass_extension {T m M invest idle credit fee : ℝ}
    (ht : 0 ≤ T) (hm : m ≤ M) (hi : invest + credit ≤ 0)
    (hk : idle ≤ 0) (hh : 0 ≤ credit) (hf : 0 ≤ fee) :
    M*T*invest + (M-1)*idle + (T-1)*credit*(M-1) - M*T*fee ≤
      m*T*invest + (m-1)*idle + (T-1)*credit*(m-1) - m*T*fee := by
  have hcoef : T*(invest+credit-fee)+idle-credit ≤ 0 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (by linarith : invest+credit-fee ≤ 0)]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) hcoef]

/-- A bound at the ordinary branching number also pays at a longer root. -/
theorem tree21_long_root {r T q s offset : ℝ} (hr : 0 < r) (ht : r ≤ T)
    (ho : offset ≤ 0) (hm : r*s ≤ r*q + offset) : T*s ≤ T*q + offset := by
  have hsq : s ≤ q := le_of_mul_le_mul_left (by linarith : r*s ≤ r*q) hr
  nlinarith only [hm, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hsq)]

private theorem tree21_log_bounds :
    Real.log (65536/3 : ℝ) < 99918/10000 ∧
    Real.log (70016/3 : ℝ) < 1005792/100000 ∧
    13/12 < Real.log (3:ℝ) := by
  have h2 := Real.log_div_le_sum_range_add (x := (1/3:ℝ)) (by norm_num) (by norm_num) 7
  have h3 := Real.sum_range_le_log_div (x := (1/2:ℝ)) (by norm_num) (by norm_num) 8
  have hp := Real.abs_log_sub_add_sum_range_le (x := (-35/512:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h2 h3 hp
  have hup := (abs_le.mp hp).2
  rw [show (65536/3:ℝ) = (2:ℝ)^16 / 3 by norm_num,
    show (70016/3:ℝ) = ((547/512:ℝ)*(2:ℝ)^16)/3 by norm_num,
    Real.log_div (by positivity) (by norm_num),
    Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The new four-slot parent charge, in conservative form. The logarithms
    of the two actual bonus multipliers improve these lower bounds. -/
theorem tree21_four_parent_margin :
    let c : ℝ := 3/65536
    let r : ℝ := 21919
    let v : ℝ := 81163/100000
    let M : ℝ := 1 + v/(1-38132/100000)
    let h : ℝ := c/(3-2*c)
    10678580/10^10 + M/2^60 <
      (4446078/10^9)/2 + M*Real.log (1-c) -
      (Real.log (70016/3) + (M-1)*Real.log (65536/3))/r +
      h*(M-1-v) - h*(M-1)/r := by
  have hi := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 65533/65536)
  have h := tree21_log_bounds
  norm_num at hi ⊢
  linarith [h.1, h.2.1]

/-- Floor, positive credits, revised failed-child payment, and root budget. -/
theorem tree21_four_child_margin :
    (21919:ℝ)*(3/65533 + 1/2^60) < Real.log 3 ∧
    (4446078/10^9:ℝ) + (2311874/10^6)/2^60 <
      (10678580/10^10)*21919/311 + Real.log (477/512) ∧
    (2311874/10^6:ℝ) < (10678580/10^10)*2200 := by
  have hm := fourSlot_payments.2.1
  norm_num [FourSlotCandidate.epsilon, FourSlotCandidate.sigma, FourSlotCandidate.eta,
    FourSlotCandidate.branching, FourSlotCandidate.transferBound] at hm ⊢
  exact ⟨by linarith [tree21_log_bounds.2.2], by linarith⟩

set_option exponentiation.threshold 1800 in
/-- Exact exponent comparison using a short integer-power certificate. -/
theorem tree21_four_exponent :
    Real.log 21919 / Real.log (10855000/8369849) < (346/9:ℝ) := by
  have hp : (21919:ℝ)^9 < (10855000/8369849:ℝ)^346 := by norm_num
  have h := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at h
  have hpos : 0 < Real.log (10855000/8369849:ℝ) := Real.log_pos (by norm_num)
  apply (div_lt_iff₀ hpos).2
  linarith

end
end LPBounds
