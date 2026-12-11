import LPBounds.Stage39

/-! Separate one activation into two portfolios, pay for the chosen portfolio,
and lower-bound the shared refund on a whole interval of surviving masses.
The occupancy laws, numerical enclosure and LP reduction are external. -/
namespace LPBounds

/-- Splitting a child return pro rata is lossless, even for a zero refund. -/
theorem split43_conserve (p q r : ℝ) (h : 0 < p + q) :
    p * (r / (p+q)) + q * (r / (p+q)) = r := by
  rw [← add_mul]
  field_simp

/-- A portfolio of share w can be priced alone in the combined log payoff.
The other portfolio's nonnegative return is not needed. -/
theorem split43_paid (k w a b : ℝ) (hk : 0 < k) (hw : 0 < w)
    (hu : w ≤ 1) (ha : 0 < a) (hb : 0 ≤ b) :
    Real.log (k*w) + Real.log a ≤ Real.log (1 + k*(w*a + (1-w)*b)) := by
  rw [← Real.log_mul (by positivity) ha.ne']
  apply Real.log_le_log (by positivity)
  nlinarith [mul_nonneg hk.le (mul_nonneg (sub_nonneg.mpr hu) hb)]

/-- Nonnegative normalized bonus for either choice of activation mode. -/
theorem split43_bonus (k w a b : ℝ) (hk : 0 ≤ k) (hw : 0 ≤ w)
    (hu : w ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Real.log (1 + k*(w*a + (1-w)*b)) := by
  apply Real.log_nonneg
  have : 0 ≤ 1-w := sub_nonneg.mpr hu
  exact le_add_of_nonneg_right (by positivity)

/-- The reserve parameter a can lie on either side of the bin ceiling y. -/
theorem split43_bin (x y a C active future incoming promise : ℝ)
    (hxy : x ≤ y) (hy : y ≤ 1) (ha : a < 1) (hf : 0 ≤ future)
    (hact : 0 ≤ active) (hp : 0 ≤ promise) (hb : promise ≤ active + future)
    (hpay : (1-x)*active + (1-a)*future ≤ (1-a)*(C*incoming)) :
    min 1 ((1-y)/(1-a)) * promise ≤ C*incoming := by
  have he := band39_transfer x a C active future incoming promise
    (hxy.trans hy) ha hf hact hb hpay
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_right _ hp
  exact min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- The left-endpoint table is nonincreasing. At a jump even the entire
incoming interval covers interpolation to the lower value at the jump. -/
theorem split43_jump (u v w R l r hit g target : ℝ)
    (hlo : 0 ≤ w) (hhi : w ≤ 1) (hvu : v ≤ u) (hu : u ≤ R)
    (hh : (1-w)*l+w*r ≤ hit) (hg : 0 ≤ g)
    (hl : target ≤ g*l+u) (hr : target ≤ g*r+v) : target ≤ g*hit+R := by
  apply band39_interpolate w l r u v g hit R target hlo hhi hg hh _ hl hr
  nlinarith [mul_le_mul_of_nonneg_left hvu hlo]

theorem split43_credit :
    (1 : ℚ) < (27956817268 / 10^9) / (28896615575 / 10^9) +
      1 / (30747677812 / 10^9) := by norm_num

theorem split43_clocks :
    let q : ℚ := 27956817268 / 10^9
    let slack : ℚ := 1 / 10^6
    let total := fun c : ℚ => max (89/4) (max (6+q+c+slack) (6+q+1+(c-1)+slack))
    6+q+1 = 34956817268/10^9 ∧
    total 7 = 40956818268/10^9 ∧ total 8 = 41956818268/10^9 ∧
    total 7 < 41 ∧ total 8 < 42 := by
  norm_num [max_def]

end LPBounds
