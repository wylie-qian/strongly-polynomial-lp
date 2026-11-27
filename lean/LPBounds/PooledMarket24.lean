import LPBounds.DyadicRates23
import Mathlib.Tactic

/-! Proportional refunds, one-sided binary rounding and the work at each prefix. -/
namespace LPBounds

/-- Reduce a positive pool, redistribute by contributed capital, and recover
the pool total even if the old contributions were different. -/
theorem pooled24_distribute {I : Type*} (s : Finset I) (stake : I → ℝ)
    (q refund : ℝ) (hq : q ≠ 0) (hs : ∑ i ∈ s, stake i = q) :
    (∑ i ∈ s, stake i * (refund/q)) = refund := by
  rw [← Finset.sum_mul, hs]
  field_simp

/-- The actual group rate uses a fixed binary grid. The lower bound combines
the ideal refund with a slightly larger charge on the parent's parked cash. -/
theorem pooled24_round_refund (c eta gain fee allowance rate paid mesh : ℝ)
    (hc : 0 ≤ c) (hr : rate - paid ≤ mesh)
    (hbudget : c*mesh ≤ (1-c)*eta*(allowance-fee)) :
    (1-c)*(1+eta*(gain-allowance)) + c*rate ≤
      (1-c)*(1+eta*(gain-fee)) + c*paid := by
  have h := mul_le_mul_of_nonneg_left hr hc
  nlinarith only [h, hbudget]

theorem pooled24_grid (scale : ℕ) (hs : 0 < scale) (x : ℝ) :
    (⌊x * scale⌋ : ℝ) / scale ≤ x ∧
    x - (⌊x * scale⌋ : ℝ) / scale < 1 / scale := by
  have h : (0:ℝ) < scale := by exact_mod_cast hs
  constructor
  · exact (div_le_iff₀ h).2 (Int.floor_le _)
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h]
    linarith [Int.lt_floor_add_one (x * scale)]

/-- A coarse positive balance with integer numerator cannot disappear below
the reciprocal of its common denominator. This controls the integer part
of the pooled refund rate even when its actual input is very small. -/
theorem pooled24_rate_width (amount total denominator : ℝ) (hd : 0 < denominator)
    (ha : 1 / denominator ≤ amount) (ht : 0 ≤ total) :
    total / amount ≤ total * denominator := by
  have hp := lt_of_lt_of_le (one_div_pos.mpr hd) ha
  apply (div_le_iff₀ hp).2
  have h := (div_le_iff₀ hd).1 ha
  nlinarith [mul_le_mul_of_nonneg_left h ht]

/-- An observable prefix may stop as soon as either sign has more votes
than the budget of wrong or zero returns. Zero never casts a vote. -/
theorem pooled24_prefix_decision {I : Type*} (seen : Finset I) (price : I → ℤ)
    (h guess : ℤ) (k : ℕ) (hh : h = 1 ∨ h = -1) (hg : guess = 1 ∨ guess = -1)
    (few : (seen.filter fun i => h * price i ≤ 0).card ≤ k)
    (votes : k < (seen.filter fun i => 0 < guess * price i).card) : guess = h := by
  classical
  by_contra hne
  have opp : guess = -h := by rcases hh with h1 | h1 <;> rcases hg with hg1 | hg1 <;> omega
  have inc : (seen.filter fun i => 0 < guess * price i) ⊆
      (seen.filter fun i => h * price i ≤ 0) := by
    intro i hi
    obtain ⟨his, hpos⟩ := Finset.mem_filter.mp hi
    rw [opp, neg_mul] at hpos
    exact Finset.mem_filter.mpr ⟨his, by omega⟩
  exact (not_lt_of_ge (le_trans (Finset.card_le_card inc) few)) votes

/-- These are the older direct-charge tree bounds for 4 and 5 slots. They
do not assume the improved dormant-principal floor across a pooled edge. -/
def pooled24TreeCap : ℕ → ℚ
  | 4 => 38.465
  | 5 => 32.802
  | k => rates23TreeCap k

def pooled24Credit (gs : List DyadicRate23) : ℚ :=
  (gs.map fun g => g.quota / pooled24TreeCap g.slots).sum

def pooled24Queries (gs : List DyadicRate23) : ℚ :=
  4 + (gs.map DyadicRate23.quota).sum

def pooled24Costs (bits : Bool) (cal prior : ℚ) : List DyadicRate23 → ℚ × ℚ
  | [] => (max (89/4) (2+prior+cal), max (81/4) cal)
  | g :: gs =>
    let flow := (g.slots : ℚ) + (if bits then 7 else 3)
    let localCost := max flow (dyadic23Scan g 4)
    let below := pooled24Costs bits cal (prior+g.quota) gs
    (max (2+prior+g.quota+localCost) below.1, max localCost below.2)

def pooled24Mixed : List DyadicRate23 :=
  [⟨7,32768,29.445274⟩, ⟨6,1024,1⟩, ⟨5,128,0.1⟩]

def pooled24Bits : List DyadicRate23 :=
  [⟨7,4096,27.813998⟩, ⟨6,128,1⟩, ⟨5,128,1⟩, ⟨4,128,1⟩]

theorem pooled24_original_calibration :
    1 < pooled24Credit dyadic23Seven ∧ 1 < pooled24Credit dyadic23Tail ∧
    pooled24Queries dyadic23Seven = 34.528231 ∧ pooled24Queries dyadic23Tail = 34.538342 ∧
    pooled24Costs false 13 4 dyadic23Seven = (49.528231,81/4) ∧
    pooled24Costs true 13 4 dyadic23Tail = (49.538342,81/4) := by decide +kernel

theorem pooled24_mixed_schedule :
    1 < pooled24Credit pooled24Mixed ∧ pooled24Queries pooled24Mixed = 34.545274 ∧
    pooled24Costs false 11 4 pooled24Mixed = (47.545274,81/4) := by decide +kernel

theorem pooled24_bit_schedule :
    1 < pooled24Credit pooled24Bits ∧ pooled24Queries pooled24Bits = 34.813998 ∧
    pooled24Costs true 11 4 pooled24Bits = (47.813998,81/4) := by decide +kernel

theorem pooled24_fee_allowances :
    (∀ ce ∈ ([(3/65536,35/512),(42027/2147483648,3915/65536),
      (7654847/2^40,805/16384),(1271635/2^39,637/16384)] : List (ℚ × ℚ)),
      ce.1/2^96 ≤ (1-ce.1)*ce.2/2^61) := by decide +kernel

end LPBounds
