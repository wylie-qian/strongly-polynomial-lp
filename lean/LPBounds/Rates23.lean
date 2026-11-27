import LPBounds.BlockParameters21

/-!
# Six- and seven-slot charge certificates

All local growth, transfer, fee and branching inequalities use rational
endpoints for Mathlib's natural logarithm bounds.
-/

namespace LPBounds
noncomputable section

private abbrev rates23LogInterval (arg lower upper : ℝ) : Prop :=
  lower < Real.log arg ∧ Real.log arg < upper

/-- Enclose the normalized logarithm with the atanh series. -/
local macro "rates23_unit_log " x:term "," n:num : tactic => `(tactic|
  (have lo := Real.sum_range_le_log_div (x := $x) (by norm_num) (by norm_num) $n
   have hi := Real.log_div_le_sum_range_add (x := $x) (by norm_num) (by norm_num) $n
   norm_num [Finset.sum_range_succ] at lo hi
   constructor <;> linarith))

private theorem rates23_logTwo :
    (693147180557 : ℝ)/10^12 < Real.log 2 ∧ Real.log 2 < 693147180563/10^12 := by
  rates23_unit_log (1/3 : ℝ), 14

def block23_six : BlockParameters21 where
  slots := 6
  branching := 143635
  rootCoefficient := 3956
  delta := 319 / 2500
  boostRoot := 429 / 200
  eta := 805 / 16384
  invest := 7654847 / 1099511627776
  reserve := 17327 / 10000
  rho := 697 / 1000
  transferCap := 443963 / 100
  epsilon := 46083399 / 10000000000
  sigma := 169969227 / 100000000000

/-- All scalar and parity assumptions and the exact dyadic choices. -/
theorem block23_six_parameters :
    block23_six.domains ∧ block23_six.eta = 805/(2:ℝ)^14 ∧
      block23_six.invest = 7654847/(2:ℝ)^40 := by
  norm_num [BlockParameters21.domains, block23_six]
  exact ⟨⟨71817, rfl⟩, ⟨1978, rfl⟩⟩

/-- Exact quantile hit probability, reserve mass and boost factors, with
    a common strict cap for the three density transfers. -/
theorem block23_six_transfers :
    Real.sqrt block23_six.boost = block23_six.boostRoot ∧
    block23_six.hit = 136510463119972860919 / 244140625000000000000 ∧
    block23_six.mass = 20357 / 3030 ∧
    block23_six.density = 153367500 / 48649693 ∧
    block23_six.leaf = 71500000 / 48649693 ∧
    1 < block23_six.leaf ∧ block23_six.transfers := by
  refine ⟨Real.sqrt_sq (by norm_num [block23_six]), ?_⟩
  norm_num [BlockParameters21.hit, BlockParameters21.mass, BlockParameters21.density,
    BlockParameters21.leaf, BlockParameters21.normalizer, BlockParameters21.boost,
    BlockParameters21.transfers, block23_six]

private theorem block23_six_logPlus :
    rates23LogInterval (17189 / 16384) (0.047964395486) (0.047964395491) := by
  rates23_unit_log (805 / 33573 : ℝ), 4

private theorem block23_six_logMinus :
    rates23LogInterval (15579 / 16384) (-0.050381395329) (-0.050381395324) := by
  have h : rates23LogInterval (16384 / 15579) (0.050381395324) (0.050381395329) := by
    rates23_unit_log (805 / 31963 : ℝ), 4
  unfold rates23LogInterval
  rw [show (15579 / 16384 : ℝ) = (16384 / 15579 : ℝ)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [h.1, h.2]

private theorem block23_six_logInvest :
    rates23LogInterval (1099503972929 / 1099511627776) (-0.00000696207) (-0.000006962065) := by
  have h : rates23LogInterval (1099511627776 / 1099503972929) (0.000006962065) (0.00000696207) := by
    rates23_unit_log (7654847 / 2199015600705 : ℝ), 1
  unfold rates23LogInterval
  rw [show (1099503972929 / 1099511627776 : ℝ) = (1099511627776 / 1099503972929 : ℝ)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [h.1, h.2]

private theorem block23_six_logOffset :
    rates23LogInterval (1153534263296 / 7654847) (11.92300201787) (11.92300201802) := by
  have h : rates23LogInterval (8800768 / 7654847) (0.139499948428) (0.139499948433) := by
    rates23_unit_log (1145921 / 16455615 : ℝ), 6
  unfold rates23LogInterval
  rw [show (1153534263296 / 7654847 : ℝ) = (8800768 / 7654847 : ℝ) * (2:ℝ)^17 by norm_num,
    Real.log_mul (by norm_num : (8800768 / 7654847 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, rates23_logTwo.1, rates23_logTwo.2]

private theorem block23_six_logLeaf :
    rates23LogInterval (71500000 / 48649693) (0.385051951466) (0.385051951471) := by
  rates23_unit_log (22850307 / 120149693 : ℝ), 9

private theorem block23_six_logBranch :
    rates23LogInterval (143635) (11.87503063841) (11.87503063856) := by
  have h : rates23LogInterval (143635 / 131072) (0.091528568967) (0.091528568972) := by
    rates23_unit_log (12563 / 274707 : ℝ), 5
  unfold rates23LogInterval
  rw [show (143635 : ℝ) = (143635 / 131072 : ℝ) * (2:ℝ)^17 by norm_num,
    Real.log_mul (by norm_num : (143635 / 131072 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, rates23_logTwo.1, rates23_logTwo.2]

/-- All child, parent and root inequalities, including a fee up to 2⁻⁶⁰. -/
theorem block23_six_margins {fee : ℝ} (hf : fee ≤ 1/(2:ℝ)^60) :
    block23_six.margins fee := by
  have hp := block23_six_logPlus.1
  have hm := block23_six_logMinus.1
  have hi := block23_six_logInvest.1
  have ho := block23_six_logOffset.2
  norm_num [BlockParameters21.margins, BlockParameters21.mass,
    BlockParameters21.hit, block23_six] at hf ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The actual tree exponent is strictly enclosed using both logarithms. -/
theorem block23_six_tree_exponent :
    (30.84007 : ℝ) < block23_six.exponent ∧ block23_six.exponent < 30.84008 := by
  have hleaf := block23_six_logLeaf
  have hbranch := block23_six_logBranch
  have hpos : 0 < Real.log (71500000 / 48649693 : ℝ) := Real.log_pos (by norm_num)
  rw [BlockParameters21.exponent, block23_six_transfers.2.2.2.2.1]
  change _ < Real.log 143635 / _ ∧ Real.log 143635 / _ < _
  constructor
  · apply (lt_div_iff₀ hpos).2
    linarith [hleaf.2, hbranch.1]
  · apply (div_lt_iff₀ hpos).2
    linarith [hleaf.1, hbranch.2]

def block23_seven : BlockParameters21 where
  slots := 7
  branching := 432321
  rootCoefficient := 6868
  delta := 279 / 2500
  boostRoot := 2143 / 1000
  eta := 637 / 16384
  invest := 1271635 / 549755813888
  reserve := 21761 / 10000
  rho := 7961 / 10000
  transferCap := 83764 / 5
  epsilon := 41622367 / 10000000000
  sigma := 170034487 / 100000000000

/-- All scalar and parity assumptions and the exact dyadic choices. -/
theorem block23_seven_parameters :
    block23_seven.domains ∧ block23_seven.eta = 637/(2:ℝ)^14 ∧
      block23_seven.invest = 1271635/(2:ℝ)^39 := by
  norm_num [BlockParameters21.domains, block23_seven]
  exact ⟨⟨216160, rfl⟩, ⟨3434, rfl⟩⟩

/-- Exact quantile hit probability, reserve mass and boost factors, with
    a common strict cap for the three density transfers. -/
theorem block23_seven_transfers :
    Real.sqrt block23_seven.boost = block23_seven.boostRoot ∧
    block23_seven.hit = 343763984000014295008059 / 610351562500000000000000 ∧
    block23_seven.mass = 23800 / 2039 ∧
    block23_seven.density = 11481122500 / 3502293271 ∧
    block23_seven.leaf = 5357500000 / 3502293271 ∧
    1 < block23_seven.leaf ∧ block23_seven.transfers := by
  refine ⟨Real.sqrt_sq (by norm_num [block23_seven]), ?_⟩
  norm_num [BlockParameters21.hit, BlockParameters21.mass, BlockParameters21.density,
    BlockParameters21.leaf, BlockParameters21.normalizer, BlockParameters21.boost,
    BlockParameters21.transfers, block23_seven]

private theorem block23_seven_logPlus :
    rates23LogInterval (17021 / 16384) (0.038142626966) (0.038142626971) := by
  rates23_unit_log (637 / 33405 : ℝ), 4

private theorem block23_seven_logMinus :
    rates23LogInterval (15747 / 16384) (-0.039655377921) (-0.039655377916) := by
  have h : rates23LogInterval (16384 / 15747) (0.039655377916) (0.039655377921) := by
    rates23_unit_log (637 / 32131 : ℝ), 4
  unfold rates23LogInterval
  rw [show (15747 / 16384 : ℝ) = (16384 / 15747 : ℝ)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [h.1, h.2]

private theorem block23_seven_logInvest :
    rates23LogInterval (549754542253 / 549755813888) (-0.000002313096) (-0.000002313091) := by
  have h : rates23LogInterval (549755813888 / 549754542253) (0.000002313091) (0.000002313096) := by
    rates23_unit_log (1271635 / 1099510356141 : ℝ), 1
  unfold rates23LogInterval
  rw [show (549754542253 / 549755813888 : ℝ) = (549755813888 / 549754542253 : ℝ)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [h.1, h.2]

private theorem block23_seven_logOffset :
    rates23LogInterval (571129987072 / 1271635) (13.01506863671) (13.01506863686) := by
  have h : rates23LogInterval (2178688 / 1271635) (0.538419386706) (0.538419386711) := by
    rates23_unit_log (907053 / 3450323 : ℝ), 11
  unfold rates23LogInterval
  rw [show (571129987072 / 1271635 : ℝ) = (2178688 / 1271635 : ℝ) * (2:ℝ)^18 by norm_num,
    Real.log_mul (by norm_num : (2178688 / 1271635 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, rates23_logTwo.1, rates23_logTwo.2]

private theorem block23_seven_logLeaf :
    rates23LogInterval (5357500000 / 3502293271) (0.425079474145) (0.42507947415) := by
  rates23_unit_log (1855206729 / 8859793271 : ℝ), 10

private theorem block23_seven_logBranch :
    rates23LogInterval (432321) (12.97692364678) (12.97692364693) := by
  have h : rates23LogInterval (432321 / 262144) (0.500274396771) (0.500274396776) := by
    rates23_unit_log (170177 / 694465 : ℝ), 11
  unfold rates23LogInterval
  rw [show (432321 : ℝ) = (432321 / 262144 : ℝ) * (2:ℝ)^18 by norm_num,
    Real.log_mul (by norm_num : (432321 / 262144 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, rates23_logTwo.1, rates23_logTwo.2]

/-- All child, parent and root inequalities, including a fee up to 2⁻⁶⁰. -/
theorem block23_seven_margins {fee : ℝ} (hf : fee ≤ 1/(2:ℝ)^60) :
    block23_seven.margins fee := by
  have hp := block23_seven_logPlus.1
  have hm := block23_seven_logMinus.1
  have hi := block23_seven_logInvest.1
  have ho := block23_seven_logOffset.2
  norm_num [BlockParameters21.margins, BlockParameters21.mass,
    BlockParameters21.hit, block23_seven] at hf ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The actual tree exponent is strictly enclosed using both logarithms. -/
theorem block23_seven_tree_exponent :
    (30.52822 : ℝ) < block23_seven.exponent ∧ block23_seven.exponent < 30.52823 := by
  have hleaf := block23_seven_logLeaf
  have hbranch := block23_seven_logBranch
  have hpos : 0 < Real.log (5357500000 / 3502293271 : ℝ) := Real.log_pos (by norm_num)
  rw [BlockParameters21.exponent, block23_seven_transfers.2.2.2.2.1]
  change _ < Real.log 432321 / _ ∧ Real.log 432321 / _ < _
  constructor
  · apply (lt_div_iff₀ hpos).2
    linarith [hleaf.2, hbranch.1]
  · apply (div_lt_iff₀ hpos).2
    linarith [hleaf.1, hbranch.2]


/-- Tree exponent bounds used by the fixed-budget schedules. The first three
use the dormant principal credit, the last two use the direct local charges. -/
def rates23TreeCap : ℕ → ℚ
  | 3 => 54.993
  | 4 => 38.445
  | 5 => 32.782
  | 6 => 30.84008
  | 7 => 30.52823
  | _ => 0

private def rates23Mask : ℕ → ℚ
  | 3 => 0.22
  | 4 => 0.28
  | 5 => 0.32
  | 6 => 0.36
  | 7 => 0.38
  | _ => 0

/-- Power comparisons justify the binary-mask simulation in every nonterminal block. -/
theorem rates23_mask_powers :
    (2:ℕ)^(3*50) < 15059^11 ∧ (2:ℕ)^(4*25) < 21919^7 ∧
    (2:ℕ)^(5*25) < 50761^8 ∧ (2:ℕ)^(6*25) < 143635^9 ∧
    (2:ℕ)^(7*50) < 432321^19 := by decide +kernel

def rates23Credit (rows : List (ℕ × ℕ)) : ℚ :=
  (rows.map fun (k,q) => ((q:ℚ)/1000-4)/rates23TreeCap k).sum

def rates23Count (rows : List (ℕ × ℕ)) : ℚ := ((rows.map Prod.snd).sum:ℚ)/1000

/-- The two components charge all epochs and the worst individual physical query. -/
def rates23Costs (bits : Bool) (prior : ℚ) : List (ℕ × ℕ) → ℚ × ℚ
  | [] => (max (89/4) (15+prior), 81/4)
  | (k,q) :: rest =>
    let x := (q:ℚ)/1000
    let ordinary := x-4
    let arity := (k:ℚ)
    let index := if bits then
      max ((arity-1)*ordinary+4/(((k+1)/2:ℕ):ℚ)) (4+(k/2:ℕ)*ordinary)
      else (arity-1)*ordinary
    let frame := arity+1+index
    let price := arity+7
    let masks := if rest.isEmpty then 0 else rates23Mask k
    let other := rates23Costs bits (prior+x) rest
    (max (2+prior+x+max frame price) other.1,
     max (max price (frame+masks*ordinary-rates23Count rest)) other.2)

private def rates23Witness (bits : Bool) (rows : List (ℕ × ℕ))
    (queries total peak : ℚ) : Prop :=
  1 < rates23Credit rows ∧ rates23Count rows = queries ∧
  rates23Costs bits 0 rows = (total,peak) ∧ peak ≤ 23

private instance (bits : Bool) (rows : List (ℕ × ℕ)) (q t p : ℚ) :
    Decidable (rates23Witness bits rows q t p) := by unfold rates23Witness; infer_instance

theorem rates23_mixed_joint :
    rates23Witness false [(5,15529),(5,12424),(5,9939),(4,9189),(4,6892)]
      (53973/1000) (69649/1000) (81/4) := by decide +kernel

theorem rates23_mixed_fewer_calls :
    rates23Witness false [(5,16000),(5,12990),(4,12370),(4,9490)]
      (1017/20) (1858/25) (2299/100) := by decide +kernel

theorem rates23_mixed_intermediate :
    rates23Witness false [(6,13900),(6,11580),(5,10980),(6,7820),(5,7220)]
      (103/2) (362/5) (2808/125) := by decide +kernel

theorem rates23_bits_joint :
    rates23Witness true [(5,15592),(5,12473),(5,9979),(4,9062),(3,8063)]
      (55169/1000) (14259/200) (81/4) := by decide +kernel

theorem rates23_bits_fewer_calls :
    rates23Witness true [(6,13700),(6,11550),(6,9730),(6,8200),(5,7900)]
      (1277/25) (5701/75) (34457/1500) := by decide +kernel

theorem rates23_bits_intermediate :
    rates23Witness true [(5,15603),(5,12482),(5,9986),(4,9069),(4,6802)]
      (26971/500) (42809/600) (81/4) := by decide +kernel

theorem rates23_bits_low_work :
    rates23Witness true [(6,13401),(6,11167),(5,10566),(5,8453),(5,6737),(5,5416)]
      (2787/50) (3537/50) (81/4) := by decide +kernel

end
end LPBounds
