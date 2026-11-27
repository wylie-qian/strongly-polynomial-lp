import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-slot BlockSearch parameters

The product of the slot miss probabilities controls the quantile hit. The
full boost controls density transfer, while its square root controls leaf
growth. Every logarithm bound below follows from a finite rational sum and
Mathlib's analytic remainder estimate.
-/

namespace LPBounds
noncomputable section

structure BlockParameters21 where
  slots : ℕ
  branching : ℕ
  rootCoefficient : ℕ
  delta : ℝ
  boostRoot : ℝ
  eta : ℝ
  invest : ℝ
  reserve : ℝ
  rho : ℝ
  transferCap : ℝ
  epsilon : ℝ
  sigma : ℝ

namespace BlockParameters21

def boost (p : BlockParameters21) : ℝ := p.boostRoot^2
def normalizer (p : BlockParameters21) : ℝ := 1 + (p.boost-1)*p.delta
def leaf (p : BlockParameters21) : ℝ := p.boostRoot / p.normalizer
def density (p : BlockParameters21) : ℝ := p.boost / p.normalizer
def mass (p : BlockParameters21) : ℝ := 1 + p.reserve / (1-p.rho)
def hit (p : BlockParameters21) : ℝ := 1 - (1-p.delta)^p.slots
def exponent (p : BlockParameters21) : ℝ := Real.log p.branching / Real.log p.leaf

/-- Domains, the settlement step size, the offset condition and the two parities. -/
def domains (p : BlockParameters21) : Prop :=
  0 < p.delta ∧ p.delta < 1/2 ∧ 1 < p.boostRoot ∧
  0 < p.reserve ∧ 0 < p.rho ∧ p.rho < 1 ∧
  0 < p.eta ∧ p.eta < 1/8 ∧ 0 < p.invest ∧ p.invest < 1 ∧
  2*p.invest ≤ 1+p.eta ∧ 0 < p.epsilon ∧ 0 < p.sigma ∧
  Odd p.branching ∧ Even p.rootCoefficient

/-- Dominate each of the three transfers used by a parent calculation. -/
def transfers (p : BlockParameters21) : Prop :=
  p.density^p.slots < p.transferCap ∧
  p.density^p.slots / (p.delta*p.reserve) < p.transferCap ∧
  p.density^(p.slots+1) / p.rho < p.transferCap

/-- Charge the same possible settlement loss on all analysis mass. -/
def margins (p : BlockParameters21) (fee : ℝ) : Prop :=
  p.epsilon + p.mass*fee <
    p.hit*Real.log (1+p.eta) + (1-p.hit)*Real.log (1-p.eta) ∧
  p.epsilon + p.mass*fee <
    p.sigma*p.branching/p.transferCap + Real.log (1-p.eta) ∧
  p.sigma + p.mass*fee < p.epsilon/2 + p.mass*Real.log (1-p.invest) -
    p.mass*Real.log ((1+p.eta)/p.invest)/p.branching ∧
  p.mass < p.sigma*p.rootCoefficient

end BlockParameters21

/-- When the no-hit probability factors over slots, upper bounds on each
conditional miss probability give the advertised quantile hit bound. -/
theorem block21_quantile_hit {I : Type*} (s : Finset I) (miss : I → ℝ)
    {δ : ℝ} (hm : ∀ i ∈ s, 0 ≤ miss i) (hq : ∀ i ∈ s, miss i ≤ 1-δ) :
    1 - (1-δ)^s.card ≤ 1 - ∏ i ∈ s, miss i := by
  apply sub_le_sub_left
  calc
    _ ≤ ∏ _i ∈ s, (1-δ) := Finset.prod_le_prod₀ hm hq
    _ = _ := by simp

private theorem block21_hit_geom (q : ℝ) (k : ℕ) :
    q * (∑ j ∈ Finset.range k, (1-q)^j) = 1 - (1-q)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- For every slot count, the probability of at least one hit dominates
its chord throughout the top quantile, including both endpoints. -/
theorem block21_quantile_chord {q δ : ℝ} (hq : 0 ≤ q) (hqd : q ≤ δ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (k : ℕ) :
    (q/δ) * (1 - (1-δ)^k) ≤ 1 - (1-q)^k := by
  have hsum : (∑ j ∈ Finset.range k, (1-δ)^j) ≤ ∑ j ∈ Finset.range k, (1-q)^j :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (sub_nonneg.mpr hδ₁) (by linarith) j
  rw [← block21_hit_geom δ, ← block21_hit_geom q, ← mul_assoc, div_mul_cancel₀ _ hδ.ne']
  exact mul_le_mul_of_nonneg_left hsum hq

private theorem block21_mix_strict {e a b t : ℝ} (ha : e < a) (hb : e < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : e < t*a + (1-t)*b := by
  have hm := lt_min ha hb
  have hu := mul_le_mul_of_nonneg_left (min_le_left a b) ht
  have hv := mul_le_mul_of_nonneg_left (min_le_right a b) (sub_nonneg.mpr ht')
  nlinarith only [hm, hu, hv]

private theorem block21_income_mono (p : BlockParameters21) {q h : ℝ}
    (hd : p.domains) (hq : 0 ≤ q) (hqδ : q ≤ p.delta)
    (hh : 1 - (1-q)^p.slots ≤ h) :
    Real.log (1-p.eta) + (q/p.delta)*p.hit*(Real.log (1+p.eta) - Real.log (1-p.eta))
      ≤ h*Real.log (1+p.eta) + (1-h)*Real.log (1-p.eta) := by
  obtain ⟨hδ, hδhalf, _, _, _, _, hη, hηmax, _⟩ := hd
  have hhit : (q/p.delta)*p.hit ≤ h :=
    (block21_quantile_chord hq hqδ hδ (by linarith) p.slots).trans hh
  have hlog : Real.log (1-p.eta) ≤ Real.log (1+p.eta) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmon := mul_le_mul_of_nonneg_right hhit (sub_nonneg.mpr hlog)
  nlinarith only [hmon]

/-- Per-quantile income at every successful pivot interval endpoint. -/
theorem block21_quantile_income (p : BlockParameters21) {fee q h : ℝ}
    (hd : p.domains) (hm : p.margins fee) (hq : 0 ≤ q) (hqδ : q ≤ p.delta)
    (hh : 1 - (1-q)^p.slots ≤ h) :
    Real.log (1-p.eta) + (p.epsilon + p.mass*fee - Real.log (1-p.eta))*(q/p.delta)
      ≤ h*Real.log (1+p.eta) + (1-h)*Real.log (1-p.eta) := by
  have hinc := block21_income_mono p hd hq hqδ hh
  have ht := div_nonneg hq hd.1.le
  have hend := mul_le_mul_of_nonneg_left hm.1.le ht
  nlinarith only [hinc, hend]

/-- A heavy probe with a successful quantile interval of width q earns the
full per-probe payment after the fee. The remaining fraction of pivots gives
the failed-child bonus. Both extremes and atoms at the cutoff are allowed. -/
theorem block21_whole_quantile_payment (p : BlockParameters21) {fee q h : ℝ}
    (hd : p.domains) (hm : p.margins fee) (hq : 0 ≤ q) (hqδ : q ≤ p.delta)
    (hh : 1 - (1-q)^p.slots ≤ h) :
    p.epsilon + p.mass*fee < h*Real.log (1+p.eta) + (1-h)*Real.log (1-p.eta) +
      (1-q/p.delta)*(p.sigma*p.branching/p.transferCap) := by
  have ht : 0 ≤ q/p.delta := div_nonneg hq hd.1.le
  have ht' : q/p.delta ≤ 1 := (div_le_one hd.1).2 hqδ
  have hmon := block21_income_mono p hd hq hqδ hh
  have hmix := block21_mix_strict hm.1 hm.2.1 ht ht'
  nlinarith only [hmix, hmon]

private abbrev block21LogInterval (arg lower upper : ℝ) : Prop :=
  lower < Real.log arg ∧ Real.log arg < upper

/-- Enclose the normalized logarithm with the atanh series. -/
local macro "block_unit_log " x:term "," n:num : tactic => `(tactic|
  (have lo := Real.sum_range_le_log_div (x := $x) (by norm_num) (by norm_num) $n
   have hi := Real.log_div_le_sum_range_add (x := $x) (by norm_num) (by norm_num) $n
   norm_num [Finset.sum_range_succ] at lo hi
   constructor <;> linarith))

private theorem block21_logTwo :
    (693147180557 : ℝ)/10^12 < Real.log 2 ∧ Real.log 2 < 693147180563/10^12 := by
  block_unit_log (1/3 : ℝ), 14

def block21_three : BlockParameters21 where
  slots := 3
  branching := 15133
  rootCoefficient := 3198
  delta := 22821 / 100000
  boostRoot := 90177 / 50000
  eta := 4309 / 65536
  invest := 70949 / 1073741824
  reserve := 266 / 625
  rho := 2087 / 10000
  transferCap := 102083 / 1000
  epsilon := 3137693 / 1000000000
  sigma := 4813123 / 10000000000

/-- All scalar and parity assumptions and the exact dyadic choices. -/
theorem block21_three_parameters :
    block21_three.domains ∧ block21_three.eta = 4309/(2:ℝ)^16 ∧
      block21_three.invest = 70949/(2:ℝ)^30 := by
  norm_num [BlockParameters21.domains, block21_three]
  exact ⟨⟨7566, rfl⟩, ⟨1599, rfl⟩⟩

/-- Exact quantile hit probability, reserve mass and boost factors, with
    a common strict cap for the three density transfers. -/
theorem block21_three_transfers :
    Real.sqrt block21_three.boost = block21_three.boostRoot ∧
    block21_three.hit = 540275719793661 / 1000000000000000 ∧
    block21_three.mass = 12169 / 7913 ∧
    block21_three.density = 813189132900000 / 378525392019109 ∧
    block21_three.leaf = 450885000000000 / 378525392019109 ∧
    1 < block21_three.leaf ∧ block21_three.transfers := by
  refine ⟨Real.sqrt_sq (by norm_num [block21_three]), ?_⟩
  norm_num [BlockParameters21.hit, BlockParameters21.mass, BlockParameters21.density,
    BlockParameters21.leaf, BlockParameters21.normalizer, BlockParameters21.boost,
    BlockParameters21.transfers, block21_three]

private theorem block21_three_logPlus :
    block21LogInterval (69845 / 65536) (0.0636788912) (0.063678891205) := by
  block_unit_log (4309 / 135381 : ℝ), 4

private theorem block21_three_logMinus :
    block21LogInterval (61227 / 65536) (-0.06801134128) (-0.068011341275) := by
  have h : block21LogInterval (65536 / 61227) (0.068011341275) (0.06801134128) := by
    block_unit_log (4309 / 126763 : ℝ), 5
  unfold block21LogInterval
  rw [show (61227 / 65536 : ℝ) = (65536 / 61227 : ℝ)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [h.1, h.2]

private theorem block21_three_logInvest :
    block21LogInterval (1073670875 / 1073741824) (-0.000066078591) (-0.000066078586) := by
  have h : block21LogInterval (1073741824 / 1073670875) (0.000066078586) (0.000066078591) := by
    block_unit_log (70949 / 2147412699 : ℝ), 1
  unfold block21LogInterval
  rw [show (1073670875 / 1073741824 : ℝ) = (1073741824 / 1073670875 : ℝ)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [h.1, h.2]

private theorem block21_three_logOffset :
    block21LogInterval (1144340480 / 70949) (9.68837771987) (9.68837772002) := by
  have h : block21LogInterval (139690 / 70949) (0.677464372663) (0.677464372668) := by
    block_unit_log (68741 / 210639 : ℝ), 14
  unfold block21LogInterval
  rw [show (1144340480 / 70949 : ℝ) = (139690 / 70949 : ℝ) * (2:ℝ)^13 by norm_num,
    Real.log_mul (by norm_num : (139690 / 70949 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, block21_logTwo.1, block21_logTwo.2]

private theorem block21_three_logLeaf :
    block21LogInterval (450885000000000 / 378525392019109) (0.174929161528) (0.174929161533) := by
  block_unit_log (72359607980891 / 829410392019109 : ℝ), 6

private theorem block21_three_logBranch :
    block21LogInterval (15133) (9.62463306861) (9.62463306876) := by
  have h : block21LogInterval (15133 / 8192) (0.613719721405) (0.61371972141) := by
    block_unit_log (6941 / 23325 : ℝ), 13
  unfold block21LogInterval
  rw [show (15133 : ℝ) = (15133 / 8192 : ℝ) * (2:ℝ)^13 by norm_num,
    Real.log_mul (by norm_num : (15133 / 8192 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, block21_logTwo.1, block21_logTwo.2]

/-- All child, parent and root inequalities, including a fee up to 2⁻⁶⁰. -/
theorem block21_three_margins {fee : ℝ} (hf : fee ≤ 1/(2:ℝ)^60) :
    block21_three.margins fee := by
  have hp := block21_three_logPlus.1
  have hm := block21_three_logMinus.1
  have hi := block21_three_logInvest.1
  have ho := block21_three_logOffset.2
  norm_num [BlockParameters21.margins, BlockParameters21.mass,
    BlockParameters21.hit, block21_three] at hf ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The actual tree exponent is strictly enclosed using both logarithms. -/
theorem block21_three_tree_exponent :
    (55.0201749 : ℝ) < block21_three.exponent ∧ block21_three.exponent < 55.020175 := by
  have hleaf := block21_three_logLeaf
  have hbranch := block21_three_logBranch
  have hpos : 0 < Real.log (450885000000000 / 378525392019109 : ℝ) := Real.log_pos (by norm_num)
  rw [BlockParameters21.exponent, block21_three_transfers.2.2.2.2.1]
  change _ < Real.log 15133 / _ ∧ Real.log 15133 / _ < _
  constructor
  · apply (lt_div_iff₀ hpos).2
    linarith [hleaf.2, hbranch.1]
  · apply (div_lt_iff₀ hpos).2
    linarith [hleaf.1, hbranch.2]

def block21_five : BlockParameters21 where
  slots := 5
  branching := 51097
  rootCoefficient := 2580
  delta := 3737 / 25000
  boostRoot := 42173 / 20000
  eta := 3915 / 65536
  invest := 42027 / 2147483648
  reserve := 6333 / 5000
  rho := 1389 / 2500
  transferCap := 574773 / 500
  epsilon := 4783837 / 1000000000
  sigma := 233491 / 156250000

/-- All scalar and parity assumptions and the exact dyadic choices. -/
theorem block21_five_parameters :
    block21_five.domains ∧ block21_five.eta = 3915/(2:ℝ)^16 ∧
      block21_five.invest = 42027/(2:ℝ)^31 := by
  norm_num [BlockParameters21.domains, block21_five]
  exact ⟨⟨25548, rfl⟩, ⟨1290, rfl⟩⟩

/-- Exact quantile hit probability, reserve mass and boost factors, with
    a common strict cap for the three density transfers. -/
theorem block21_five_transfers :
    Real.sqrt block21_five.boost = block21_five.boostRoot ∧
    block21_five.hit = 5419295016013636897457 / 9765625000000000000000 ∧
    block21_five.mass = 8555 / 2222 ∧
    block21_five.density = 44464048225000 / 15151685928673 ∧
    block21_five.leaf = 21086500000000 / 15151685928673 ∧
    1 < block21_five.leaf ∧ block21_five.transfers := by
  refine ⟨Real.sqrt_sq (by norm_num [block21_five]), ?_⟩
  norm_num [BlockParameters21.hit, BlockParameters21.mass, BlockParameters21.density,
    BlockParameters21.leaf, BlockParameters21.normalizer, BlockParameters21.boost,
    BlockParameters21.transfers, block21_five]

private theorem block21_five_logPlus :
    block21LogInterval (69451 / 65536) (0.058021857965) (0.05802185797) := by
  block_unit_log (3915 / 134987 : ℝ), 4

private theorem block21_five_logMinus :
    block21LogInterval (61621 / 65536) (-0.061596888445) (-0.06159688844) := by
  have h : block21LogInterval (65536 / 61621) (0.06159688844) (0.061596888445) := by
    block_unit_log (3915 / 127157 : ℝ), 4
  unfold block21LogInterval
  rw [show (61621 / 65536 : ℝ) = (65536 / 61621 : ℝ)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [h.1, h.2]

private theorem block21_five_logInvest :
    block21LogInterval (2147441621 / 2147483648) (-0.000019570541) (-0.000019570536) := by
  have h : block21LogInterval (2147483648 / 2147441621) (0.000019570536) (0.000019570541) := by
    block_unit_log (42027 / 4294925269 : ℝ), 1
  unfold block21LogInterval
  rw [show (2147441621 / 2147483648 : ℝ) = (2147483648 / 2147441621 : ℝ)⁻¹ by norm_num, Real.log_inv]
  constructor <;> linarith [h.1, h.2]

private theorem block21_five_logOffset :
    block21LogInterval (2275770368 / 42027) (10.89951690739) (10.89951690754) := by
  have h : block21LogInterval (69451 / 42027) (0.50230919906) (0.502309199065) := by
    block_unit_log (13712 / 55739 : ℝ), 11
  unfold block21LogInterval
  rw [show (2275770368 / 42027 : ℝ) = (69451 / 42027 : ℝ) * (2:ℝ)^15 by norm_num,
    Real.log_mul (by norm_num : (69451 / 42027 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, block21_logTwo.1, block21_logTwo.2]

private theorem block21_five_logLeaf :
    block21LogInterval (21086500000000 / 15151685928673) (0.330521217102) (0.330521217107) := by
  block_unit_log (5934814071327 / 36238185928673 : ℝ), 8

private theorem block21_five_logBranch :
    block21LogInterval (51097) (10.84148106598) (10.84148106613) := by
  have h : block21LogInterval (51097 / 32768) (0.444273357652) (0.444273357657) := by
    block_unit_log (18329 / 83865 : ℝ), 10
  unfold block21LogInterval
  rw [show (51097 : ℝ) = (51097 / 32768 : ℝ) * (2:ℝ)^15 by norm_num,
    Real.log_mul (by norm_num : (51097 / 32768 : ℝ) ≠ 0) (by norm_num), Real.log_pow]
  norm_num
  constructor <;> linarith [h.1, h.2, block21_logTwo.1, block21_logTwo.2]

/-- All child, parent and root inequalities, including a fee up to 2⁻⁶⁰. -/
theorem block21_five_margins {fee : ℝ} (hf : fee ≤ 1/(2:ℝ)^60) :
    block21_five.margins fee := by
  have hp := block21_five_logPlus.1
  have hm := block21_five_logMinus.1
  have hi := block21_five_logInvest.1
  have ho := block21_five_logOffset.2
  norm_num [BlockParameters21.margins, BlockParameters21.mass,
    BlockParameters21.hit, block21_five] at hf ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The actual tree exponent is strictly enclosed using both logarithms. -/
theorem block21_five_tree_exponent :
    (32.8011652 : ℝ) < block21_five.exponent ∧ block21_five.exponent < 32.8011653 := by
  have hleaf := block21_five_logLeaf
  have hbranch := block21_five_logBranch
  have hpos : 0 < Real.log (21086500000000 / 15151685928673 : ℝ) := Real.log_pos (by norm_num)
  rw [BlockParameters21.exponent, block21_five_transfers.2.2.2.2.1]
  change _ < Real.log 51097 / _ ∧ Real.log 51097 / _ < _
  constructor
  · apply (lt_div_iff₀ hpos).2
    linarith [hleaf.2, hbranch.1]
  · apply (div_lt_iff₀ hpos).2
    linarith [hleaf.1, hbranch.2]

end
end LPBounds
