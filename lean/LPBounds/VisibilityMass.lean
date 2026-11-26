import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From pivot-normalized calibration errors and an observed visibility
threshold to a linear inequality on fixed, nonnegative circuit weights.
The query-dependent scaling and the geometric threshold test are inputs. -/

namespace LPBounds

open scoped BigOperators

/-- Replacing a log magnitude by its integer floor loses at most a factor
of two, also when the queried price displacement is fractional. -/
theorem visibility_floor_power (f p : ℝ) :
    (2 : ℝ) ^ ((⌊f⌋ : ℝ) - p) ≤ (2 : ℝ) ^ (f - p) ∧
    (2 : ℝ) ^ (f - p) < 2 * (2 : ℝ) ^ ((⌊f⌋ : ℝ) - p) := by
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_sub_right (Int.floor_le f) p)
  · have h : f - p < ((⌊f⌋ : ℝ) - p) + 1 := by linarith [Int.lt_floor_add_one f]
    have h' := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) h
    simpa only [Real.rpow_add (show (0 : ℝ) < 2 by norm_num), Real.rpow_one, mul_comm] using h'

/-- `v` and `r` use the calibration pivot as denominator. The threshold
test divides by the true maximum instead, whose pivot ratio is `m`. -/
theorem visibility_hidden_ratio {r v m γ κ : ℝ} (herror : |v - r| ≤ κ)
    (hhidden : v ≤ γ * m) (hm : m ≤ 1 + κ) (hγ : 0 ≤ γ) :
    r ≤ γ * (1 + κ) + κ := by
  have h := (abs_le.mp herror).1
  linarith [mul_le_mul_of_nonneg_left hm hγ]

/-- `u` is the unrounded absolute weight of the pivot before division.
At any slot the floored weight is at most its unrounded weight; at the
pivot it retains at least half the weight. -/
theorem visibility_floored_ratio {x pivot u r γ κ : ℝ} (hu : 0 ≤ u)
    (hpivot : u ≤ 2 * pivot) (hupper : x ≤ r * u)
    (hr : r ≤ γ * (1 + κ) + κ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) :
    x ≤ (2 * (γ * (1 + κ) + κ)) * pivot := by
  have hc : 0 ≤ γ * (1 + κ) + κ := by positivity
  calc
    x ≤ r * u := hupper
    _ ≤ (γ * (1 + κ) + κ) * u := mul_le_mul_of_nonneg_right hr hu
    _ ≤ (γ * (1 + κ) + κ) * (2 * pivot) := mul_le_mul_of_nonneg_left hpivot hc
    _ = _ := by ring

theorem visibility_three_theta {θ δ κ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hδ' : δ ≤ θ / 16) (hκ : 0 ≤ κ) (hκ' : κ ≤ θ / 16) :
    2 * ((θ + δ) * (1 + κ) + κ) ≤ 3 * θ := by
  have hprod := mul_le_mul (show θ + δ ≤ θ + θ / 16 by linarith)
    (show 1 + κ ≤ 1 + 1 / 16 by linarith) (by linarith : 0 ≤ 1 + κ)
    (by linarith : 0 ≤ θ + θ / 16)
  linarith

/-- Pointwise small wrong-coordinate weights give a mass certificate,
relative to the whole nonnegative circuit, with no normalization division. -/
theorem visibility_wrong_mass {ι : Type*} [Fintype ι] (x : ι → ℝ) (bad : Finset ι)
    (pivot : ι) (ρ : ℝ) (hx : ∀ i, 0 ≤ x i) (hρ : 0 ≤ ρ)
    (hbad : ∀ i ∈ bad, x i ≤ ρ * x pivot) :
    ∑ i ∈ bad, x i ≤ (Fintype.card ι : ℝ) * ρ * ∑ i, x i := by
  have hcard : (bad.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast bad.card_le_univ
  have hp : x pivot ≤ ∑ i, x i := Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ pivot)
  calc
    ∑ i ∈ bad, x i ≤ ∑ _i ∈ bad, ρ * x pivot := Finset.sum_le_sum hbad
    _ = (bad.card : ℝ) * (ρ * x pivot) := by simp
    _ ≤ (Fintype.card ι : ℝ) * (ρ * x pivot) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hρ (hx pivot))
    _ ≤ (Fintype.card ι : ℝ) * ρ * ∑ i, x i := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity) hρ)

/-- One inequality on the hidden vector, with coefficients determined by
the price query and its observed bad-label coordinates. -/
theorem visibility_halfspace_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b discount : ι → ℝ) (bad : Finset ι) (k : ℝ) :
    (0 ≤ ∑ i, b i * (if i ∈ bad then (1 - k) * discount i else discount i)) ↔
    k * ∑ i ∈ bad, b i * discount i ≤ ∑ i, b i * discount i := by
  have heq : (∑ i, b i * (if i ∈ bad then (1-k) * discount i else discount i)) =
      (∑ i, b i * discount i) - k * ∑ i ∈ bad, b i * discount i := by
    calc
      _ = ∑ i, (b i * discount i - (if i ∈ bad then k * (b i * discount i) else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ bad
        · simp only [hi, ite_true]; ring
        · simp [hi]
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq, sub_nonneg]

/-- The actual LP-visibility interface for one query. Weights `b` may
remain fixed across queries, while discounts, pivot, maximum and errors
are query-specific. `r` is the unrounded proxy ratio and `v` the actual
scaled ratio at the same pivot. Zero entries can represent absent slots. -/
theorem visibility_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b discount r v : ι → ℝ) (bad : Finset ι) (pivot peak : ι) (n θ δ κ u : ℝ)
    (hn : 0 < n) (hdim : (Fintype.card ι : ℝ) ≤ n) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hbudget : 256 * n ^ 2 * θ = 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ θ / 16) (hκ : 0 ≤ κ) (hκ' : κ ≤ θ / 16)
    (hx : ∀ i, 0 ≤ b i * discount i) (hu : 0 ≤ u) (hpivot : u ≤ 2 * (b pivot * discount pivot))
    (hupper : ∀ i, b i * discount i ≤ r i * u) (hr : ∀ i, r i ≤ 1)
    (herror : ∀ i, |v i - r i| ≤ κ) (hhidden : ∀ i ∈ bad, v i ≤ (θ+δ) * v peak) :
    0 ≤ ∑ i, b i * (if i ∈ bad then (1 - 64 * n) * discount i else discount i) := by
  have hpeak : v peak ≤ 1 + κ := by linarith [(abs_le.mp (herror peak)).2, hr peak]
  have hbad (i) (hi : i ∈ bad) : b i * discount i ≤ (3 * θ) * (b pivot * discount pivot) := by
    have hc := visibility_hidden_ratio (herror i) (hhidden i hi) hpeak (add_nonneg hθ hδ)
    exact (visibility_floored_ratio hu hpivot (hupper i) hc (add_nonneg hθ hδ) hκ).trans
      (mul_le_mul_of_nonneg_right (visibility_three_theta hθ hθ' hδ' hκ hκ') (hx pivot))
  have hmass := visibility_wrong_mass (fun i => b i * discount i) bad pivot (3 * θ) hx
    (by positivity) hbad
  have htotal : 0 ≤ ∑ i, b i * discount i := Finset.sum_nonneg fun i _ => hx i
  have hcap : (64 * n) * ((Fintype.card ι : ℝ) * (3 * θ)) ≤ 1 := by
    calc
      _ ≤ (64 * n) * (n * (3 * θ)) := by gcongr
      _ = (3 / 4 : ℝ) * (256 * n ^ 2 * θ) := by ring
      _ ≤ 1 := by rw [hbudget]; norm_num
  apply (visibility_halfspace_iff b discount bad (64 * n)).2
  calc
    _ ≤ (64 * n) * (((Fintype.card ι : ℝ) * (3 * θ)) * ∑ i, b i * discount i) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by simpa [← mul_assoc] using mul_le_mul_of_nonneg_right hcap htotal

/-- Nonnegative mixtures of the fixed circuit vectors obey every halfspace
that holds for each individual vector, also when the mixtures overlap. -/
theorem visibility_aggregate {W I : Type*} [Fintype W] [Fintype I]
    (weight : W → ℝ) (b : W → I → ℝ) (c : I → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (hb : ∀ w, 0 ≤ ∑ i, b w i * c i) :
    0 ≤ ∑ i, (∑ w, weight w * b w i) * c i := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (hw w) (hb w)

/-- If two candidates are balanced to exactly the same discounted mass
vector and that mass is nonzero, complementary labels cannot certify both
with a penalty exceeding two. This concerns the candidate query only. -/
theorem visibility_balanced_conflict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (bad : Finset ι) (k : ℝ) (hk : 2 < k) (hpos : 0 < ∑ i, x i) :
    ¬ (k * ∑ i ∈ bad, x i ≤ ∑ i, x i ∧ k * ∑ i ∈ badᶜ, x i ≤ ∑ i, x i) := by
  rintro ⟨h₁, h₂⟩
  have hsum : (∑ i ∈ bad, x i) + (∑ i ∈ badᶜ, x i) = ∑ i, x i :=
    Finset.sum_add_sum_compl _ _
  have hcontra := add_le_add h₁ h₂
  rw [← mul_add, hsum] at hcontra
  linarith [mul_lt_mul_of_pos_right hk hpos]

/-- Rounded prices need only balance shared mass within a factor of two.
`g` is the common geometric-mean mass, extended by zero off the common
support. The upper bounds also allow each candidate extra exclusive mass. -/
theorem visibility_rounded_conflict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g xp xm : ι → ℝ) (bad : Finset ι) (k : ℝ) (hk : 10 < k) (hg : 0 < ∑ i, g i)
    (hp : ∀ i, g i ≤ 2 * xp i) (hm : ∀ i, g i ≤ 2 * xm i)
    (htp : ∑ i, xp i ≤ (5/2 : ℝ) * ∑ i, g i) (htm : ∑ i, xm i ≤ (5/2 : ℝ) * ∑ i, g i) :
    ¬ (k * ∑ i ∈ bad, xp i ≤ ∑ i, xp i ∧ k * ∑ i ∈ badᶜ, xm i ≤ ∑ i, xm i) := by
  rintro ⟨hb, hc⟩
  have hw : (∑ i, g i) ≤ 2 * ((∑ i ∈ bad, xp i) + ∑ i ∈ badᶜ, xm i) := by
    rw [← Finset.sum_add_sum_compl bad g, mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun i _ => hp i) (Finset.sum_le_sum fun i _ => hm i)
  have ht : k * (∑ i, g i) ≤ 10 * (∑ i, g i) := calc
    _ ≤ k * (2 * ((∑ i ∈ bad, xp i) + ∑ i ∈ badᶜ, xm i)) :=
      mul_le_mul_of_nonneg_left hw (by linarith)
    _ = 2 * ((k * ∑ i ∈ bad, xp i) + (k * ∑ i ∈ badᶜ, xm i)) := by ring
    _ ≤ 2 * ((∑ i, xp i) + ∑ i, xm i) := mul_le_mul_of_nonneg_left (add_le_add hb hc) (by norm_num)
    _ ≤ _ := by linarith only [htp, htm]
  exact (not_le.mpr (mul_lt_mul_of_pos_right hk hg)) ht

theorem visibility_box_product {x y ε : ℝ} (hε : 0 ≤ ε)
    (hxl : -ε ≤ x) (hxu : x ≤ 2) (hyl : -ε ≤ y) (hyu : y ≤ 2) : -2 * ε ≤ x * y := by
  by_cases hx : 0 ≤ x
  · nlinarith [mul_nonneg hx (by linarith : 0 ≤ y + ε), mul_nonneg (sub_nonneg.mpr hxu) hε]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (sub_nonpos.mpr hyu)]

/-- At the midpoint of two purported opposite-slot witnesses, the box
bounds on the remaining pairs cannot offset the selected positive product. -/
theorem visibility_midpoint_exclusion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (i : ι) (θ ε cap : ℝ) (hθ : 0 ≤ θ) (hε : 0 ≤ ε) (hsmall : ε ≤ θ / 2)
    (ha : ∀ j, -ε ≤ a j ∧ a j ≤ 2) (hb : ∀ j, -ε ≤ b j ∧ b j ≤ 2)
    (hai : (θ - ε) / 2 ≤ a i) (hbi : (θ - ε) / 2 ≤ b i)
    (hQ : ∑ j, a j * b j ≤ cap) (hgap : cap + 2 * (Fintype.card ι : ℝ) * ε < θ ^ 2 / 16) :
    False := by
  let others := Finset.univ.erase i
  have hcount : (others.card : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast others.card_le_univ
  have hother : (others.card : ℝ) * (-2 * ε) ≤ ∑ j ∈ others, a j * b j := calc
    _ = ∑ _j ∈ others, (-2 * ε) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => visibility_box_product hε (ha j).1 (ha j).2 (hb j).1 (hb j).2
  have hcount' := mul_le_mul_of_nonneg_right hcount hε
  have hprod : (θ / 4) * (θ / 4) ≤ a i * b i := by
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hsum : (∑ j ∈ others, a j * b j) + a i * b i = ∑ j, a j * b j :=
    Finset.sum_erase_add _ (fun j => a j * b j) (Finset.mem_univ i)
  nlinarith only [hcount', hprod, hsum, hother, hQ, hgap]

/-- Dimension alone suffices for the precision used in the calibration. -/
theorem visibility_calibration_size (n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ 30 * (n : ℝ) ^ 8 ≤ 2 ^ (100 * n ^ 2) := by
  have hn' : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
  have he : 30 + n * 8 ≤ 100 * n ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    nlinarith [Nat.zero_le (m ^ 2)]
  calc
    _ ≤ (2 : ℝ)^30 * ((2 : ℝ)^n)^8 := by gcongr
    _ = (2 : ℝ)^(30 + n * 8) := by rw [pow_add, pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) he

/-- These inequalities cover the midpoint test and both errors in the
pointwise mass bound. `1/(8*H^100)` is `8*2^(-(P+6))`. -/
theorem visibility_calibration_margins {n H : ℝ} (hn : 1 ≤ n)
    (hsize : 2 ^ 30 * n ^ 8 ≤ H) :
    let θ := 1 / (256 * n ^ 2)
    let ε := 1 / H ^ 10
    let δ := 2 * n / H ^ 99
    let κ := 1 / (8 * H ^ 100)
    ε ≤ θ / 2 ∧ δ ≤ θ / 16 ∧ κ ≤ θ / 16 ∧ 1 / H + 2 * n * ε < θ ^ 2 / 16 := by
  have hn0 : 0 < n := by linarith
  have hp8 : (1 : ℝ) ≤ n ^ 8 := one_le_pow₀ hn
  have hp58 : n ^ 5 ≤ n ^ 8 := pow_le_pow_right₀ hn (by decide : 5 ≤ 8)
  norm_num at hsize
  have hH1 : 1 ≤ H := by linarith
  have hH : 0 < H := by linarith
  set θ := 1 / (256 * n ^ 2)
  have ht : 0 < θ := by dsimp [θ]; positivity
  have ht' : θ ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 256 * n ^ 2 by positivity)).2
    nlinarith [one_le_pow₀ (n := 2) hn]
  have hcrit : 3 * n / H < θ ^ 2 / 16 := by
    rw [show θ^2 / 16 = 1 / (1048576 * n^4) by dsimp [θ]; field_simp; ring]
    rw [div_lt_div_iff₀ hH (by positivity)]
    nlinarith only [hsize, hp8, hp58]
  have h2n : 1 / H ≤ 2 * n / H := by apply div_le_div_of_nonneg_right _ hH.le; linarith
  have h3n : 2 * n / H ≤ 3 * n / H := by apply div_le_div_of_nonneg_right _ hH.le; linarith
  have hsmall : 2 * n / H ≤ θ / 16 := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')]
  have hpow (d : ℕ) (hd : 1 ≤ d) : H ≤ H ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ hH1 hd
  have hε : 1 / H ^ 10 ≤ 1 / H := one_div_le_one_div_of_le hH (hpow 10 (by decide))
  have hδ : 2 * n / H ^ 99 ≤ 2 * n / H :=
    div_le_div_of_nonneg_left (by positivity) hH (hpow 99 (by decide))
  have hκ : 1 / (8 * H ^ 100) ≤ 1 / H := by
    apply one_div_le_one_div_of_le hH
    linarith [hpow 100 (by decide)]
  refine ⟨by linarith, hδ.trans hsmall, hκ.trans (h2n.trans hsmall), ?_⟩
  calc
    1 / H + 2 * n * (1 / H ^ 10) ≤ 1 / H + 2 * n * (1 / H) := by gcongr
    _ = (1 + 2 * n) / H := by ring
    _ ≤ 3 * n / H := by apply div_le_div_of_nonneg_right _ hH.le; linarith
    _ < _ := hcrit

end LPBounds
