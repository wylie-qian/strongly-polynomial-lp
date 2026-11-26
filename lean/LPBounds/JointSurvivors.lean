import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LPBounds.SurvivorMarket

/-! A single common price for all target coordinates, with survivor counts as weights. -/

namespace LPBounds

open Finset

/-- Each opposite-side pair at a still ambiguous target contributes one. -/
def jointSurvivorPairs {ι : Type*} (T : Finset ι) (P M : ι → ℕ) : ℕ :=
  ∑ t ∈ T, P t * M t

/-- The positive and negative utility sums for a target have weights equal
to the size of its opposite pool. Utilities are integer-valued. -/
def jointSurvivorCost {ι : Type*} (T : Finset ι) (P M : ι → ℕ)
    (A B : ι → ℤ) : ℤ :=
  ∑ t ∈ T, ((M t : ℤ) * A t + (P t : ℤ) * B t)

/-- Compare a minimizing price with the one-unit increase on the coordinates
of the positive label. Positive survivors lose one unit each; only eliminated
negative rows can gain a unit. The inequality is a single aggregate one. -/
theorem jointSurvivor_weighted_cut {ι : Type*} (T : Finset ι)
    (P M s m : ι → ℕ) (A B A' B' : ι → ℤ)
    (hpos : ∀ t ∈ T, A' t + (s t : ℤ) ≤ A t)
    (hneg : ∀ t ∈ T, B' t + (m t : ℤ) ≤ B t + (M t : ℤ))
    (hmin : jointSurvivorCost T P M A B ≤ jointSurvivorCost T P M A' B') :
    (∑ t ∈ T, (M t * s t + P t * m t)) ≤ jointSurvivorPairs T P M := by
  have local_bound (t) (ht : t ∈ T) :
      ((M t : ℤ) * A' t + (P t : ℤ) * B' t) +
          ((M t : ℤ) * s t + (P t : ℤ) * m t) ≤
        ((M t : ℤ) * A t + (P t : ℤ) * B t) + (P t : ℤ) * M t := by
    have h₁ := mul_le_mul_of_nonneg_left (hpos t ht) (Int.natCast_nonneg (M t))
    have h₂ := mul_le_mul_of_nonneg_left (hneg t ht) (Int.natCast_nonneg (P t))
    linarith only [h₁, h₂]
  have h := sum_le_sum local_bound
  simp only [sum_add_distrib] at h
  unfold jointSurvivorCost at hmin
  simp only [sum_add_distrib] at hmin
  have hcut : (∑ t ∈ T, ((M t : ℤ) * s t + (P t : ℤ) * m t)) ≤
      ∑ t ∈ T, (P t : ℤ) * M t := by
    simp only [sum_add_distrib]
    linarith only [h, hmin]
  unfold jointSurvivorPairs
  exact_mod_cast hcut

/-- Pair potential halves under a global cut; it is unnecessary to balance
the prices separately for each target. -/
theorem jointSurvivor_halves {ι : Type*} (T : Finset ι) (P M s m : ι → ℕ)
    (hs : ∀ t ∈ T, s t ≤ P t) (hm : ∀ t ∈ T, m t ≤ M t)
    (hcut : (∑ t ∈ T, (M t * s t + P t * m t)) ≤ jointSurvivorPairs T P M) :
    2 * jointSurvivorPairs T s m ≤ jointSurvivorPairs T P M := by
  have hpart (t) (ht : t ∈ T) : 2 * (s t * m t) ≤ M t * s t + P t * m t := by
    have a := Nat.mul_le_mul_right (s t) (hm t ht)
    have b := Nat.mul_le_mul_right (m t) (hs t ht)
    rw [Nat.mul_comm (m t) (s t)] at a
    omega
  unfold jointSurvivorPairs at *
  rw [mul_sum]
  exact (sum_le_sum hpart).trans hcut

/-- Iterating on integer counts controls every prefix, even with empty pools. -/
theorem jointSurvivor_halves_iterate (W : ℕ → ℕ) (step : ∀ k, 2 * W (k+1) ≤ W k)
    (k : ℕ) : 2 ^ k * W k ≤ W 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2 ^ (k + 1) * W (k + 1) = 2 ^ k * (2 * W (k + 1)) := by rw [pow_succ, mul_assoc]
      _ ≤ 2 ^ k * W k := Nat.mul_le_mul_left _ (step k)
      _ ≤ W 0 := ih

/-- While one true side survives at each target, vanishing pair potential
determines that side uniquely. -/
theorem jointSurvivor_zero_iff {ι : Type*} (T : Finset ι) (P M : ι → ℕ) :
    jointSurvivorPairs T P M = 0 ↔ ∀ t ∈ T, P t = 0 ∨ M t = 0 := by
  simp [jointSurvivorPairs]

/-- Off the fixed anchor, a normalized candidate chooses absence or any
integer difference from 1-R through R-1, independently. -/
abbrev JointDemandWord (R d : ℕ) :=
  Fin d → Option (↥(Finset.Icc (1 - (R : ℤ)) ((R : ℤ) - 1)))

theorem jointDemandWord_card {R : ℕ} (hR : 1 ≤ R) (d : ℕ) :
    Fintype.card (JointDemandWord R d) = (2 * R) ^ d := by
  have h : Fintype.card (Option (↥(Finset.Icc (1 - (R : ℤ)) ((R : ℤ) - 1)))) = 2 * R := by
    simp [Int.card_Icc]
    omega
  unfold JointDemandWord
  rw [Fintype.card_fun, h, Fintype.card_fin]

/-- The true positive and negative pools may be strict subsets of the
encoded box. Counting all words gives an upper bound for either. -/
theorem jointSurvivor_initial_bound {ι : Type*} (T : Finset ι) (P M : ι → ℕ)
    {R d : ℕ} (hp : ∀ t ∈ T, P t ≤ (2 * R) ^ d)
    (hm : ∀ t ∈ T, M t ≤ (2 * R) ^ d) :
    jointSurvivorPairs T P M ≤ T.card * (2 * R) ^ (2 * d) := by
  have h (t) (ht : t ∈ T) : P t * M t ≤ (2 * R) ^ (2 * d) := by
    simpa only [two_mul, pow_add] using Nat.mul_le_mul (hp t ht) (hm t ht)
  simpa [jointSurvivorPairs] using sum_le_sum h

/-- This explicit budget depends on the bit lengths of the number of
targets and of the demand radius. -/
def jointSurvivorBudget (N d R : ℕ) : ℕ :=
  Nat.clog 2 N + 2 * d * Nat.clog 2 (2 * R) + 1

theorem jointSurvivor_budget_power (N d R : ℕ) :
    N * (2 * R) ^ (2 * d) < 2 ^ jointSurvivorBudget N d R := by
  have h := Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two N)
    (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two (2 * R)) (2 * d))
  have hpow : (2 ^ Nat.clog 2 (2 * R)) ^ (2 * d) = 2 ^ (2 * d * Nat.clog 2 (2 * R)) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpow, ← pow_add] at h
  unfold jointSurvivorBudget
  exact h.trans_lt (pow_lt_pow_right₀ Nat.one_lt_two (Nat.lt_succ_self _))

theorem jointSurvivor_decides_by_budget {ι : Type*} (T : Finset ι)
    (P M : ℕ → ι → ℕ) (d R : ℕ)
    (hp : ∀ t ∈ T, P 0 t ≤ (2 * R) ^ d) (hm : ∀ t ∈ T, M 0 t ≤ (2 * R) ^ d)
    (step : ∀ k, 2 * jointSurvivorPairs T (P (k+1)) (M (k+1)) ≤
      jointSurvivorPairs T (P k) (M k)) :
    let K := jointSurvivorBudget T.card d R
    ∀ t ∈ T, P K t = 0 ∨ M K t = 0 := by
  let K := jointSurvivorBudget T.card d R
  let W := fun k => jointSurvivorPairs T (P k) (M k)
  have h₁ := jointSurvivor_halves_iterate W step K
  have h₂ : W 0 < 2 ^ K :=
    (jointSurvivor_initial_bound T _ _ hp hm).trans_lt (jointSurvivor_budget_power T.card d R)
  have hzero : W K = 0 := by
    by_contra hn
    have hv := Nat.mul_le_mul_left (2 ^ K) (Nat.one_le_iff_ne_zero.mpr hn)
    rw [Nat.mul_one] at hv
    omega
  exact (jointSurvivor_zero_iff T (P K) (M K)).mp hzero

/-- Integer ticks in the D positions immediately below any quoted coordinate. -/
def jointPriceTicks {ι : Type*} (T : Finset ι) (p : ι → ℤ) (D : ℕ) : Finset ℤ :=
  T.biUnion fun i => Ico (p i - D) (p i)

/-- Collapse every tick outside the finite union of retained intervals. -/
def jointCompressedPrice {ι : Type*} (T : Finset ι) (p : ι → ℤ) (D : ℕ) (i : ι) : ℤ :=
  ((jointPriceTicks T p D).filter fun z => z < p i).card

theorem jointCompressedPrice_box {ι : Type*} (T : Finset ι) (p : ι → ℤ) (D : ℕ) (i : ι) :
    0 ≤ jointCompressedPrice T p D i ∧ jointCompressedPrice T p D i ≤ (T.card * D : ℕ) := by
  constructor
  · exact Int.natCast_nonneg _
  · have hticks : (jointPriceTicks T p D).card ≤ T.card * D := by
      unfold jointPriceTicks
      calc
        _ ≤ ∑ j ∈ T, (Ico (p j - D) (p j)).card := card_biUnion_le
        _ = T.card * D := by simp [Int.card_Ico]
    unfold jointCompressedPrice
    exact_mod_cast (card_filter_le _ (fun z => z < p i)).trans hticks

/-- The window ending at each active coordinate lies entirely below its
price. Centering therefore saves one full window from the box radius. -/
theorem jointCompressedPrice_centered_box {ι : Type*} (T : Finset ι) (p : ι → ℤ) (D : ℕ)
    {i k : ι} (hi : i ∈ T) (hk : k ∈ T) :
    |jointCompressedPrice T p D i - jointCompressedPrice T p D k| ≤
      ((T.card - 1) * D : ℕ) := by
  have low (j : ι) (hj : j ∈ T) : (D : ℤ) ≤ jointCompressedPrice T p D j := by
    let f := (jointPriceTicks T p D).filter (fun z => z < p j)
    have hsub : Ico (p j - D) (p j) ⊆ f := by
      intro z hz
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j, hj, hz⟩, (mem_Ico.mp hz).2⟩
    have h := card_le_card hsub
    simp only [Int.card_Ico, sub_sub_cancel, Int.toNat_natCast] at h
    change (D : ℤ) ≤ (f.card : ℤ)
    exact_mod_cast h
  have hcard := card_pos.mpr (⟨i, hi⟩ : T.Nonempty)
  have heq : T.card * D = (T.card - 1) * D + D := by
    calc
      T.card * D = (T.card - 1 + 1) * D := by congr 1; omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have heq' : ((T.card * D : ℕ) : ℤ) = (((T.card - 1) * D : ℕ) : ℤ) + D := by
    exact_mod_cast heq
  have ui := (jointCompressedPrice_box T p D i).2
  have uk := (jointCompressedPrice_box T p D k).2
  have li := low i hi
  have lk := low k hk
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem jointPrice_diff_card (U : Finset ℤ) {x y : ℤ} (hxy : x ≤ y) :
    ((U.filter (· < y)).card : ℤ) - ((U.filter (· < x)).card : ℤ) =
      ((U ∩ Ico x y).card : ℤ) := by
  have hd : Disjoint (U.filter (· < x)) (U ∩ Ico x y) := by
    rw [disjoint_left]
    intro z hl hr
    exact (not_lt_of_ge (mem_Ico.mp (mem_inter.mp hr).2).1) (mem_filter.mp hl).2
  have he : U.filter (· < y) = U.filter (· < x) ∪ (U ∩ Ico x y) := by
    ext z
    simp only [mem_filter, mem_union, mem_inter, mem_Ico]
    constructor
    · rintro ⟨hz, hy⟩
      by_cases hx : z < x
      · exact Or.inl ⟨hz, hx⟩
      · exact Or.inr ⟨hz, le_of_not_gt hx, hy⟩
    · rintro (⟨hz, hx⟩ | ⟨hz, _, hy⟩)
      · exact ⟨hz, hx.trans_le hxy⟩
      · exact ⟨hz, hy⟩
  rw [he, card_union_of_disjoint hd]
  simp

/-- All differences up to D are preserved exactly. Larger ordered
differences stay at least D and can only decrease. -/
theorem jointCompressedPrice_difference {ι : Type*} (T : Finset ι) (p : ι → ℤ) (D : ℕ)
    {i j : ι} (hj : j ∈ T) (hij : p i ≤ p j) :
    min (D : ℤ) (p j - p i) ≤ jointCompressedPrice T p D j - jointCompressedPrice T p D i ∧
    jointCompressedPrice T p D j - jointCompressedPrice T p D i ≤ p j - p i := by
  let U := jointPriceTicks T p D
  let L := Ico (max (p i) (p j - D)) (p j)
  have hl : L ⊆ U ∩ Ico (p i) (p j) := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hz
    obtain ⟨hi, hj'⟩ := max_le_iff.mp h₁
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j, hj, mem_Ico.mpr ⟨hj', h₂⟩⟩,
      mem_Ico.mpr ⟨hi, h₂⟩⟩
  have htop : max (p i) (p j - (D : ℤ)) ≤ p j := max_le hij (by omega)
  have h₁ : (L.card : ℤ) ≤ ((U ∩ Ico (p i) (p j)).card : ℤ) := by
    exact_mod_cast card_le_card hl
  have h₂ : ((U ∩ Ico (p i) (p j)).card : ℤ) ≤ ((Ico (p i) (p j)).card : ℤ) := by
    exact_mod_cast card_le_card inter_subset_right
  unfold L at h₁
  rw [Int.card_Ico_of_le _ _ htop] at h₁
  rw [Int.card_Ico_of_le _ _ hij] at h₂
  unfold jointCompressedPrice
  rw [jointPrice_diff_card _ hij]
  change min (D : ℤ) (p j - p i) ≤ ((U ∩ Ico (p i) (p j)).card : ℤ) ∧ _
  exact ⟨by omega, h₂⟩

/-- An arc that rises in utility under compression still has a
nonpositive utility and is dominated by the common anchor. -/
theorem jointCompressedPrice_arc {ι : Type*} (T : Finset ι) (p : ι → ℤ) (D : ℕ)
    {i j : ι} (hi : i ∈ T) (hj : j ∈ T) {bid : ℤ} (hb : bid ≤ (D : ℤ)) :
    bid + jointCompressedPrice T p D j - jointCompressedPrice T p D i ≤
       max 0 (bid + p j - p i) := by
  by_cases h : p i ≤ p j
  · have := (jointCompressedPrice_difference T p D hj h).2
    omega
  · have := (jointCompressedPrice_difference T p D hi (le_of_not_ge h)).1
    omega

/-- Sum the two menu maxima for one positive/negative pair. The two
menus share a normalized zero bid at their target coordinate. -/
theorem jointCompressedPrice_pair {ι : Type*} (T : Finset ι) (p : ι → ℤ) (D : ℕ)
    (S M : Finset ι) (a b : ι → ℤ) (t : ι) (ht : t ∈ S) (ht' : t ∈ M)
    (hzero : a t + b t = 0) (hS : S ⊆ T) (hM : M ⊆ T)
    (hbid : ∀ i ∈ S, ∀ j ∈ M, a i + b j ≤ (D : ℤ)) :
    let q := jointCompressedPrice T p D
    S.sup' ⟨t, ht⟩ (fun i => a i - q i) + M.sup' ⟨t, ht'⟩ (fun j => b j + q j) ≤
      S.sup' ⟨t, ht⟩ (fun i => a i - p i) + M.sup' ⟨t, ht'⟩ (fun j => b j + p j) := by
  let q := jointCompressedPrice T p D
  let A := S.sup' ⟨t, ht⟩ (fun i => a i - p i)
  let B := M.sup' ⟨t, ht'⟩ (fun j => b j + p j)
  have ha (i) (hi : i ∈ S) : a i - p i ≤ A := Finset.le_sup' (fun k => a k - p k) hi
  have hb (j) (hj : j ∈ M) : b j + p j ≤ B := Finset.le_sup' (fun k => b k + p k) hj
  have hab : 0 ≤ A + B := by have := ha t ht; have := hb t ht'; omega
  obtain ⟨i, hi, hei⟩ := exists_mem_eq_sup' (⟨t, ht⟩ : S.Nonempty) (fun i => a i - q i)
  obtain ⟨j, hj, hej⟩ := exists_mem_eq_sup' (⟨t, ht'⟩ : M.Nonempty) (fun j => b j + q j)
  change _ + _ ≤ A + B
  rw [hei, hej]
  have hq := jointCompressedPrice_arc T p D (hS hi) (hM hj) (hbid i hi j hj)
  change a i + b j + q j - q i ≤ _ at hq
  have := ha i hi
  have := hb j hj
  omega

noncomputable section

variable {I A B E : Type*}

/-- A demand menu has its zero bid at the indicated target and bounded
upper bids on the working coordinates. Lower bounds are unnecessary here. -/
def jointBoundedMenu (coords : Finset I) (H : ℕ) (t : I) (r : SurvivorMenu I) : Prop :=
  t ∈ r.slots ∧ r.bid t = 0 ∧ r.slots ⊆ coords ∧ ∀ i ∈ r.slots, r.bid i ≤ (H : ℤ)

private theorem joint_energy_pairs (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ) :
    survivorEnergy pos neg rp rm p =
      ∑ a ∈ pos, ∑ b ∈ neg, (survivorPeak (rp a) (-p) + survivorPeak (rm b) p) := by
  simp only [survivorEnergy, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]

/-- The price-box compression decreases the actual, count-weighted market
energy at every anchor simultaneously. -/
theorem jointSurvivor_compress_energy (coords : Finset I) (H : ℕ) (t : I)
    (pos : Finset A) (neg : Finset B) (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (hp : ∀ a ∈ pos, jointBoundedMenu coords H t (rp a))
    (hm : ∀ b ∈ neg, jointBoundedMenu coords H t (rm b)) (p : I → ℤ) :
    survivorEnergy pos neg rp rm (jointCompressedPrice coords p (2 * H)) ≤
      survivorEnergy pos neg rp rm p := by
  rw [joint_energy_pairs, joint_energy_pairs]
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro b hb
  obtain ⟨hat, hat0, hS, hab⟩ := hp a ha
  obtain ⟨hbt, hbt0, hM, hbb⟩ := hm b hb
  have h := jointCompressedPrice_pair coords p (2 * H) (rp a).slots (rm b).slots
    (rp a).bid (rm b).bid t hat hbt (by simp [hat0, hbt0]) hS hM <| by
    intro i hi j hj
    have := hab i hi
    have := hbb j hj
    omega
  simpa only [survivorPeak, Pi.neg_apply, sub_eq_add_neg] using h

def jointMenuEnergy (T : Finset I) (pos : I → Finset A) (neg : I → Finset B)
    (rp : I → A → SurvivorMenu I) (rm : I → B → SurvivorMenu I) (p : I → ℤ) : ℤ :=
  ∑ t ∈ T, survivorEnergy (pos t) (neg t) (rp t) (rm t) p

/-- A single common integer minimizer in a bit-bounded price box, for
arbitrary finite positive/negative menus at multiple targets. -/
theorem jointSurvivor_common_minimum (coords T : Finset I) (H : ℕ)
    (pos : I → Finset A) (neg : I → Finset B)
    (rp : I → A → SurvivorMenu I) (rm : I → B → SurvivorMenu I)
    (hp : ∀ t ∈ T, ∀ a ∈ pos t, jointBoundedMenu coords H t (rp t a))
    (hm : ∀ t ∈ T, ∀ b ∈ neg t, jointBoundedMenu coords H t (rm t b)) :
    ∃ p : I → ℤ, (∀ i, 0 ≤ p i ∧ p i ≤ (coords.card * (2 * H) : ℕ)) ∧
      ∀ q, jointMenuEnergy T pos neg rp rm p ≤ jointMenuEnergy T pos neg rp rm q := by
  let F := jointMenuEnergy T pos neg rp rm
  have hnn (p : I → ℤ) : 0 ≤ F p := by
    apply sum_nonneg
    intro t ht
    apply survivor_energy_nonneg (t := t)
    · intro a ha
      exact ⟨(hp t ht a ha).1, (hp t ht a ha).2.1⟩
    · intro b hb
      exact ⟨(hm t ht b hb).1, (hm t ht b hb).2.1⟩
  have hlow : ∃ y : ℤ, ∀ z : ℤ, (∃ p, F p = z) → y ≤ z :=
    ⟨0, fun _ ⟨p, hz⟩ => hz ▸ hnn p⟩
  obtain ⟨z, ⟨p, hzp⟩, hz⟩ := Int.exists_least_of_bdd hlow ⟨F 0, 0, rfl⟩
  refine ⟨jointCompressedPrice coords p (2 * H), fun i => jointCompressedPrice_box _ _ _ i,
    fun q => ?_⟩
  apply le_trans _ (hzp.le.trans (hz _ ⟨q, rfl⟩))
  exact sum_le_sum fun t ht => jointSurvivor_compress_energy coords H t (pos t) (neg t)
    (rp t) (rm t) (hp t ht) (hm t ht) p

/-- Centering at any chosen active coordinate gives a joint minimizer on
exactly the symmetric integer slice used by the nested price search. -/
theorem jointSurvivor_centered_minimum (coords T : Finset I) (H : ℕ) (k : I) (hk : k ∈ coords)
    (pos : I → Finset A) (neg : I → Finset B)
    (rp : I → A → SurvivorMenu I) (rm : I → B → SurvivorMenu I)
    (hp : ∀ t ∈ T, ∀ a ∈ pos t, jointBoundedMenu coords H t (rp t a))
    (hm : ∀ t ∈ T, ∀ b ∈ neg t, jointBoundedMenu coords H t (rm t b)) :
    ∃ q : I → ℤ, q k = 0 ∧ (∀ i ∈ coords, |q i| ≤ ((coords.card - 1) * (2 * H) : ℕ)) ∧
      ∀ p, jointMenuEnergy T pos neg rp rm q ≤ jointMenuEnergy T pos neg rp rm p := by
  obtain ⟨p, _, best⟩ := jointSurvivor_common_minimum coords T H pos neg rp rm hp hm
  let u := jointCompressedPrice coords p (2 * H)
  refine ⟨fun i => u i - u k, sub_self _, fun _ hi => jointCompressedPrice_centered_box _ _ _ hi hk,
    fun z => ?_⟩
  apply le_trans _ (best z)
  apply sum_le_sum
  intro t ht
  rw [survivor_energy_center]
  exact jointSurvivor_compress_energy coords H t (pos t) (neg t) (rp t) (rm t) (hp t ht) (hm t ht) p

/-- All hypotheses consistent with the label set remain, including those
with ties and different supports at different targets. -/
def jointKept (pool : I → Finset E) (rows : I → E → SurvivorMenu I)
    (adjust : I → ℤ) (good : Set I) (t : I) : Finset E :=
  survivorPool (pool t) (rows t) adjust good

/-- The bounded price is chosen before any feedback. Every reply
halves the sum of actual opposite-side pair counts across all targets. -/
theorem jointSurvivor_common_price (coords T : Finset I) (H : ℕ)
    (pos : I → Finset A) (neg : I → Finset B)
    (rp : I → A → SurvivorMenu I) (rm : I → B → SurvivorMenu I)
    (hp : ∀ t ∈ T, ∀ a ∈ pos t, jointBoundedMenu coords H t (rp t a))
    (hm : ∀ t ∈ T, ∀ b ∈ neg t, jointBoundedMenu coords H t (rm t b)) :
    ∃ p : I → ℤ, (∀ i, 0 ≤ p i ∧ p i ≤ (coords.card * (2 * H) : ℕ)) ∧
      ∀ good : Set I, 2 * jointSurvivorPairs T (fun t => (jointKept pos rp (-p) good t).card)
          (fun t => (jointKept neg rm p goodᶜ t).card) ≤
        jointSurvivorPairs T (fun t => (pos t).card) (fun t => (neg t).card) := by
  classical
  obtain ⟨p, hbox, best⟩ := jointSurvivor_common_minimum coords T H pos neg rp rm hp hm
  refine ⟨p, hbox, fun good => ?_⟩
  let P t := (pos t).card
  let M t := (neg t).card
  let s t := (jointKept pos rp (-p) good t).card
  let m t := (jointKept neg rm p goodᶜ t).card
  have hdiff : jointMenuEnergy T pos neg rp rm (survivorRaise p good) -
      jointMenuEnergy T pos neg rp rm p = (∑ t ∈ T, (P t : ℤ) * M t) -
      ∑ t ∈ T, ((M t : ℤ) * s t + (P t : ℤ) * m t) := by
    unfold jointMenuEnergy
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    rw [survivor_energy_move]
    dsimp [s, m, P, M, jointKept]
    ring
  have h := sub_nonneg.mpr (best (survivorRaise p good))
  rw [hdiff] at h
  apply jointSurvivor_halves T P M s m
  · intro t _
    exact card_filter_le _ _
  · intro t _
    exact card_filter_le _ _
  · unfold jointSurvivorPairs
    exact_mod_cast sub_nonneg.mp h

/-- A single adaptive strategy shares each actual label query across all
target coordinates and may stop as soon as every one of them is decided. -/
def jointSurvivorResolves (coords T : Finset I) (H : ℕ)
    (rp : I → A → SurvivorMenu I) (rm : I → B → SurvivorMenu I) :
    ℕ → (I → Finset A) → (I → Finset B) → Prop
  | 0, pos, neg => ∀ t ∈ T, pos t = ∅ ∨ neg t = ∅
  | k + 1, pos, neg => (∀ t ∈ T, pos t = ∅ ∨ neg t = ∅) ∨
      ∃ p : I → ℤ, (∀ i, 0 ≤ p i ∧ p i ≤ (coords.card * (2 * H) : ℕ)) ∧
      ∀ good : Set I, jointSurvivorResolves coords T H rp rm k
        (jointKept pos rp (-p) good) (jointKept neg rm p goodᶜ)

theorem jointSurvivor_strategy (coords T : Finset I) (H k : ℕ)
    (pos : I → Finset A) (neg : I → Finset B)
    (rp : I → A → SurvivorMenu I) (rm : I → B → SurvivorMenu I)
    (hp : ∀ t ∈ T, ∀ a ∈ pos t, jointBoundedMenu coords H t (rp t a))
    (hm : ∀ t ∈ T, ∀ b ∈ neg t, jointBoundedMenu coords H t (rm t b))
    (hsize : jointSurvivorPairs T (fun t => (pos t).card) (fun t => (neg t).card) < 2 ^ k) :
    jointSurvivorResolves coords T H rp rm k pos neg := by
  classical
  induction k generalizing pos neg with
  | zero =>
    have hz : jointSurvivorPairs T (fun t => (pos t).card) (fun t => (neg t).card) = 0 := by
      simpa using hsize
    simpa only [jointSurvivorResolves, card_eq_zero] using (jointSurvivor_zero_iff ..).mp hz
  | succ k ih =>
    obtain ⟨p, box, cut⟩ := jointSurvivor_common_price coords T H pos neg rp rm hp hm
    refine Or.inr ⟨p, box, fun good => ?_⟩
    apply ih
    · intro t ht a ha
      exact hp t ht a (mem_filter.mp ha).1
    · intro t ht b hb
      exact hm t ht b (mem_filter.mp hb).1
    · have h := (cut good).trans_lt hsize
      rw [pow_succ, Nat.mul_comm (2 ^ k) 2] at h
      exact Nat.lt_of_mul_lt_mul_left h

/-- With at most (2R)^d positive and negative words per target, one
bounded-integer-price strategy resolves all targets within a logarithmic
number of queries in R. In the LP application d is N-1. -/
theorem jointSurvivor_strategy_log_rounds (coords T : Finset I) (d R : ℕ)
    (pos : I → Finset A) (neg : I → Finset B)
    (rp : I → A → SurvivorMenu I) (rm : I → B → SurvivorMenu I)
    (hp : ∀ t ∈ T, ∀ a ∈ pos t, jointBoundedMenu coords (R - 1) t (rp t a))
    (hm : ∀ t ∈ T, ∀ b ∈ neg t, jointBoundedMenu coords (R - 1) t (rm t b))
    (sp : ∀ t ∈ T, (pos t).card ≤ (2 * R) ^ d)
    (sm : ∀ t ∈ T, (neg t).card ≤ (2 * R) ^ d) :
    jointSurvivorResolves coords T (R - 1) rp rm (jointSurvivorBudget T.card d R) pos neg := by
  apply jointSurvivor_strategy coords T (R - 1) _ pos neg rp rm hp hm
  exact (jointSurvivor_initial_bound T _ _ sp sm).trans_lt (jointSurvivor_budget_power T.card d R)

end

end LPBounds
