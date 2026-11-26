import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integer price for two finite pools of equally weighted, anchored
demand hypotheses. A reply keeps a row exactly when every maximizing
coordinate receives its label. Unit price shifts give the contraction
directly, including ties and optional coordinates. -/

namespace LPBounds
noncomputable section
open scoped BigOperators
open Classical

variable {I A B : Type*}

/-- The support of one hypothesis and its integer bids, up to an additive constant. -/
structure SurvivorMenu (I : Type*) where
  slots : Finset I
  live : slots.Nonempty
  bid : I → ℤ

/-- Utility with an additive price adjustment. Positive rows use `-p`, negative rows `p`. -/
def survivorPeak (r : SurvivorMenu I) (adjust : I → ℤ) : ℤ :=
  r.slots.sup' r.live (fun i => r.bid i + adjust i)

/-- Keeping a row requires all its maximizing slots, including ties, to have its label. -/
def survivorAgrees (r : SurvivorMenu I) (adjust : I → ℤ) (good : Set I) : Prop :=
  ∀ i ∈ r.slots, r.bid i + adjust i = survivorPeak r adjust → i ∈ good

def survivorPool (experts : Finset A) (rows : A → SurvivorMenu I)
    (adjust : I → ℤ) (good : Set I) : Finset A :=
  experts.filter fun e => survivorAgrees (rows e) adjust good

/-- The sum of the two mean maximum utilities, multiplied by both pool sizes. -/
def survivorEnergy (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ) : ℤ :=
  (neg.card : ℤ) * ∑ a ∈ pos, survivorPeak (rp a) (-p) +
  (pos.card : ℤ) * ∑ b ∈ neg, survivorPeak (rm b) p

/-- Integer indicator used for a unit price move. -/
def survivorMark (P : Prop) : ℤ := if P then 1 else 0

@[simp] private theorem mark_on {P : Prop} (h : P) : survivorMark P = 1 := by
  simp [survivorMark, h]

@[simp] private theorem mark_off {P : Prop} (h : ¬ P) : survivorMark P = 0 := by
  simp [survivorMark, h]

def survivorRaise (p : I → ℤ) (good : Set I) (i : I) : ℤ :=
  p i + survivorMark (i ∈ good)

/-- Subtracting one on selected integer scores loses one precisely when
all old maximizers are selected. -/
theorem survivor_unit_loss (s : Finset I) (hs : s.Nonempty) (u : I → ℤ)
    (good : Set I) :
    s.sup' hs (fun i => u i - survivorMark (i ∈ good)) =
    s.sup' hs u - survivorMark (∀ i ∈ s, u i = s.sup' hs u → i ∈ good) := by
  by_cases h : ∀ i ∈ s, u i = s.sup' hs u → i ∈ good
  · rw [mark_on h]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      have hle := Finset.le_sup' u hi
      by_cases hgood : i ∈ good
      · simpa only [mark_on hgood] using sub_le_sub_right hle 1
      · have hne : u i ≠ s.sup' hs u := fun e => hgood (h i hi e)
        simp [hgood]
        omega
    · obtain ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup' hs u
      have hl := Finset.le_sup' (fun j => u j - survivorMark (j ∈ good)) hi
      rw [hm]
      simpa only [mark_on (h i hi hm.symm)] using hl
  · rw [mark_off h, sub_zero]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      have hle := Finset.le_sup' u hi
      by_cases hgood : i ∈ good
      · rw [mark_on hgood]; omega
      · rw [mark_off hgood, sub_zero]; exact hle
    · push Not at h
      obtain ⟨i, hi, hm, hbad⟩ := h
      have hl := Finset.le_sup' (fun j => u j - survivorMark (j ∈ good)) hi
      simpa only [mark_off hbad, sub_zero, hm] using hl

/-- The complementary price increment on integer scores gains one exactly
when at least one old maximizer is selected. -/
theorem survivor_unit_gain (s : Finset I) (hs : s.Nonempty) (u : I → ℤ)
    (good : Set I) :
    s.sup' hs (fun i => u i + survivorMark (i ∈ good)) =
    s.sup' hs u + (1 - survivorMark (∀ i ∈ s, u i = s.sup' hs u → i ∈ goodᶜ)) := by
  let v := fun i => u i - survivorMark (i ∈ goodᶜ)
  have hshift : s.sup' hs (fun i => u i + survivorMark (i ∈ good)) =
      s.sup' hs v + 1 := by
    let f := fun z : ℤ => z + 1
    change _ = f _
    rw [Finset.apply_sup'_eq_sup'_comp hs f (fun _ _ => (monotone_id.add_const 1).map_max)]
    apply Finset.sup'_congr hs rfl
    intro i _
    by_cases hi : i ∈ good <;> simp [f, v, hi]
  rw [hshift]
  dsimp only [v]
  rw [survivor_unit_loss]
  ring

private theorem positive_move (r : SurvivorMenu I) (p : I → ℤ) (s : Set I) :
    survivorPeak r (-(survivorRaise p s)) =
    survivorPeak r (-p) - survivorMark (survivorAgrees r (-p) s) := by
  calc
    _ = r.slots.sup' r.live (fun i => r.bid i + (-p) i - survivorMark (i ∈ s)) := by
      apply Finset.sup'_congr r.live rfl
      intro i _
      simp only [Pi.neg_apply, survivorRaise]
      ring
    _ = _ := by simpa only [survivorAgrees, survivorPeak] using survivor_unit_loss r.slots r.live (fun i => r.bid i + (-p) i) s

private theorem negative_move (r : SurvivorMenu I) (p : I → ℤ) (s : Set I) :
    survivorPeak r (survivorRaise p s) =
    survivorPeak r p + (1 - survivorMark (survivorAgrees r p sᶜ)) := by
  calc
    _ = r.slots.sup' r.live (fun i => r.bid i + p i + survivorMark (i ∈ s)) := by
      apply Finset.sup'_congr r.live rfl
      intro i _
      simp only [survivorRaise, add_assoc]
    _ = _ := by simpa only [survivorAgrees, survivorPeak] using survivor_unit_gain r.slots r.live (fun i => r.bid i + p i) s

/-- Finite-pool energy change expressed exactly in terms of both surviving counts. -/
theorem survivor_energy_move (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ) (s : Set I) :
    survivorEnergy pos neg rp rm (survivorRaise p s) - survivorEnergy pos neg rp rm p =
      (pos.card : ℤ) * neg.card -
      ((survivorPool pos rp (-p) s).card : ℤ) * neg.card -
      ((survivorPool neg rm p sᶜ).card : ℤ) * pos.card := by
  simp only [survivorEnergy, positive_move, negative_move, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, survivorMark, Finset.sum_boole, survivorPool, Finset.sum_const, nsmul_one]
  ring

/-- An anchor bid of zero on both sides bounds the energy below on the
entire integer price lattice, including prices with nonzero anchor. -/
theorem survivor_energy_nonneg (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (t : I)
    (hp : ∀ e ∈ pos, t ∈ (rp e).slots ∧ (rp e).bid t = 0)
    (hm : ∀ e ∈ neg, t ∈ (rm e).slots ∧ (rm e).bid t = 0) (p : I → ℤ) :
    0 ≤ survivorEnergy pos neg rp rm p := by
  have hp' : (∑ _a ∈ pos, -p t) ≤ ∑ a ∈ pos, survivorPeak (rp a) (-p) := by
    apply Finset.sum_le_sum
    intro a ha
    have h := Finset.le_sup' (fun i => (rp a).bid i + (-p) i) (hp a ha).1
    simpa only [survivorPeak, (hp a ha).2, zero_add, Pi.neg_apply] using h
  have hm' : (∑ _b ∈ neg, p t) ≤ ∑ b ∈ neg, survivorPeak (rm b) p := by
    apply Finset.sum_le_sum
    intro b hb
    have h := Finset.le_sup' (fun i => (rm b).bid i + p i) (hm b hb).1
    simpa only [survivorPeak, (hm b hb).2, zero_add] using h
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hp' (Int.natCast_nonneg neg.card))
    (mul_le_mul_of_nonneg_left hm' (Int.natCast_nonneg pos.card))
  simp only [Finset.sum_const, nsmul_eq_mul] at hbound
  calc
    0 = (neg.card : ℤ) * (↑pos.card * -p t) + (pos.card : ℤ) * (↑neg.card * p t) := by ring
    _ ≤ _ := hbound

/-- The minimum is attained over all integer prices by the well-ordering
of the attained integer energies above zero. -/
theorem survivor_minimizer_exists (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (t : I)
    (hp : ∀ e ∈ pos, t ∈ (rp e).slots ∧ (rp e).bid t = 0)
    (hm : ∀ e ∈ neg, t ∈ (rm e).slots ∧ (rm e).bid t = 0) :
    ∃ p, ∀ q, survivorEnergy pos neg rp rm p ≤ survivorEnergy pos neg rp rm q := by
  let E := survivorEnergy pos neg rp rm
  have hb : ∃ b : ℤ, ∀ z : ℤ, (∃ p, E p = z) → b ≤ z :=
    ⟨0, fun _ ⟨p, he⟩ => he ▸ survivor_energy_nonneg pos neg rp rm t hp hm p⟩
  obtain ⟨z, ⟨p, hpz⟩, hz⟩ := Int.exists_least_of_bdd hb ⟨E 0, 0, rfl⟩
  exact ⟨p, fun q => le_trans hpz.le (hz _ ⟨q, rfl⟩)⟩

private theorem peak_add_const (r : SurvivorMenu I) (adjust : I → ℤ) (c : ℤ) :
    survivorPeak r (fun i => adjust i + c) = survivorPeak r adjust + c := by
  let f := fun z : ℤ => z + c
  change _ = f (r.slots.sup' r.live (fun i => r.bid i + adjust i))
  rw [Finset.apply_sup'_eq_sup'_comp r.live f (fun _ _ => (monotone_id.add_const c).map_max)]
  apply Finset.sup'_congr r.live rfl
  intro i _
  simp [f, add_assoc]

/-- Subtracting the anchor price from every price preserves energy. -/
theorem survivor_energy_center (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ) (t : I) :
    survivorEnergy pos neg rp rm (fun i => p i - p t) = survivorEnergy pos neg rp rm p := by
  have plus (a : A) : survivorPeak (rp a) (-(fun i => p i - p t)) =
      survivorPeak (rp a) (-p) + p t := by
    have adj : -(fun i => p i - p t) = fun i => (-p) i + p t := by
      funext i
      simp only [Pi.neg_apply]; ring
    rw [adj, peak_add_const]
  have minus (b : B) : survivorPeak (rm b) (fun i => p i - p t) =
      survivorPeak (rm b) p + -p t := peak_add_const _ _ _
  simp only [survivorEnergy, plus, minus, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Clip each centered price to the interval [-H,H]. -/
def survivorClip (H : ℤ) (p : I → ℤ) (i : I) : ℤ := min H (max (-H) (p i))

private theorem clipped_peaks (r : SurvivorMenu I) (t : I) (p : I → ℤ) (H : ℤ)
    (hH : 0 ≤ H) (ht : t ∈ r.slots) (hb : r.bid t = 0) (hp : p t = 0)
    (hu : ∀ i ∈ r.slots, r.bid i ≤ H) :
    survivorPeak r (-(survivorClip H p)) ≤ survivorPeak r (-p) ∧
    survivorPeak r (survivorClip H p) ≤ survivorPeak r p := by
  have anchor (v : I → ℤ) (hv : v t = 0) : 0 ≤ survivorPeak r v := by
    have h := Finset.le_sup' (fun i => r.bid i + v i) ht
    simpa only [survivorPeak, hb, hv, zero_add] using h
  have zpos := anchor (-p) (by simp only [Pi.neg_apply, hp, neg_zero])
  have zneg := anchor p hp
  constructor
  · apply Finset.sup'_le
    intro i hi
    have ub := hu i hi
    have hraw : r.bid i - p i ≤ survivorPeak r (-p) :=
      Finset.le_sup' (fun j => r.bid j + (-p) j) hi
    simp only [Pi.neg_apply]
    by_cases hh : H < p i
    · have hc : survivorClip H p i = H :=
        min_eq_left (hh.le.trans (le_max_right _ _))
      rw [hc]
      omega
    · have hc : p i ≤ survivorClip H p i := le_min (le_of_not_gt hh) (le_max_right _ _)
      omega
  · apply Finset.sup'_le
    intro i hi
    have ub := hu i hi
    have hraw : r.bid i + p i ≤ survivorPeak r p :=
      Finset.le_sup' (fun j => r.bid j + p j) hi
    by_cases hl : p i < -H
    · have hc : survivorClip H p i = -H := by
        simp only [survivorClip, max_eq_left hl.le, min_eq_right (show -H ≤ H by omega)]
      rw [hc]
      omega
    · have hc : survivorClip H p i ≤ p i := by
        dsimp only [survivorClip]
        rw [max_eq_right (le_of_not_gt hl)]
        exact min_le_right _ _
      omega

/-- At least one global integer minimizer has zero anchor price and fits
the same symmetric box as the normalized bids. Only an upper bound on
each within-support bid is needed. -/
theorem survivor_bounded_minimizer (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (t : I) (H : ℤ) (hH : 0 ≤ H)
    (hp : ∀ e ∈ pos, t ∈ (rp e).slots ∧ (rp e).bid t = 0)
    (hm : ∀ e ∈ neg, t ∈ (rm e).slots ∧ (rm e).bid t = 0)
    (up : ∀ e ∈ pos, ∀ i ∈ (rp e).slots, (rp e).bid i ≤ H)
    (um : ∀ e ∈ neg, ∀ i ∈ (rm e).slots, (rm e).bid i ≤ H) :
    ∃ p : I → ℤ, p t = 0 ∧ (∀ i, -H ≤ p i ∧ p i ≤ H) ∧
      ∀ q, survivorEnergy pos neg rp rm p ≤ survivorEnergy pos neg rp rm q := by
  obtain ⟨p, hmin⟩ := survivor_minimizer_exists pos neg rp rm t hp hm
  let y := fun i => p i - p t
  have hy : y t = 0 := sub_self _
  have hp' := Finset.sum_le_sum (s := pos) (fun e he =>
    (clipped_peaks (rp e) t y H hH (hp e he).1 (hp e he).2 hy (up e he)).1)
  have hm' := Finset.sum_le_sum (s := neg) (fun e he =>
    (clipped_peaks (rm e) t y H hH (hm e he).1 (hm e he).2 hy (um e he)).2)
  have he := add_le_add (mul_le_mul_of_nonneg_left hp' (Int.natCast_nonneg neg.card))
    (mul_le_mul_of_nonneg_left hm' (Int.natCast_nonneg pos.card))
  have hc : survivorEnergy pos neg rp rm (survivorClip H y) ≤ survivorEnergy pos neg rp rm p :=
    he.trans (survivor_energy_center pos neg rp rm p t).le
  refine ⟨survivorClip H y, ?_, ?_, fun q => hc.trans (hmin q)⟩
  · simp only [survivorClip, hy, max_eq_right (show -H ≤ 0 by omega), min_eq_right hH]
  · intro i
    exact ⟨le_min (by omega) (le_max_left _ _), min_le_left _ _⟩

/-- At any integer minimizer the two retained fractions sum to at most one,
stated without division. -/
theorem survivor_count_cut (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ)
    (hmin : ∀ q, survivorEnergy pos neg rp rm p ≤ survivorEnergy pos neg rp rm q)
    (s : Set I) :
    (survivorPool pos rp (-p) s).card * neg.card +
      (survivorPool neg rm p sᶜ).card * pos.card ≤ pos.card * neg.card := by
  have hd := sub_nonneg.mpr (hmin (survivorRaise p s))
  rw [survivor_energy_move] at hd
  have h : ((survivorPool pos rp (-p) s).card : ℤ) * neg.card +
      ((survivorPool neg rm p sᶜ).card : ℤ) * pos.card ≤ (pos.card : ℤ) * neg.card := by omega
  exact_mod_cast h

/-- Weighted count separation decreases the product by a factor of four,
including a query for which one of the pools becomes empty. -/
theorem survivor_quarter_product {p m x y : ℕ} (hp : 0 < p) (hm : 0 < m)
    (h : x * m + y * p ≤ p * m) : 4 * (x * y) ≤ p * m := by
  have ham (u v : ℕ) : 4 * u * v ≤ (u + v) ^ 2 := by
    have hreal (a b : ℤ) : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    exact_mod_cast hreal u v
  have hmul : (4 * (x * y)) * (p * m) ≤ (p * m) * (p * m) := calc
    _ = 4 * (x * m) * (y * p) := by ring
    _ ≤ (x * m + y * p) ^ 2 := ham _ _
    _ ≤ (p * m) ^ 2 := Nat.pow_le_pow_left h 2
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hp hm)

/-- The price is chosen before the entire reply; optional slots and
ties are allowed on every row of both pools. -/
theorem survivor_balancing_price (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (t : I)
    (hp : ∀ e ∈ pos, t ∈ (rp e).slots ∧ (rp e).bid t = 0)
    (hm : ∀ e ∈ neg, t ∈ (rm e).slots ∧ (rm e).bid t = 0)
    (hpos : 0 < pos.card) (hneg : 0 < neg.card) :
    ∃ p : I → ℤ, ∀ s : Set I,
      4 * ((survivorPool pos rp (-p) s).card * (survivorPool neg rm p sᶜ).card) ≤
        pos.card * neg.card := by
  obtain ⟨p, hmin⟩ := survivor_minimizer_exists pos neg rp rm t hp hm
  exact ⟨p, fun s => survivor_quarter_product hpos hneg (survivor_count_cut pos neg rp rm p hmin s)⟩

/-- Repeated integer contractions cannot support two nonempty pools longer
than the logarithm of the initial product. -/
theorem survivor_trace_product (p m : ℕ → ℕ) (k : ℕ)
    (hs : ∀ j < k, 4 * (p (j+1) * m (j+1)) ≤ p j * m j) :
    4 ^ k * (p k * m k) ≤ p 0 * m 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = 4 ^ k * (4 * (p (k + 1) * m (k + 1))) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 4 ^ k * (p k * m k) := Nat.mul_le_mul_left _ (hs k (by omega))
      _ ≤ _ := ih fun j hj => hs j (by omega)

/-- There are exactly `2R` choices per non-anchor coordinate in the
relaxed anchored pool: absence or one of `2R-1` integer differences. -/
theorem survivor_anchored_count (n R : ℕ) (hr : 0 < R) :
    Fintype.card (Fin n → Option (Fin (2 * R - 1))) = (2 * R) ^ n := by
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

/-- If both pools have at most `(2R)^n` entries and `2R ≤ 2^bits`,
at most `n*bits+1` unit-price tests suffice. Here `n` counts only the
non-anchor coordinates. -/
theorem survivor_bit_round_bound (p m : ℕ → ℕ) (n R bits : ℕ)
    (hb : 2 * R ≤ 2 ^ bits) (hp : p 0 ≤ (2 * R) ^ n) (hm : m 0 ≤ (2 * R) ^ n)
    (hs : ∀ j < n * bits + 1, 4 * (p (j+1) * m (j+1)) ≤ p j * m j) :
    p (n * bits + 1) = 0 ∨ m (n * bits + 1) = 0 := by
  have hinit : p 0 * m 0 ≤ 4 ^ (n * bits) := calc
    _ ≤ (2 ^ bits) ^ n * (2 ^ bits) ^ n :=
      Nat.mul_le_mul (hp.trans (Nat.pow_le_pow_left hb _)) (hm.trans (Nat.pow_le_pow_left hb _))
    _ = _ := by rw [← pow_mul, Nat.mul_comm bits n, ← mul_pow]; norm_num
  have hupper := (survivor_trace_product p m _ hs).trans hinit
  apply Nat.mul_eq_zero.mp
  by_contra hzero
  have hpos := Nat.pos_of_ne_zero hzero
  have hlower : 4 ^ (n * bits + 1) ≤ 4 ^ (n * bits + 1) *
      (p (n * bits + 1) * m (n * bits + 1)) := by
    simpa using Nat.mul_le_mul_left (4 ^ (n * bits + 1)) hpos
  have hlt : 4 ^ (n * bits) < (4 : ℕ) ^ (n * bits + 1) :=
    pow_lt_pow_right₀ (by decide) (by omega)
  exact (not_le.mpr hlt) (hlower.trans hupper)

/-- An adaptive strategy chooses each integer price before seeing its reply.
Either empty pool closes the target. -/
def survivorResolves (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) :
    ℕ → Finset A → Finset B → Prop
  | 0, pos, neg => pos = ∅ ∨ neg = ∅
  | k + 1, pos, neg => pos = ∅ ∨ neg = ∅ ∨ ∃ p : I → ℤ, ∀ s : Set I,
      survivorResolves rp rm k (survivorPool pos rp (-p) s) (survivorPool neg rm p sᶜ)

/-- For any anchored pools the fully adaptive strategy exists whenever the
initial product is strictly less than 4^k, with no assumptions on future replies. -/
theorem survivor_strategy (k : ℕ) (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (t : I)
    (hp : ∀ e ∈ pos, t ∈ (rp e).slots ∧ (rp e).bid t = 0)
    (hm : ∀ e ∈ neg, t ∈ (rm e).slots ∧ (rm e).bid t = 0)
    (hsize : pos.card * neg.card < 4 ^ k) : survivorResolves rp rm k pos neg := by
  induction k generalizing pos neg with
  | zero =>
    have he : pos.card * neg.card = 0 := by simpa using hsize
    simpa only [survivorResolves, ← Finset.card_eq_zero] using Nat.mul_eq_zero.mp he
  | succ k ih =>
    by_cases ep : pos = ∅
    · exact Or.inl ep
    by_cases em : neg = ∅
    · exact Or.inr (Or.inl em)
    obtain ⟨p, hstep⟩ := survivor_balancing_price pos neg rp rm t hp hm
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ep))
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr em))
    refine Or.inr (Or.inr ⟨p, fun s => ?_⟩)
    apply ih
    · exact fun e he => hp e (Finset.mem_filter.mp he).1
    · exact fun e he => hm e (Finset.mem_filter.mp he).1
    · have bound := lt_of_le_of_lt (hstep s) hsize
      rw [pow_succ, Nat.mul_comm (4 ^ k) 4] at bound
      exact Nat.lt_of_mul_lt_mul_left bound

/-- Per target, an integer strategy resolves arbitrary replies within
floor(log2((2R)^n))+1 queries whenever each starting pool has at most
(2R)^n rows. The n non-anchor coordinates can have optional support. -/
theorem survivor_strategy_log_rounds (n R : ℕ) (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (t : I)
    (hp : ∀ e ∈ pos, t ∈ (rp e).slots ∧ (rp e).bid t = 0)
    (hm : ∀ e ∈ neg, t ∈ (rm e).slots ∧ (rm e).bid t = 0)
    (sp : pos.card ≤ (2 * R) ^ n) (sm : neg.card ≤ (2 * R) ^ n) :
    survivorResolves rp rm (((2 * R) ^ n).log2 + 1) pos neg := by
  apply survivor_strategy _ _ _ _ _ t hp hm
  let H := (2 * R) ^ n
  have hlt := Nat.lt_log2_self (n := H)
  calc
    pos.card * neg.card ≤ H * H := Nat.mul_le_mul sp sm
    _ < (2 ^ (H.log2 + 1)) * (2 ^ (H.log2 + 1)) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    _ = _ := by rw [← mul_pow]; norm_num [H]

end
end LPBounds
