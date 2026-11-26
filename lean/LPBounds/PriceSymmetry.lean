import LPBounds.SurvivorMarket
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-! Coordinate symmetries of the single-anchor survivor market, including
    optional coordinates and ties. -/

namespace LPBounds
noncomputable section
open Finset
open scoped BigOperators
open Classical

variable {I A B : Type*}

private theorem peak_lower (r : SurvivorMenu I) (p : I → ℤ) {i : I} (hi : i ∈ r.slots) :
    r.bid i + p i ≤ survivorPeak r p := Finset.le_sup' (fun j => r.bid j + p j) hi

/-- Lattice submodularity of the maximum utility of a finite menu. -/
theorem priceSymmetry_peak_submodular (r : SurvivorMenu I) (p q : I → ℤ) :
    survivorPeak r (p ⊓ q) + survivorPeak r (p ⊔ q) ≤
      survivorPeak r p + survivorPeak r q := by
  have lower : survivorPeak r (p ⊓ q) ≤ min (survivorPeak r p) (survivorPeak r q) := by
    apply Finset.sup'_le
    intro i hi
    have hp := peak_lower r p hi
    have hq := peak_lower r q hi
    change r.bid i + min (p i) (q i) ≤ _
    omega
  have upper : survivorPeak r (p ⊔ q) ≤ max (survivorPeak r p) (survivorPeak r q) := by
    apply Finset.sup'_le
    intro i hi
    have hp := peak_lower r p hi
    have hq := peak_lower r q hi
    change r.bid i + max (p i) (q i) ≤ _
    omega
  omega

/-- The positive rows use negative prices, which interchange meet and join.
    Their contribution is still submodular. -/
theorem priceSymmetry_energy_submodular (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p q : I → ℤ) :
    survivorEnergy pos neg rp rm (p ⊓ q) + survivorEnergy pos neg rp rm (p ⊔ q) ≤
      survivorEnergy pos neg rp rm p + survivorEnergy pos neg rp rm q := by
  have hi : -(p ⊓ q) = (-p ⊔ -q) := by
    funext i
    change -min (p i) (q i) = max (-(p i)) (-(q i))
    omega
  have hu : -(p ⊔ q) = (-p ⊓ -q) := by
    funext i
    change -max (p i) (q i) = min (-(p i)) (-(q i))
    omega
  have posSteps := Finset.sum_le_sum (s := pos)
    (fun a _ => priceSymmetry_peak_submodular (rp a) (-p) (-q))
  have negSteps := Finset.sum_le_sum (s := neg)
    (fun b _ => priceSymmetry_peak_submodular (rm b) p q)
  simp only [sum_add_distrib] at posSteps negSteps
  have hp := mul_le_mul_of_nonneg_left posSteps (Int.natCast_nonneg neg.card)
  have hm := mul_le_mul_of_nonneg_left negSteps (Int.natCast_nonneg pos.card)
  simp only [survivorEnergy, hi, hu]
  linarith only [hp, hm]

/-- A finite price box closed under meet and join has a componentwise least
    minimizer. Choosing the minimizer of the sum of coordinates selects it. -/
theorem priceSymmetry_least_minimizer [Fintype I] (box : Finset (I → ℤ))
    (ne : box.Nonempty) (E : (I → ℤ) → ℤ)
    (hinf : ∀ p ∈ box, ∀ q ∈ box, p ⊓ q ∈ box)
    (hsup : ∀ p ∈ box, ∀ q ∈ box, p ⊔ q ∈ box)
    (submod : ∀ p q, E (p ⊓ q) + E (p ⊔ q) ≤ E p + E q) :
    ∃ p ∈ box, (∀ q ∈ box, E p ≤ E q) ∧ (∀ q ∈ box, E q = E p → p ≤ q) := by
  obtain ⟨w, hw, best⟩ := box.exists_min_image E ne
  let M := box.filter (fun q => E q = E w)
  have hwM : w ∈ M := Finset.mem_filter.mpr ⟨hw, rfl⟩
  obtain ⟨p, hpM, secondary⟩ := M.exists_min_image (fun q : I → ℤ => ∑ i, q i) ⟨w, hwM⟩
  obtain ⟨hp, hpE⟩ := Finset.mem_filter.mp hpM
  refine ⟨p, hp, fun q hq => hpE.trans_le (best q hq), ?_⟩
  intro q hq eq i
  have cap := hinf p hp q hq
  have cup := hsup p hp q hq
  have bound := submod p q
  have lo := best _ cap
  have hi := best _ cup
  have equal : E (p ⊓ q) = E w := by omega
  have small := secondary (p ⊓ q) (Finset.mem_filter.mpr ⟨cap, equal⟩)
  by_contra! h
  have strict : (∑ j, (p ⊓ q) j) < ∑ j, p j := by
    apply Finset.sum_lt_sum
    · intro j _
      exact min_le_left _ _
    · exact ⟨i, mem_univ _, lt_of_le_of_lt (min_le_right _ _) h⟩
  omega

/-- Any permutation preserving the box and the market fixes its least
    minimizer. Both directions of the box membership test are explicit. -/
theorem priceSymmetry_fixed (box : Finset (I → ℤ)) (E : (I → ℤ) → ℤ) (p : I → ℤ)
    (hp : p ∈ box) (least : ∀ q ∈ box, E q = E p → p ≤ q) (σ : Equiv.Perm I)
    (boxσ : ∀ q, (q ∘ σ) ∈ box ↔ q ∈ box)
    (energyσ : ∀ q, E (q ∘ σ) = E q) : p ∘ σ = p := by
  have under : (p ∘ σ.symm) ∘ σ = p := by ext; simp
  have h₁ := least _ ((boxσ p).2 hp) (energyσ p)
  have h₂ := least (p ∘ σ.symm) ((boxσ _).1 (by rw [under]; exact hp))
    ((energyσ _).symm.trans (congrArg E under))
  funext i
  have l := h₁ i
  have h := h₂ (σ i)
  simpa [Function.comp_apply] using le_antisymm (by simpa using h : p (σ i) ≤ p i) l

/-- At empty history both sides have the same menus. For each row the
    sum of the two maximum utilities is minimized at zero. -/
theorem priceSymmetry_peak_at_zero (r : SurvivorMenu I) (p : I → ℤ) :
    survivorPeak r 0 + survivorPeak r 0 ≤ survivorPeak r (-p) + survivorPeak r p := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' r.live (fun j => r.bid j + (0 : I → ℤ) j)
  have hp := peak_lower r p hi
  have hn := peak_lower r (-p) hi
  change survivorPeak r 0 = r.bid i + 0 at he
  simp only [Pi.neg_apply] at hn
  omega

/-- A concrete integer demand word. The distinguished coordinate is
    none, every ordinary coordinate may be absent, and present bids are
    shifted by the radius H = R-1. -/
def priceSymmetryRow [Fintype I] (H : ℕ) (x : I → Option (Fin (2*H+1))) :
    SurvivorMenu (Option I) where
  slots := Finset.univ.filter (fun i : Option I => i.elim True (fun j => (x j).isSome))
  live := ⟨none, by simp⟩
  bid := fun i => i.elim 0 (fun j => (x j).elim 0 (fun k => (k.val : ℤ) - H))

/-- In the full pool the two-slot menu with both bids zero contributes a
    strict gap whenever the corresponding non-anchor price is nonzero. -/
theorem priceSymmetry_first_unique {I : Type*} [Fintype I] (H : ℕ)
    (p : Option I → ℤ) (anchor : p none = 0) (hp : p ≠ 0) :
    survivorEnergy univ univ (priceSymmetryRow (I := I) H) (priceSymmetryRow H) 0 <
      survivorEnergy univ univ (priceSymmetryRow H) (priceSymmetryRow H) p := by
  classical
  have ex : ∃ j : I, p (some j) ≠ 0 := by
    by_contra! hall
    apply hp
    funext i
    cases i with
    | none => exact anchor
    | some j => exact hall j
  obtain ⟨j, hj⟩ := ex
  let z : Fin (2*H+1) := ⟨H, by omega⟩
  let x : I → Option (Fin (2*H+1)) := fun k => if k = j then some z else none
  let r := priceSymmetryRow H x
  have zero (i : Option I) : r.bid i = 0 := by
    cases i with
    | none => rfl
    | some k => by_cases hk : k = j <;> simp [r, priceSymmetryRow, x, hk, z]
  have live₁ : none ∈ r.slots := by simp [r, priceSymmetryRow]
  have live₂ : some j ∈ r.slots := by simp [r, priceSymmetryRow, x]
  have zeroPeak : survivorPeak r 0 = 0 := by
    apply le_antisymm
    · apply Finset.sup'_le; intro i hi; simp [zero]
    · simpa [zero] using peak_lower r (0 : Option I → ℤ) live₁
  have sep : survivorPeak r 0 + survivorPeak r 0 < survivorPeak r (-p) + survivorPeak r p := by
    have hp₁ := peak_lower r p live₁
    have hp₂ := peak_lower r p live₂
    have hm₁ := peak_lower r (-p) live₁
    have hm₂ := peak_lower r (-p) live₂
    simp only [zero, zero_add, Pi.neg_apply, anchor] at hp₁ hp₂ hm₁ hm₂
    omega
  let rows := priceSymmetryRow (I := I) H
  have summed : (∑ y, (survivorPeak (rows y) 0 + survivorPeak (rows y) 0)) <
      ∑ y, (survivorPeak (rows y) (-p) + survivorPeak (rows y) p) := by
    apply Finset.sum_lt_sum
    · intro y _; exact priceSymmetry_peak_at_zero _ p
    · exact ⟨x, mem_univ _, sep⟩
  simp only [sum_add_distrib] at summed
  have count : 0 < ((univ : Finset (I → Option (Fin (2*H+1)))).card : ℤ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, mem_univ _⟩ :
      0 < (univ : Finset (I → Option (Fin (2*H+1)))).card)
  simpa only [survivorEnergy, neg_zero, ← mul_add, rows] using
    (mul_lt_mul_of_pos_left summed count)

section Histories

variable [Fintype I]

private theorem row_slots_reindex (σ : Equiv.Perm I) {H : ℕ}
    (w : I → Option (Fin (2*H+1))) (i : Option I) :
    i ∈ (priceSymmetryRow H (w ∘ σ)).slots ↔ σ.optionCongr i ∈ (priceSymmetryRow H w).slots := by
  cases i <;> simp [priceSymmetryRow, Equiv.optionCongr]

private theorem row_bid_reindex (σ : Equiv.Perm I) {H : ℕ}
    (w : I → Option (Fin (2*H+1))) (i : Option I) :
    (priceSymmetryRow H (w ∘ σ)).bid i = (priceSymmetryRow H w).bid (σ.optionCongr i) := by
  cases i <;> rfl

private theorem row_peak_reindex (σ : Equiv.Perm I) {H : ℕ}
    (w : I → Option (Fin (2*H+1))) (p : Option I → ℤ) :
    survivorPeak (priceSymmetryRow H (w ∘ σ)) (p ∘ σ.optionCongr) =
      survivorPeak (priceSymmetryRow H w) p := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    simpa only [row_bid_reindex, Function.comp_apply] using
      peak_lower (priceSymmetryRow H w) p ((row_slots_reindex σ w i).mp hi)
  · apply Finset.sup'_le
    intro j hj
    obtain ⟨i, rfl⟩ := σ.optionCongr.surjective j
    simpa only [row_bid_reindex, Function.comp_apply] using
      peak_lower (priceSymmetryRow H (w ∘ σ)) (p ∘ σ.optionCongr) ((row_slots_reindex σ w i).mpr hj)

private theorem row_agrees_reindex (σ : Equiv.Perm I) {H : ℕ}
    (w : I → Option (Fin (2*H+1))) (p : Option I → ℤ) (g : Set (Option I)) :
    survivorAgrees (priceSymmetryRow H (w ∘ σ)) (p ∘ σ.optionCongr) (σ.optionCongr ⁻¹' g) ↔
      survivorAgrees (priceSymmetryRow H w) p g := by
  constructor
  · intro accepted j hj top
    obtain ⟨i, rfl⟩ := σ.optionCongr.surjective j
    exact accepted i ((row_slots_reindex σ w i).mpr hj)
      (by simpa only [row_peak_reindex, row_bid_reindex, Function.comp_apply] using top)
  · intro accepted i hi top
    exact accepted _ ((row_slots_reindex σ w i).mp hi)
      (by simpa only [row_peak_reindex, row_bid_reindex, Function.comp_apply] using top)

/-- A history contains signed price adjustments and the coordinates
    carrying the candidate side's label. -/
abbrev PriceSymmetryHistory (I : Type*) := List ((Option I → ℤ) × Set (Option I))

/-- Coordinates permuted within one history class preserve each previous
    price and each previous good-label set. -/
def priceSymmetryPreserves (σ : Equiv.Perm I) (hist : PriceSymmetryHistory I) : Prop :=
  ∀ a ∈ hist, a.1 ∘ σ.optionCongr = a.1 ∧ σ.optionCongr ⁻¹' a.2 = a.2

def priceSymmetryHistoryPool (H : ℕ) (hist : PriceSymmetryHistory I) :
    Finset (I → Option (Fin (2*H+1))) :=
  univ.filter (fun w => ∀ a ∈ hist, survivorAgrees (priceSymmetryRow H w) a.1 a.2)

/-- Preserving the realized history permutes the actual surviving words,
    including on price comparisons with ties. -/
theorem priceSymmetry_history_reindex (σ : Equiv.Perm I) {H : ℕ}
    (w : I → Option (Fin (2*H+1))) (hist : PriceSymmetryHistory I)
    (hs : priceSymmetryPreserves σ hist) :
    w ∘ σ ∈ priceSymmetryHistoryPool H hist ↔ w ∈ priceSymmetryHistoryPool H hist := by
  simp only [priceSymmetryHistoryPool, mem_filter, mem_univ, true_and]
  have each (a) (ha : a ∈ hist) :
      survivorAgrees (priceSymmetryRow H (w ∘ σ)) a.1 a.2 ↔
        survivorAgrees (priceSymmetryRow H w) a.1 a.2 := by
    have h := row_agrees_reindex σ w a.1 a.2
    rw [(hs a ha).1, (hs a ha).2] at h
    exact h
  exact ⟨fun h a ha => (each a ha).mp (h a ha), fun h a ha => (each a ha).mpr (h a ha)⟩

private theorem history_sum_invariant (σ : Equiv.Perm I) (H : ℕ) (hist : PriceSymmetryHistory I)
    (hs : priceSymmetryPreserves σ hist) (q : Option I → ℤ) :
    (∑ w ∈ priceSymmetryHistoryPool H hist, survivorPeak (priceSymmetryRow H w) (q ∘ σ.optionCongr)) =
      ∑ w ∈ priceSymmetryHistoryPool H hist, survivorPeak (priceSymmetryRow H w) q := by
  classical
  let S := priceSymmetryHistoryPool H hist
  let words : Equiv.Perm (I → Option (Fin (2*H+1))) := σ.symm.arrowCongr (Equiv.refl _)
  have words_apply (w : I → Option (Fin (2*H+1))) : words w = w ∘ σ := rfl
  let f := fun w => survivorPeak (priceSymmetryRow H w) (q ∘ σ.optionCongr)
  have maps : S.map words.toEmbedding = S := by
    ext w
    obtain ⟨x,rfl⟩ := words.surjective w
    rw [Finset.mem_map_equiv]
    change words.symm (words x) ∈ S ↔ words x ∈ S
    rw [Equiv.symm_apply_apply, words_apply]
    exact (priceSymmetry_history_reindex σ x hist hs).symm
  calc
    _ = ∑ w ∈ S.map words.toEmbedding, f w := by rw [maps]
    _ = ∑ w ∈ S, f (words w) := by rw [Finset.sum_map]; rfl
    _ = _ := Finset.sum_congr rfl fun w _ => by
      simpa only [f, words_apply] using row_peak_reindex σ w q

/-- Simultaneous symmetry of the positive and negative histories gives
    an exact invariant of the stage-sixteen price objective at every quote. -/
theorem priceSymmetry_history_energy (H : ℕ) (pos neg : PriceSymmetryHistory I)
    (σ : Equiv.Perm I) (hp : priceSymmetryPreserves σ pos) (hn : priceSymmetryPreserves σ neg)
    (q : Option I → ℤ) :
    let E := survivorEnergy (priceSymmetryHistoryPool H pos) (priceSymmetryHistoryPool H neg)
      (priceSymmetryRow H) (priceSymmetryRow H)
    E (q ∘ σ.optionCongr) = E q := by
  dsimp only
  unfold survivorEnergy
  have eq : -(q ∘ σ.optionCongr) = (-q) ∘ σ.optionCongr := rfl
  rw [eq, history_sum_invariant σ H pos hp (-q), history_sum_invariant σ H neg hn q]

/-- All bounded integer quotes with distinguished price fixed to zero. -/
def priceSymmetryBox (I : Type*) [Fintype I] (H : ℕ) : Finset (Option I → ℤ) :=
  (Fintype.piFinset (fun _ : Option I => Finset.Icc (-(H : ℤ)) H)).filter (fun q => q none = 0)

private theorem mem_symmetry_box (q : Option I → ℤ) (H : ℕ) :
    q ∈ priceSymmetryBox I H ↔ (∀ i, -(H : ℤ) ≤ q i ∧ q i ≤ H) ∧ q none = 0 := by
  simp [priceSymmetryBox, Fintype.mem_piFinset]

/-- For any actual list of signed prices and responses for the two sides,
    there exists a least optimal integer quote. Every permutation within
    a common price-and-label class fixes that quote. -/
theorem priceSymmetry_history_quote (H : ℕ) (pos neg : PriceSymmetryHistory I) :
    let E := survivorEnergy (priceSymmetryHistoryPool H pos) (priceSymmetryHistoryPool H neg)
      (priceSymmetryRow H) (priceSymmetryRow H)
    ∃ p ∈ priceSymmetryBox I H, (∀ q ∈ priceSymmetryBox I H, E p ≤ E q) ∧
      (∀ q ∈ priceSymmetryBox I H, E q = E p → p ≤ q) ∧
      ∀ σ : Equiv.Perm I, priceSymmetryPreserves σ pos → priceSymmetryPreserves σ neg →
        p ∘ σ.optionCongr = p := by
  dsimp only
  have nonempty : (priceSymmetryBox I H).Nonempty :=
    ⟨0, (mem_symmetry_box 0 H).mpr (by simp)⟩
  have meet (p) (hp : p ∈ priceSymmetryBox I H) (q) (hq : q ∈ priceSymmetryBox I H) :
      p ⊓ q ∈ priceSymmetryBox I H := by
    obtain ⟨pa, pb⟩ := (mem_symmetry_box p H).mp hp
    obtain ⟨qa, qb⟩ := (mem_symmetry_box q H).mp hq
    apply (mem_symmetry_box _ _).mpr
    exact ⟨fun i => ⟨le_min (pa i).1 (qa i).1, (min_le_left ..).trans (pa i).2⟩,
      by simp [Pi.inf_apply, pb, qb]⟩
  have join (p) (hp : p ∈ priceSymmetryBox I H) (q) (hq : q ∈ priceSymmetryBox I H) :
      p ⊔ q ∈ priceSymmetryBox I H := by
    obtain ⟨pa, pb⟩ := (mem_symmetry_box p H).mp hp
    obtain ⟨qa, qb⟩ := (mem_symmetry_box q H).mp hq
    apply (mem_symmetry_box _ _).mpr
    exact ⟨fun i => ⟨(pa i).1.trans (le_max_left ..), max_le (pa i).2 (qa i).2⟩,
      by simp [Pi.sup_apply, pb, qb]⟩
  obtain ⟨p, hp, best, least⟩ := priceSymmetry_least_minimizer _ nonempty _ meet join
    (priceSymmetry_energy_submodular (priceSymmetryHistoryPool H pos) (priceSymmetryHistoryPool H neg)
      (priceSymmetryRow H) (priceSymmetryRow H))
  refine ⟨p, hp, best, least, fun σ a b => priceSymmetry_fixed _ _ p hp least σ.optionCongr ?_
    (priceSymmetry_history_energy H pos neg σ a b)⟩
  intro q
  simp only [mem_symmetry_box, Function.comp_apply]
  constructor
  · intro h
    exact ⟨fun i => by obtain ⟨j, rfl⟩ := σ.optionCongr.surjective i; exact h.1 j, h.2⟩
  · intro h
    exact ⟨fun i => h.1 (σ.optionCongr i), h.2⟩

/-- A raw record stores the price and the set of positive replies. -/
def priceSymmetryPositive (hist : PriceSymmetryHistory I) : PriceSymmetryHistory I :=
  hist.map (fun e => (-e.1, e.2))

def priceSymmetryNegative (hist : PriceSymmetryHistory I) : PriceSymmetryHistory I :=
  hist.map (fun e => (e.1, e.2ᶜ))

omit [Fintype I] in
private theorem signed_preserves (σ : Equiv.Perm I) (hist : PriceSymmetryHistory I)
    (hs : priceSymmetryPreserves σ hist) :
    priceSymmetryPreserves σ (priceSymmetryPositive hist) ∧
      priceSymmetryPreserves σ (priceSymmetryNegative hist) := by
  constructor
  · intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact ⟨congrArg Neg.neg (hs e he).1, (hs e he).2⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact ⟨(hs e he).1, congrArg (fun s : Set (Option I) => sᶜ) (hs e he).2⟩

/-- Select the least minimizer, which is independent of any ordering
    used to resolve ties between coordinates. -/
def priceSymmetryCanonical (H : ℕ) (hist : PriceSymmetryHistory I) : Option I → ℤ :=
  Classical.choose (priceSymmetry_history_quote H (priceSymmetryPositive hist) (priceSymmetryNegative hist))

private theorem canonical_fixed (H : ℕ) (hist : PriceSymmetryHistory I) (σ : Equiv.Perm I)
    (hs : priceSymmetryPreserves σ hist) :
    priceSymmetryCanonical H hist ∘ σ.optionCongr = priceSymmetryCanonical H hist := by
  have spec := Classical.choose_spec
    (priceSymmetry_history_quote H (priceSymmetryPositive hist) (priceSymmetryNegative hist))
  exact spec.2.2.2 σ (signed_preserves σ hist hs).1 (signed_preserves σ hist hs).2

/-- Stage sixteen's clipping result gives a global optimum inside our
    anchored box. Hence the canonical optimizer balances against all
    integer prices, including unit moves outside its own box. -/
theorem priceSymmetry_canonical_global (H : ℕ) (hist : PriceSymmetryHistory I) (q : Option I → ℤ) :
    let E := survivorEnergy (priceSymmetryHistoryPool H (priceSymmetryPositive hist))
      (priceSymmetryHistoryPool H (priceSymmetryNegative hist)) (priceSymmetryRow H) (priceSymmetryRow H)
    E (priceSymmetryCanonical H hist) ≤ E q := by
  let row := priceSymmetryRow (I := I) H
  have anchor (w) : none ∈ (row w).slots ∧ (row w).bid none = 0 := by
    simp [row, priceSymmetryRow]
  have bound (w) (i : Option I) : (row w).bid i ≤ H := by
    cases i with
    | none => simp [row, priceSymmetryRow]
    | some i =>
      cases h : w i with
      | none => simp [row, priceSymmetryRow, h]
      | some k =>
        have top := k.isLt
        simp only [row, priceSymmetryRow, Option.elim_some, h]
        omega
  let pos := priceSymmetryHistoryPool H (priceSymmetryPositive hist)
  let neg := priceSymmetryHistoryPool H (priceSymmetryNegative hist)
  obtain ⟨p, ha, hb, opt⟩ := survivor_bounded_minimizer pos neg row row none H (by omega)
    (fun e _ => anchor e) (fun e _ => anchor e) (fun e _ i _ => bound e i) (fun e _ i _ => bound e i)
  have spec := Classical.choose_spec
    (priceSymmetry_history_quote H (priceSymmetryPositive hist) (priceSymmetryNegative hist))
  exact (spec.2.1 p ((mem_symmetry_box p H).mpr ⟨hb, ha⟩)).trans (opt q)

private theorem cons_pool (H : ℕ) (hist : PriceSymmetryHistory I) (p : Option I → ℤ)
    (g : Set (Option I)) :
    priceSymmetryHistoryPool H ((p, g) :: hist) =
      survivorPool (priceSymmetryHistoryPool H hist) (priceSymmetryRow H) p g := by
  ext w
  simp [priceSymmetryHistoryPool, survivorPool, and_comm]

/-- Whatever the next labels are, the explicitly chosen canonical price
    leaves at most a quarter of the previous candidate pairs. -/
theorem priceSymmetry_canonical_quarter (H : ℕ) (hist : PriceSymmetryHistory I)
    (g : Set (Option I)) :
    let P := fun h : PriceSymmetryHistory I => priceSymmetryHistoryPool H (priceSymmetryPositive h)
    let M := fun h : PriceSymmetryHistory I => priceSymmetryHistoryPool H (priceSymmetryNegative h)
    let next := (priceSymmetryCanonical H hist, g) :: hist
    4 * ((P next).card * (M next).card) ≤ (P hist).card * (M hist).card := by
  let pos := priceSymmetryHistoryPool H (priceSymmetryPositive hist)
  let neg := priceSymmetryHistoryPool H (priceSymmetryNegative hist)
  let row := priceSymmetryRow (I := I) H
  let p := priceSymmetryCanonical H hist
  change 4 * ((priceSymmetryHistoryPool H ((-p, g) :: priceSymmetryPositive hist)).card *
    (priceSymmetryHistoryPool H ((p, gᶜ) :: priceSymmetryNegative hist)).card) ≤ pos.card * neg.card
  rw [cons_pool, cons_pool]
  change 4 * ((survivorPool pos row (-p) g).card * (survivorPool neg row p gᶜ).card) ≤ pos.card * neg.card
  by_cases hp : pos.card = 0
  · rw [Finset.card_eq_zero.mp hp]
    simp [survivorPool]
  by_cases hm : neg.card = 0
  · rw [Finset.card_eq_zero.mp hm]
    simp [survivorPool]
  exact survivor_quarter_product (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hm)
    (survivor_count_cut pos neg row row p (priceSymmetry_canonical_global H hist) g)

/-- The procedure's canonical quote on its first call is exactly zero. -/
theorem priceSymmetry_empty_quote (H : ℕ) :
    priceSymmetryCanonical (I := I) H [] = 0 := by
  classical
  let p := priceSymmetryCanonical (I := I) H []
  by_contra hp
  have hz : (0 : Option I → ℤ) ∈ priceSymmetryBox I H := (mem_symmetry_box 0 H).mpr (by simp)
  have spec := Classical.choose_spec (priceSymmetry_history_quote H
    (priceSymmetryPositive ([] : PriceSymmetryHistory I)) (priceSymmetryNegative []))
  have bx : p ∈ priceSymmetryBox I H := spec.1
  have strict := priceSymmetry_first_unique H p ((mem_symmetry_box p H).mp bx).2 hp
  have better := spec.2.1 (0 : Option I → ℤ) hz
  have hpool : priceSymmetryHistoryPool (I := I) H [] = Finset.univ := by
    simp [priceSymmetryHistoryPool]
  change survivorEnergy (priceSymmetryHistoryPool H []) (priceSymmetryHistoryPool H [])
    (priceSymmetryRow H) (priceSymmetryRow H) p ≤
    survivorEnergy (priceSymmetryHistoryPool H []) (priceSymmetryHistoryPool H [])
    (priceSymmetryRow H) (priceSymmetryRow H) 0 at better
  rw [hpool] at better
  exact (not_lt_of_ge better) strict

/-- Replay successive replies from the empty market. Both lists use
    newest-first order, so the price attached to each reply depends
    only on strictly earlier replies. -/
def priceSymmetryTrace (H : ℕ) : List (Set (Option I)) → PriceSymmetryHistory I
  | [] => []
  | g :: old =>
      let hist := priceSymmetryTrace H old
      (priceSymmetryCanonical H hist, g) :: hist

/-- Along a real or adversarial reply sequence from empty history, price
    symmetry follows from reply symmetry alone. No premise on past prices
    is required. -/
theorem priceSymmetry_reachable (H : ℕ) (replies : List (Set (Option I))) (σ : Equiv.Perm I)
    (hs : ∀ s ∈ replies, σ.optionCongr ⁻¹' s = s) :
    priceSymmetryPreserves σ (priceSymmetryTrace H replies) ∧
      priceSymmetryCanonical H (priceSymmetryTrace H replies) ∘ σ.optionCongr =
        priceSymmetryCanonical H (priceSymmetryTrace H replies) := by
  have records : priceSymmetryPreserves σ (priceSymmetryTrace H replies) := by
    induction replies with
    | nil => simp [priceSymmetryPreserves, priceSymmetryTrace]
    | cons g old ih =>
      have oldok := ih fun s hit => hs s (List.mem_cons_of_mem _ hit)
      intro e he
      obtain first | earlier := List.mem_cons.mp he
      · exact first ▸ ⟨canonical_fixed H _ σ oldok, hs g (by simp)⟩
      · exact oldok e earlier
  exact ⟨records, canonical_fixed _ _ _ records⟩

/-- If two ordinary coordinates have the same entire observed bit
    column, their next canonical prices are identical. -/
theorem priceSymmetry_equal_label_columns (H : ℕ) (replies : List (Set (Option I)))
    (j k : I) (same : ∀ s ∈ replies, some j ∈ s ↔ some k ∈ s) :
    priceSymmetryCanonical H (priceSymmetryTrace H replies) (some j) =
      priceSymmetryCanonical H (priceSymmetryTrace H replies) (some k) := by
  classical
  let σ := Equiv.swap j k
  have hp (s : Set (Option I)) (hs : s ∈ replies) : σ.optionCongr ⁻¹' s = s := by
    ext i
    cases i with
    | none => rfl
    | some i =>
      change some (Equiv.swap j k i) ∈ s ↔ some i ∈ s
      by_cases hj : i = j
      · subst i; simpa only [Equiv.swap_apply_left] using (same s hs).symm
      by_cases hk : i = k
      · subst i; simpa only [Equiv.swap_apply_right] using same s hs
      · rw [Equiv.swap_apply_of_ne_of_ne hj hk]
  have eq := congrFun (priceSymmetry_reachable H replies σ hp).2 (some j)
  simpa [σ, Equiv.optionCongr] using eq.symm

/-- Label columns of the ordinary coordinates after T binary replies.
    Both the number of coordinates and the number of binary words bound
    the number of classes used by the canonical quote. -/
theorem priceSymmetry_class_count (replies : List (Set (Option I))) :
    (univ.image (fun i : I => fun t : Fin replies.length =>
      decide (some i ∈ replies.get t))).card ≤ min (Fintype.card I) (2 ^ replies.length) := by
  apply le_min
  · exact (Finset.card_image_le).trans_eq Finset.card_univ
  · simpa using Finset.card_le_univ (univ.image (fun i : I => fun t : Fin replies.length =>
      decide (some i ∈ replies.get t)))

end Histories

/-- For a group of m optional slots, use code zero for absence and code
    k+1 for bid k-H. The number of words with that maximum is a difference
    of powers. The all-absent case is represented by one further word. -/
theorem priceSymmetry_max_multiplicity (m k : ℕ) :
    Fintype.card {w : Fin m → Fin (k+2) // ∃ j, (w j).val = k+1} =
      (k+2)^m - (k+1)^m := by
  classical
  let small := fun w : Fin m → Fin (k+2) => ∀ j, (w j).val < k+1
  let fit : {w // small w} ≃ (Fin m → Fin (k+1)) := {
      toFun := fun w j => ⟨(w.val j).val, w.property j⟩
      invFun := fun w => ⟨fun j => (w j).castSucc, fun j => (w j).isLt⟩
      left_inv := fun w => by apply Subtype.ext; funext j; rfl
      right_inv := fun w => rfl }
  have each (w : Fin m → Fin (k+2)) : (∃ j, (w j).val = k+1) ↔ ¬ small w := by
    constructor
    · rintro ⟨j, hj⟩ hs; have := hs j; omega
    · intro hs
      by_contra! hn
      apply hs
      intro j
      have := (w j).isLt
      have := hn j
      omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight each), Fintype.card_subtype_compl,
    Fintype.card_congr fit]
  simp

/-- The absent maximum contributes exactly one word, also for an empty group. -/
theorem priceSymmetry_absent_multiplicity (m k : ℕ) :
    Fintype.card {w : Fin m → Fin (k+1) // ∀ i, (w i).val = 0} = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨fun _ => 0, fun _ => rfl⟩, fun w => ?_⟩
  apply Subtype.ext
  funext i
  exact Fin.ext (w.property i)

section Groups

variable {G : Type*} [DecidableEq G]

/-- Replace every active class by one bid, the largest bid in the class.
    An inactive class is absent from the support. -/
def priceSymmetryGroupMenu (r : SurvivorMenu I) (group : I → G) : SurvivorMenu G where
  slots := r.slots.image group
  live := r.live.image group
  bid := fun g =>
    if h : (r.slots.filter (fun i => group i = g)).Nonempty then
      (r.slots.filter (fun i => group i = g)).sup' h r.bid else 0

private theorem group_dominates (r : SurvivorMenu I) (group : I → G) {i : I} (hi : i ∈ r.slots) :
    r.bid i ≤ (priceSymmetryGroupMenu r group).bid (group i) := by
  have member : i ∈ r.slots.filter (fun j => group j = group i) :=
    Finset.mem_filter.mpr ⟨hi, rfl⟩
  have nonempty : (r.slots.filter (fun j => group j = group i)).Nonempty := ⟨i, member⟩
  simp only [priceSymmetryGroupMenu, dite_eq_left nonempty]
  exact Finset.le_sup' r.bid member

private theorem group_attains (r : SurvivorMenu I) (group : I → G) {g : G}
    (hg : g ∈ (priceSymmetryGroupMenu r group).slots) :
    ∃ i ∈ r.slots, group i = g ∧ r.bid i = (priceSymmetryGroupMenu r group).bid g := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
  have hF : (r.slots.filter (fun i => group i = group k)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hF r.bid
  simp only [mem_filter] at hi
  exact ⟨i, hi.1, hi.2, by simpa [priceSymmetryGroupMenu, hF] using he.symm⟩

/-- A class-constant quote has exactly the same maximum utility after
    replacing a group of coordinates by its largest present demand. -/
theorem priceSymmetry_group_peak (r : SurvivorMenu I) (group : I → G) (q : G → ℤ) :
    survivorPeak r (q ∘ group) = survivorPeak (priceSymmetryGroupMenu r group) q := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    have member : group i ∈ (priceSymmetryGroupMenu r group).slots :=
      Finset.mem_image_of_mem group hi
    have top := peak_lower (priceSymmetryGroupMenu r group) q member
    exact (add_le_add (group_dominates r group hi) (le_refl (q (group i)))).trans top
  · apply Finset.sup'_le
    intro g hg
    obtain ⟨i, hi, rfl, bid⟩ := group_attains r group hg
    simpa [bid] using peak_lower r (q ∘ group) hi

/-- Groupwise labels and prices preserve the whole row compatibility
    test. A tie between different groups is tested in both. -/
theorem priceSymmetry_group_agrees (r : SurvivorMenu I) (group : I → G)
    (q : G → ℤ) (good : Set G) :
    survivorAgrees r (q ∘ group) (group ⁻¹' good) ↔
      survivorAgrees (priceSymmetryGroupMenu r group) q good := by
  constructor
  · intro compat g hg he
    obtain ⟨i, hi, rfl, bid⟩ := group_attains r group hg
    exact compat i hi (by simpa only [Function.comp_apply, bid, priceSymmetry_group_peak] using he)
  · intro compat i hi he
    have hgroup : group i ∈ (priceSymmetryGroupMenu r group).slots := Finset.mem_image_of_mem group hi
    apply compat _ hgroup
    apply le_antisymm (peak_lower _ _ hgroup)
    rw [← priceSymmetry_group_peak, ← he]
    exact add_le_add (group_dominates r group hi) (le_refl (q (group i)))

end Groups
end
end LPBounds
