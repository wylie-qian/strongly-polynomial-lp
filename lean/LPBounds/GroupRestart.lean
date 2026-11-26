import LPBounds.PriceSymmetry
import Mathlib.Tactic.GCongr

/-! Uniform quotient markets with explicit partition restarts.

The virtual words are uniformly weighted; they are not the physically
weighted quotient from the preceding fixed-type algorithm. The following
lemmas preserve a bounded anchored true word through a phase, justify a
fresh full pool after a split, and charge splits to strictly increasing
class count. The cost theorems retain explicit subroutine-budget premises.
-/

namespace LPBounds

open Classical
open scoped BigOperators
noncomputable section

variable {I G : Type*}

/-- Code every active bounded bid as one member of the complete virtual
word alphabet; inactive coordinates get `none`. -/
def groupRestartWord [Fintype G] (H : ℕ) (r : SurvivorMenu (Option G))
    (bounded : ∀ i ∈ r.slots, -(H : ℤ) ≤ r.bid i ∧ r.bid i ≤ H) :
    G → Option (Fin (2*H+1)) :=
  fun g => if h : some g ∈ r.slots then
    some ⟨(r.bid (some g) + H).toNat, by obtain ⟨lo, hi⟩ := bounded _ h; omega⟩
    else none

theorem groupRestart_word_slots [Fintype G] (H : ℕ) (r : SurvivorMenu (Option G))
    (bounded : ∀ i ∈ r.slots, -(H : ℤ) ≤ r.bid i ∧ r.bid i ≤ H)
    (anchor : none ∈ r.slots) (i : Option G) :
    i ∈ (priceSymmetryRow H (groupRestartWord H r bounded)).slots ↔ i ∈ r.slots := by
  cases i with
  | none => simp [priceSymmetryRow, anchor]
  | some g =>
    by_cases hg : some g ∈ r.slots <;>
      simp [priceSymmetryRow, groupRestartWord, hg]

theorem groupRestart_word_bid [Fintype G] (H : ℕ) (r : SurvivorMenu (Option G))
    (bounded : ∀ i ∈ r.slots, -(H : ℤ) ≤ r.bid i ∧ r.bid i ≤ H)
    (zero : r.bid none = 0) (i : Option G) (hi : i ∈ r.slots) :
    (priceSymmetryRow H (groupRestartWord H r bounded)).bid i = r.bid i := by
  cases i with
  | none => simpa [priceSymmetryRow] using zero.symm
  | some g =>
    have lo := (bounded _ hi).1
    simp only [priceSymmetryRow, groupRestartWord, dite_eq_left hi, Option.elim_some]
    omega

/-- The bounded encoding preserves the full maximum-slot agreement test,
not just a selected winning coordinate. -/
theorem groupRestart_word_agrees [Fintype G] (H : ℕ) (r : SurvivorMenu (Option G))
    (bounded : ∀ i ∈ r.slots, -(H : ℤ) ≤ r.bid i ∧ r.bid i ≤ H)
    (anchor : none ∈ r.slots) (zero : r.bid none = 0)
    (q : Option G → ℤ) (good : Set (Option G)) :
    survivorAgrees (priceSymmetryRow H (groupRestartWord H r bounded)) q good ↔
      survivorAgrees r q good := by
  let v := priceSymmetryRow H (groupRestartWord H r bounded)
  have hs := groupRestart_word_slots H r bounded anchor
  have hb := groupRestart_word_bid H r bounded zero
  have peaks : survivorPeak v q = survivorPeak r q := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      have hr := (hs i).mp hi
      rw [hb i hr]
      exact Finset.le_sup' (fun j => r.bid j + q j) hr
    · apply Finset.sup'_le
      intro i hi
      rw [← hb i hi]
      exact Finset.le_sup' (fun j => v.bid j + q j) ((hs i).mpr hi)
  constructor
  · intro h i hi top
    exact h i ((hs i).mpr hi) (by rw [hb i hi, peaks]; exact top)
  · intro h i hi top
    have hr := (hs i).mp hi
    exact h i hr (by rw [hb i hr, peaks] at top; exact top)

/-- Taking the largest bid within each nonempty group preserves the
original bounded alphabet. -/
theorem groupRestart_group_bounds [DecidableEq G] (H : ℕ) (r : SurvivorMenu I)
    (group : I → G)
    (bounded : ∀ i ∈ r.slots, -(H : ℤ) ≤ r.bid i ∧ r.bid i ≤ H) :
    ∀ g ∈ (priceSymmetryGroupMenu r group).slots,
      -(H : ℤ) ≤ (priceSymmetryGroupMenu r group).bid g ∧
        (priceSymmetryGroupMenu r group).bid g ≤ H := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
  have member : i ∈ r.slots.filter (fun j => group j = group i) := by simp [hi]
  have live : (r.slots.filter (fun j => group j = group i)).Nonempty := ⟨i, member⟩
  simp only [priceSymmetryGroupMenu, dite_eq_left live]
  constructor
  · exact (bounded i hi).1.trans (Finset.le_sup' r.bid member)
  · apply Finset.sup'_le
    intro j hj
    exact (bounded j (Finset.mem_filter.mp hj).1).2

/-- The physical anchor is kept as a singleton quotient class. -/
theorem groupRestart_group_anchor [DecidableEq G] (r : SurvivorMenu (Option I))
    (group : I → G) (anchor : none ∈ r.slots) (zero : r.bid none = 0) :
    none ∈ (priceSymmetryGroupMenu r (Option.map group)).slots ∧
      (priceSymmetryGroupMenu r (Option.map group)).bid none = 0 := by
  have filter : r.slots.filter (fun i => Option.map group i = none) = {none} := by
    ext i
    cases i <;> simp [anchor]
  constructor
  · exact Finset.mem_image.mpr ⟨none, anchor, rfl⟩
  · change (if h : (r.slots.filter (fun i => Option.map group i = none)).Nonempty then
        (r.slots.filter (fun i => Option.map group i = none)).sup' h r.bid else 0) = 0
    rw [filter]
    simp [zero]

/-- Every physical bounded anchored row has a virtual word in the fresh
uniform alphabet. Groupwise prices and labels give equivalent compatibility
tests for this particular true row, without any multiplicity assumption. -/
theorem groupRestart_fresh_word [Fintype G] [DecidableEq G]
    (H : ℕ) (r : SurvivorMenu (Option I)) (group : I → G)
    (bounded : ∀ i ∈ r.slots, -(H : ℤ) ≤ r.bid i ∧ r.bid i ≤ H)
    (anchor : none ∈ r.slots) (zero : r.bid none = 0) :
    ∃ w : G → Option (Fin (2*H+1)), w ∈ priceSymmetryHistoryPool H [] ∧
      ∀ q good, survivorAgrees (priceSymmetryRow H w) q good ↔
        survivorAgrees r (q ∘ Option.map group) ((Option.map group) ⁻¹' good) := by
  let row := priceSymmetryGroupMenu r (Option.map group)
  have hb := groupRestart_group_bounds H r (Option.map group) bounded
  obtain ⟨ha, hz⟩ := groupRestart_group_anchor r group anchor zero
  refine ⟨groupRestartWord H row hb, by simp [priceSymmetryHistoryPool], ?_⟩
  intro q good
  exact (groupRestart_word_agrees H row hb ha hz q good).trans
    (priceSymmetry_group_agrees r (Option.map group) q good).symm

/-- A phase with a fixed partition retains the virtual representative of
every true physical row compatible with its group-constant observations. -/
theorem groupRestart_phase_survival [Fintype G] [DecidableEq G]
    (H : ℕ) (r : SurvivorMenu (Option I)) (group : I → G)
    (bounded : ∀ i ∈ r.slots, -(H : ℤ) ≤ r.bid i ∧ r.bid i ≤ H)
    (anchor : none ∈ r.slots) (zero : r.bid none = 0)
    (hist : PriceSymmetryHistory G)
    (trueReplies : ∀ a ∈ hist,
      survivorAgrees r (a.1 ∘ Option.map group) ((Option.map group) ⁻¹' a.2)) :
    ∃ w, w ∈ priceSymmetryHistoryPool H hist := by
  obtain ⟨w, _, transfer⟩ := groupRestart_fresh_word H r group bounded anchor zero
  refine ⟨w, ?_⟩
  simp only [priceSymmetryHistoryPool, Finset.mem_filter, Finset.mem_univ, true_and]
  intro a ha
  exact (transfer a.1 a.2).mpr (trueReplies a ha)

/-- Refining a finite partition by a new Boolean reply strictly increases
its number of occupied classes whenever any old class is split. -/
theorem groupRestart_split_increases [Fintype I] [DecidableEq G]
    (group : I → G) (label : I → Bool)
    (i j : I) (same : group i = group j) (split : label i ≠ label j) :
    (Finset.univ.image group).card <
      (Finset.univ.image (fun x => (group x, label x))).card := by
  let refined := Finset.univ.image (fun x => (group x, label x))
  have project : refined.image Prod.fst = Finset.univ.image group := by
    simp [refined, Finset.image_image, Function.comp_def]
  have le : (refined.image Prod.fst).card ≤ refined.card := Finset.card_image_le
  have ne : (refined.image Prod.fst).card ≠ refined.card := by
    intro eq
    have injective := Finset.injOn_of_card_image_eq eq
    have hi : (group i, label i) ∈ refined := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hj : (group j, label j) ∈ refined := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have pair := injective hi hj same
    exact split (congrArg Prod.snd pair)
  rw [project] at le ne
  change (Finset.univ.image group).card < refined.card
  omega

/-- The number of genuine split restarts is bounded by the net increase
in class count. Price/calibration restarts are a separate budget. -/
theorem groupRestart_split_budget (classes : ℕ → ℕ) (splits K : ℕ)
    (start : 1 ≤ classes 0)
    (step : ∀ j < splits, classes j < classes (j+1)) (cap : classes splits ≤ K) :
    splits + 1 ≤ K := by
  have growth : ∀ n ≤ splits, classes 0 + n ≤ classes n := by
    intro n
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hn
      have old := ih (by omega)
      have next := step n (by omega)
      omega
  have := growth splits le_rfl
  omega

/-- A new quotient market is charged only for its own uniform words:
one optional alphabet of size 2H+2 per virtual non-anchor coordinate. -/
theorem groupRestart_uniform_pool_size [Fintype G] (H : ℕ) :
    (priceSymmetryHistoryPool (I := G) H []).card = (2*H+2)^(Fintype.card G) := by
  simp [priceSymmetryHistoryPool, Fintype.card_option, Fintype.card_fin]

/-- The same cap bounds both freshly initialized virtual pools after any
partition refinement respecting that cap. -/
theorem groupRestart_uniform_pairs_cap [Fintype G] (H K : ℕ)
    (cap : Fintype.card G ≤ K) :
    (priceSymmetryHistoryPool (I := G) H []).card *
      (priceSymmetryHistoryPool (I := G) H []).card ≤ (2*H+2)^(2*K) := by
  rw [groupRestart_uniform_pool_size, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- The weighted virtual-candidate potential charges a full pool reset
to the increase in partition size. `poolBound` bounds a fresh pair count;
it is not a physical-candidate multiplicity. -/
def groupRestartPotential (cap poolBound classes pairs : ℕ) : ℕ :=
  (4*poolBound)^(cap-classes)*pairs

/-- In a stable phase the ordinary virtual pair contraction gives the
same factor for the weighted potential. -/
theorem groupRestart_potential_stable (cap poolBound classes pairs nextPairs : ℕ)
    (contract : 4*nextPairs ≤ pairs) :
    4*groupRestartPotential cap poolBound classes nextPairs ≤
      groupRestartPotential cap poolBound classes pairs := by
  unfold groupRestartPotential
  calc
    _ = (4*poolBound)^(cap-classes)*(4*nextPairs) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ contract

/-- A genuine class split pays for a full reset while still decreasing
the weighted potential by four. No old physical pair contraction is used. -/
theorem groupRestart_potential_split (cap poolBound classes nextClasses pairs nextPairs : ℕ)
    (boundPositive : 1 ≤ poolBound) (oldPositive : 1 ≤ pairs)
    (split : classes < nextClasses) (within : nextClasses ≤ cap)
    (fresh : nextPairs ≤ poolBound) :
    4*groupRestartPotential cap poolBound nextClasses nextPairs ≤
      groupRestartPotential cap poolBound classes pairs := by
  have exponent : cap-nextClasses+1 ≤ cap-classes := by omega
  have base : 1 ≤ 4*poolBound := by omega
  unfold groupRestartPotential
  calc
    _ ≤ 4*((4*poolBound)^(cap-nextClasses)*poolBound) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fresh)
    _ = (4*poolBound)^(cap-nextClasses+1) := by rw [pow_succ]; ring
    _ ≤ (4*poolBound)^(cap-classes) := Nat.pow_le_pow_right base exponent
    _ ≤ _ := by simpa using Nat.mul_le_mul_left ((4*poolBound)^(cap-classes)) oldPositive

/-- Stable contractions and split resets satisfy one common multiplicative
bound along the entire run, including the observations that cause splits. -/
theorem groupRestart_potential_trace (cap poolBound : ℕ) (classes pairs : ℕ → ℕ)
    (rounds : ℕ) (boundPositive : 1 ≤ poolBound)
    (progress : ∀ j < rounds,
      (classes (j+1) = classes j ∧ 4*pairs (j+1) ≤ pairs j) ∨
      (1 ≤ pairs j ∧ classes j < classes (j+1) ∧ classes (j+1) ≤ cap ∧
        pairs (j+1) ≤ poolBound)) :
    4^rounds * groupRestartPotential cap poolBound (classes rounds) (pairs rounds) ≤
      groupRestartPotential cap poolBound (classes 0) (pairs 0) := by
  have step : ∀ j < rounds,
      4*groupRestartPotential cap poolBound (classes (j+1)) (pairs (j+1)) ≤
        groupRestartPotential cap poolBound (classes j) (pairs j) := by
    intro j hj
    obtain ⟨same, contract⟩ | ⟨old, split, within, fresh⟩ := progress j hj
    · rw [same]
      exact groupRestart_potential_stable cap poolBound (classes j) (pairs j) (pairs (j+1)) contract
    · exact groupRestart_potential_split cap poolBound (classes j) (classes (j+1))
        (pairs j) (pairs (j+1)) boundPositive old split within fresh
  simpa using survivor_trace_product
    (fun j => groupRestartPotential cap poolBound (classes j) (pairs j)) (fun _ => 1)
    rounds (by simpa using step)

/-- Once 4^rounds exceeds the initial weighted potential, the virtual
pair count must be zero. This includes all charged split observations. -/
theorem groupRestart_potential_termination (cap poolBound : ℕ) (classes pairs : ℕ → ℕ)
    (rounds : ℕ) (boundPositive : 1 ≤ poolBound)
    (progress : ∀ j < rounds,
      (classes (j+1) = classes j ∧ 4*pairs (j+1) ≤ pairs j) ∨
      (1 ≤ pairs j ∧ classes j < classes (j+1) ∧ classes (j+1) ≤ cap ∧
        pairs (j+1) ≤ poolBound))
    (enough : groupRestartPotential cap poolBound (classes 0) (pairs 0) < 4^rounds) :
    pairs rounds = 0 := by
  have upper := (groupRestart_potential_trace cap poolBound classes pairs rounds
    boundPositive progress).trans_lt enough
  by_contra nonzero
  have positive : 1 ≤ groupRestartPotential cap poolBound (classes rounds) (pairs rounds) := by
    unfold groupRestartPotential
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pos_of_ne_zero nonzero)
  have lower := Nat.mul_le_mul_left (4^rounds) positive
  simp only [Nat.mul_one] at lower
  omega

/-- With a constant type cap, the N^6 overall quote budget changes the
combined exponent to max(29,6+w). The quote and subroutine bounds are
explicit assumptions, not an end-to-end LP complexity formalization. -/
theorem groupRestart_total_cost {n w q setup price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq*n^6) (hs : setup ≤ cs*n^28)
    (hw : price ≤ cw*n^w) (hc : calibration ≤ cc*n^23) :
    setup + q*(price+calibration) ≤ (cs+cq*cw+cq*cc)*n^(max 29 (6+w)) := by
  have h28 : n^28 ≤ n^(max 29 (6+w)) :=
    Nat.pow_le_pow_right hn (le_trans (by decide : 28 ≤ 29) (le_max_left ..))
  have h29 : n^29 ≤ n^(max 29 (6+w)) := Nat.pow_le_pow_right hn (le_max_left ..)
  have h6w : n^(6+w) ≤ n^(max 29 (6+w)) := Nat.pow_le_pow_right hn (le_max_right ..)
  calc
    _ ≤ cs*n^28 + (cq*n^6)*(cw*n^w+cc*n^23) :=
      Nat.add_le_add hs (Nat.mul_le_mul hq (Nat.add_le_add hw hc))
    _ = cs*n^28 + (cq*cw)*n^(6+w) + (cq*cc)*n^29 := by rw [pow_add]; ring
    _ ≤ cs*n^(max 29 (6+w)) + (cq*cw)*n^(max 29 (6+w)) +
        (cq*cc)*n^(max 29 (6+w)) := by gcongr
    _ = _ := by ring

theorem groupRestart_four_type_cost {n q setup price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq*n^6) (hs : setup ≤ cs*n^28)
    (hw : price ≤ cw*n^20) (hc : calibration ≤ cc*n^23) :
    setup + q*(price+calibration) ≤ (cs+cq*cw+cq*cc)*n^29 := by
  simpa using groupRestart_total_cost hn hq hs hw hc

theorem groupRestart_five_type_cost {n q setup price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq*n^6) (hs : setup ≤ cs*n^28)
    (hw : price ≤ cw*n^24) (hc : calibration ≤ cc*n^23) :
    setup + q*(price+calibration) ≤ (cs+cq*cw+cq*cc)*n^30 := by
  simpa using groupRestart_total_cost hn hq hs hw hc

end
end LPBounds
