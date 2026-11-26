import LPBounds.Stage18
import LPBounds.Stage19Scalar
import LPBounds.Stage19Rows
import LPBounds.Stage19Submodular

/-!
# Stage 19: verified interfaces and the revised cost ledger

The new structural proofs are in `Stage19Scalar`, `Stage19Rows`, and
`Stage19Submodular`. This entry connects the modular certificate to the
actual survivor-market energy and its 9/16 pair-retention guarantee.

The final exponent statements are numerical and conditional budget
consequences. The representation audit and the dynamic-index runtime are
paper proofs, not an end-to-end Lean implementation of a general LP solver.
In particular, the 181.86 ceiling uses the manuscript's scalar-register
and explicit-control model. It is not a claim that all market arithmetic
can be executed in that many bit operations on a Turing machine.
-/

namespace LPBounds

open scoped BigOperators
open Classical
noncomputable section

variable {I A B : Type*}

def stage19NormalizedDirection (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (p : I → ℤ) (good : Set I) : ℝ :=
  ((survivorEnergy pos neg rp rm (survivorRaise p good) -
    survivorEnergy pos neg rp rm p : ℤ) : ℝ) /
      ((pos.card : ℝ) * (neg.card : ℝ))

/-- The exact count identity bounds every unit-set energy change by the
current pair count, in both directions. No price optimality is assumed. -/
theorem stage19_unit_energy_range (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (p : I → ℤ) (good : Set I) :
    -((pos.card : ℤ) * neg.card) ≤
      survivorEnergy pos neg rp rm (survivorRaise p good) - survivorEnergy pos neg rp rm p ∧
    survivorEnergy pos neg rp rm (survivorRaise p good) - survivorEnergy pos neg rp rm p ≤
      (pos.card : ℤ) * neg.card := by
  have hxp : ((survivorPool pos rp (-p) good).card : ℤ) ≤ pos.card := by
    exact_mod_cast Finset.card_filter_le pos (fun e => survivorAgrees (rp e) (-p) good)
  have hym : ((survivorPool neg rm p goodᶜ).card : ℤ) ≤ neg.card := by
    exact_mod_cast Finset.card_filter_le neg (fun e => survivorAgrees (rm e) p goodᶜ)
  have hp : (0 : ℤ) ≤ pos.card := by positivity
  have hm : (0 : ℤ) ≤ neg.card := by positivity
  have hx : (0 : ℤ) ≤ (survivorPool pos rp (-p) good).card := by positivity
  have hy : (0 : ℤ) ≤ (survivorPool neg rm p goodᶜ).card := by positivity
  rw [survivor_energy_move]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hxp hm, mul_le_mul_of_nonneg_right hym hp]
  · nlinarith [mul_nonneg hx hm, mul_nonneg hy hp]

/-- The normalized set function really has range contained in `[-1,1]`. -/
theorem stage19_normalized_range (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (p : I → ℤ) (hp : 0 < pos.card) (hm : 0 < neg.card) (good : Set I) :
    -1 ≤ stage19NormalizedDirection pos neg rp rm p good ∧
      stage19NormalizedDirection pos neg rp rm p good ≤ 1 := by
  have hpm : (0 : ℝ) < (pos.card : ℝ) * (neg.card : ℝ) := by positivity
  obtain ⟨lo, hi⟩ := stage19_unit_energy_range pos neg rp rm p good
  unfold stage19NormalizedDirection
  constructor
  · apply (le_div_iff₀ hpm).2
    have h : -((pos.card : ℝ) * neg.card) ≤
        ((survivorEnergy pos neg rp rm (survivorRaise p good) - survivorEnergy pos neg rp rm p : ℤ) : ℝ) := by
      exact_mod_cast lo
    linarith
  · apply (div_le_iff₀ hpm).2
    have h : ((survivorEnergy pos neg rp rm (survivorRaise p good) - survivorEnergy pos neg rp rm p : ℤ) : ℝ) ≤
        (pos.card : ℝ) * neg.card := by exact_mod_cast hi
    linarith

theorem stage19_normalized_empty (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ) :
    stage19NormalizedDirection pos neg rp rm p ∅ = 0 := by
  have h : survivorRaise p (∅ : Set I) = p := by
    funext i
    simp [survivorRaise, survivorMark]
  simp [stage19NormalizedDirection, h]

/-- Prices need agree only on actual menu supports to give the same
energy. Values at unused ambient coordinates have no effect. -/
theorem stage19_energy_support_congr (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p q : I → ℤ)
    (hp : ∀ a ∈ pos, ∀ i ∈ (rp a).slots, p i = q i)
    (hm : ∀ b ∈ neg, ∀ i ∈ (rm b).slots, p i = q i) :
    survivorEnergy pos neg rp rm p = survivorEnergy pos neg rp rm q := by
  unfold survivorEnergy
  congr 1 <;> congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sup'_congr (rp a).live rfl
    intro i hi
    simp only [Pi.neg_apply, hp a ha i hi]
  · apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sup'_congr (rm b).live rfl
    intro i hi
    rw [hm b hb i hi]

/-- Moving every actual coordinate is a uniform price shift, hence the
full-ground-set value is zero. This includes the anchor coordinate. -/
theorem stage19_normalized_full (n : ℕ) (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu ℕ) (rm : B → SurvivorMenu ℕ) (p : ℕ → ℤ)
    (hp : ∀ a ∈ pos, (rp a).slots ⊆ Finset.range n)
    (hm : ∀ b ∈ neg, (rm b).slots ⊆ Finset.range n) :
    stage19NormalizedDirection pos neg rp rm p (Finset.range n : Set ℕ) = 0 := by
  have heq : survivorEnergy pos neg rp rm (survivorRaise p (Finset.range n : Set ℕ)) =
      survivorEnergy pos neg rp rm (fun i => p i + 1) := by
    apply stage19_energy_support_congr pos neg rp rm
    · intro a ha i hi
      simp [survivorRaise, survivorMark, Finset.mem_range.mp (hp a ha hi)]
    · intro b hb i hi
      simp [survivorRaise, survivorMark, Finset.mem_range.mp (hm b hb hi)]
  unfold stage19NormalizedDirection
  rw [heq, historyClass_energy_shift pos neg rp rm p 1 0]
  simp

/-- Actual normalized energy is submodular on all finite subsets, so
the generic greedy-base proof applies directly. -/
theorem stage19_normalized_submodular (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu ℕ) (rm : B → SurvivorMenu ℕ) (p : ℕ → ℤ)
    (hp : 0 < pos.card) (hm : 0 < neg.card) :
    stage19Submodular
      (fun s : Finset ℕ => stage19NormalizedDirection pos neg rp rm p (s : Set ℕ)) := by
  intro s t
  have h := historyClass_unit_submodular pos neg rp rm p s t
  dsimp only at h
  have hpm : (0 : ℝ) < (pos.card : ℝ) * (neg.card : ℝ) := by positivity
  unfold stage19NormalizedDirection
  rw [← add_div, ← add_div]
  apply (div_le_div_iff_of_pos_right hpm).2
  have hd :
      (survivorEnergy pos neg rp rm (survivorRaise p ((s ∪ t : Finset ℕ) : Set ℕ)) - survivorEnergy pos neg rp rm p) +
        (survivorEnergy pos neg rp rm (survivorRaise p ((s ∩ t : Finset ℕ) : Set ℕ)) - survivorEnergy pos neg rp rm p) ≤
      (survivorEnergy pos neg rp rm (survivorRaise p (s : Set ℕ)) - survivorEnergy pos neg rp rm p) +
        (survivorEnergy pos neg rp rm (survivorRaise p (t : Set ℕ)) - survivorEnergy pos neg rp rm p) := by omega
  exact_mod_cast hd

/-- The normalized `-1/2` certificate is sufficient for the actual pair
count, with all ties and all reply subsets retained in the semantics. -/
theorem stage19_normalized_pair_contraction (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ)
    (hp : 0 < pos.card) (hm : 0 < neg.card) (good : Set I)
    (hcert : -(1 / 2 : ℝ) ≤ stage19NormalizedDirection pos neg rp rm p good) :
    16*((survivorPool pos rp (-p) good).card * (survivorPool neg rm p goodᶜ).card) ≤
      9*(pos.card*neg.card) := by
  have hpm : (0 : ℝ) < (pos.card : ℝ) * (neg.card : ℝ) := by positivity
  have h := (le_div_iff₀ hpm).1 hcert
  have hr : (0 : ℝ) ≤
      2*((survivorEnergy pos neg rp rm (survivorRaise p good) - survivorEnergy pos neg rp rm p : ℤ) : ℝ) +
        (pos.card : ℝ) * neg.card := by linarith
  have hi : (0 : ℤ) ≤
      2*(survivorEnergy pos neg rp rm (survivorRaise p good) - survivorEnergy pos neg rp rm p) +
        (pos.card : ℤ) * neg.card := by exact_mod_cast hr
  exact historyApprox_pair_contraction hp hm (historyApprox_count_cut pos neg rp rm p good hi)

/-- An averaged greedy-base certificate therefore contracts pairs for
every actual finite reply, including arbitrary splits of old groups. -/
theorem stage19_modular_pair_certificate (n : ℕ) (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu ℕ) (rm : B → SurvivorMenu ℕ) (p : ℕ → ℤ)
    (hp : 0 < pos.card) (hm : 0 < neg.card) (g : ℕ → ℝ)
    (hbase : stage19Base n
      (fun s : Finset ℕ => stage19NormalizedDirection pos neg rp rm p (s : Set ℕ)) g)
    (hcert : -(1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, min (0 : ℝ) (g i)) :
    ∀ good : Finset ℕ, good ⊆ Finset.range n →
      16*((survivorPool pos rp (-p) (good : Set ℕ)).card *
        (survivorPool neg rm p (good : Set ℕ)ᶜ).card) ≤ 9*(pos.card*neg.card) := by
  intro good hgood
  exact stage19_normalized_pair_contraction pos neg rp rm p hp hm (good : Set ℕ)
    (stage19_base_certificate n _ g hbase _ hcert good hgood)

/-- The representation change removes the repeated B-bit work from
history-index nodes. This is the ledger identity, not its runtime proof. -/
theorem stage19_register_exponents (a : ℝ) :
    8 + 4 + 4*(a+4) = 28+4*a ∧ (32+4*a)-(28+4*a) = 4 := by
  constructor <;> ring

/-- Outward-rounded general ceiling for the register ledger; the older
fully bit-charged market ceiling remains a distinct quantity. -/
theorem stage19_register_ceilings :
    28+4*FourSlotCandidate.treeExponent < (18186 : ℝ)/100 ∧
      32+4*FourSlotCandidate.treeExponent < (18586 : ℝ)/100 :=
  chartPrice_general_ceilings

/-- Under the fixed-five-type register pricing and quote budgets, the
combined exponent is 29. The fixed type cap and implementation budgets
remain explicit premises, not universal claims about arbitrary LPs. -/
theorem stage19_five_type_register_cost {n q setup price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq*n^6) (hs : setup ≤ cs*n^28)
    (hw : price ≤ cw*n^20) (hc : calibration ≤ cc*n^23) :
    setup + q*(price+calibration) ≤ (cs+cq*cw+cq*cc)*n^29 :=
  groupRestart_four_type_cost hn hq hs hw hc

/-- Under the fixed-six-type register pricing and quote budgets, the
combined exponent is 30. -/
theorem stage19_six_type_register_cost {n q setup price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq*n^6) (hs : setup ≤ cs*n^28)
    (hw : price ≤ cw*n^24) (hc : calibration ≤ cc*n^23) :
    setup + q*(price+calibration) ≤ (cs+cq*cw+cq*cc)*n^30 :=
  groupRestart_five_type_cost hn hq hs hw hc

end
end LPBounds
