import LPBounds.Stage19
import LPBounds.Stage20Certificate

/-!
# Stage 20: a complete finite directional certification theorem

The finite algorithm in `Stage20Certificate` is specialized to the actual
survivor-market energy. It either provides the 9/16 pair-retention
certificate for every finite reply, or returns an actually queried unit
direction lowering normalized energy by more than 3/8.

This removes the Stage19 regret-gap premise. It is not an end-to-end
runtime theorem for the general LP solver: efficient exact energy
evaluation and a bound on the number of successive descent moves are
separate requirements.
-/

namespace LPBounds

open scoped BigOperators
open Classical
noncomputable section

variable {I A B : Type*}

/-- An actual finite market needs no assumed submodularity, norm bound,
sorting oracle, or primal-dual gap: those properties are all discharged
by the imported structural proofs and the concrete recursive algorithm. -/
theorem stage20_market_certificate_or_descent (n : ℕ) (hn : 0 < n)
    (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu ℕ) (rm : B → SurvivorMenu ℕ) (p : ℕ → ℤ)
    (hp : 0 < pos.card) (hm : 0 < neg.card)
    (hslotspos : ∀ a ∈ pos, (rp a).slots ⊆ Finset.range n)
    (hslotsneg : ∀ b ∈ neg, (rm b).slots ⊆ Finset.range n) :
    let f : Finset ℕ → ℝ :=
      fun s => stage19NormalizedDirection pos neg rp rm p (s : Set ℕ)
    ∃ best ∈ stage20QuerySets n (256*n) f (stage20CanonicalSorter n),
      best ⊆ Finset.range n ∧
      ((-(1/2 : ℝ) ≤ stage20DualValue n (stage20RunAverage n f (stage20CanonicalSorter n)) ∧
        ∀ good : Finset ℕ, good ⊆ Finset.range n →
          16*((survivorPool pos rp (-p) (good : Set ℕ)).card *
            (survivorPool neg rm p (good : Set ℕ)ᶜ).card) ≤ 9*(pos.card*neg.card)) ∨
        f best < -(3/8 : ℝ)) := by
  let f : Finset ℕ → ℝ := fun s => stage19NormalizedDirection pos neg rp rm p (s : Set ℕ)
  have hs : stage19Submodular f := stage19_normalized_submodular pos neg rp rm p hp hm
  have hz : f ∅ = 0 := by
    simpa [f] using stage19_normalized_empty pos neg rp rm p
  have ht : f (Finset.range n) = 0 :=
    stage19_normalized_full n pos neg rp rm p hslotspos hslotsneg
  have hu : ∀ s, s ⊆ Finset.range n → f s ≤ 1 :=
    fun s _ => (stage19_normalized_range pos neg rp rm p hp hm s).2
  obtain ⟨best, hb, hbs, hc | hd⟩ :=
    stage20_canonical_certificate_or_descent n hn f hs hz ht hu
  · refine ⟨best, hb, hbs, Or.inl ⟨hc.1, ?_⟩⟩
    intro good hgood
    exact stage19_normalized_pair_contraction pos neg rp rm p hp hm good (hc.2 good hgood)
  · exact ⟨best, hb, hbs, Or.inr hd⟩

/-- The complete canonical run evaluates at most a quadratic-size family
of chain sets. This is an oracle-query schedule bound, not a bit-runtime
bound for evaluating a market energy. -/
theorem stage20_market_query_bound (n : ℕ) (hn : 0 < n)
    (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu ℕ) (rm : B → SurvivorMenu ℕ) (p : ℕ → ℤ) :
    (stage20QuerySets n (256*n)
      (fun s => stage19NormalizedDirection pos neg rp rm p (s : Set ℕ))
      (stage20CanonicalSorter n)).card ≤ 513*n^2 :=
  (stage20_query_card n (256*n) _ _).trans (stage20_query_schedule_quadratic n hn)

/-- If every remaining row already agrees with an old price and reply,
that reply has normalized directional value exactly -1. This proves an
immediate rejection criterion without evaluating the energy or counts. -/
theorem stage20_repeated_direction (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ) (good : Set I)
    (hp : 0 < pos.card) (hm : 0 < neg.card)
    (hpos : ∀ a ∈ pos, survivorAgrees (rp a) (-p) good)
    (hneg : ∀ b ∈ neg, survivorAgrees (rm b) p goodᶜ) :
    stage19NormalizedDirection pos neg rp rm p good = -1 := by
  have heqpos : survivorPool pos rp (-p) good = pos := by
    exact Finset.filter_eq_self.mpr hpos
  have heqneg : survivorPool neg rm p goodᶜ = neg := by
    exact Finset.filter_eq_self.mpr hneg
  unfold stage19NormalizedDirection
  rw [survivor_energy_move, heqpos, heqneg]
  have hp' : (pos.card : ℝ) ≠ 0 := by positivity
  have hm' : (neg.card : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The repeated-query obstruction is realized by actual filtered pools,
not only by assuming an abstract fixed point. -/
theorem stage20_filtered_repeated_direction (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ) (good : Set I)
    (hp : 0 < (survivorPool pos rp (-p) good).card)
    (hm : 0 < (survivorPool neg rm p goodᶜ).card) :
    stage19NormalizedDirection (survivorPool pos rp (-p) good)
      (survivorPool neg rm p goodᶜ) rp rm p good = -1 := by
  apply stage20_repeated_direction _ _ rp rm p good hp hm
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro b hb
    exact (Finset.mem_filter.mp hb).2

/-- Any base certificate at a repeated price has dual value at most -1;
therefore it cannot accidentally certify the -1/2 acceptance threshold. -/
theorem stage20_repeated_dual_rejected (n : ℕ) (f : Finset ℕ → ℝ)
    (g : ℕ → ℝ) (hbase : stage19Base n f g) (old : Finset ℕ)
    (hold : old ⊆ Finset.range n) (hvalue : f old = -1) :
    stage20DualValue n g ≤ -1 ∧ ¬ (-(1/2 : ℝ) ≤ stage20DualValue n g) := by
  have h := (stage19_negative_part_lower n g old hold).trans (hbase.2 old hold)
  rw [hvalue] at h
  change stage20DualValue n g ≤ -1 at h
  exact ⟨h, by linarith⟩

end
end LPBounds
