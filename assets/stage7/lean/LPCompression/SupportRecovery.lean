import Mathlib.Tactic

/-!
# Local invariants for grouped support recovery

The paper recovers one circuit by deleting coordinates individually.  The
mathematical note `notes/stage6/architecture_audit.md` replaces this with balanced
block deletion and uses all returned side signs for facial closure.

This module proves the actual logical interfaces: failed deletion stays failed
under later restrictions; a failed block must meet every later feasible support;
single-coordinate irreducibility implies support minimality; nonnegative-support
closure preserves witnesses; and disjoint failed blocks inject into the eventual
support.  It also checks an exact counterexample to recovery by orthogonally
projecting the all-ones vector.

It does NOT implement the recursive algorithm, prove the whole query-count
recurrence, formalize calibration, or prove the original LP theorem.
-/

namespace LPCompression.SupportRecovery

noncomputable section

variable {α : Type*}

/-- A monotone existence predicate loses feasibility permanently after a failed
block deletion, even as other coordinates are subsequently removed. -/
theorem failed_deletion_persists (F : Set α → Prop) (hmono : Monotone F)
    {S T J : Set α} (hTS : T ⊆ S) (hfail : ¬ F (S \ J)) :
    ¬ F (T \ J) := by
  intro h
  apply hfail
  exact hmono (fun _ hx => ⟨hTS hx.1, hx.2⟩) h

/-- Every failed block contains a coordinate of every later feasible support.
This is the charging fact for the output-sensitive deletion tree. -/
theorem failed_block_hits_final (F : Set α → Prop) (hmono : Monotone F)
    {S T J : Set α} (hTS : T ⊆ S) (hT : F T) (hfail : ¬ F (S \ J)) :
    ∃ j, j ∈ T ∧ j ∈ J := by
  by_contra h
  apply hfail
  apply hmono ?_ hT
  intro j hj
  refine ⟨hTS hj, ?_⟩
  intro hjJ
  exact h ⟨j, hj, hjJ⟩

/-- Testing all remaining singleton deletions suffices for inclusion minimality.
The distinguished target is known to belong to every feasible support. -/
theorem singleton_irreducible_is_minimal (F : Set α → Prop)
    (hmono : Monotone F) (i : α) (hcontains : ∀ T, F T → i ∈ T)
    {S : Set α} (hirred : ∀ j ∈ S, j ≠ i → ¬ F (S \ {j})) :
    ∀ T, T ⊆ S → F T → S ⊆ T := by
  intro T hTS hT j hjS
  by_contra hjT
  have hji : j ≠ i := by
    intro h
    subst j
    exact hjT (hcontains T hT)
  apply hirred j hjS hji
  apply hmono ?_ hT
  intro x hx
  refine ⟨hTS hx, ?_⟩
  simp only [Set.mem_singleton_iff]
  intro h
  subst x
  exact hjT hx

def ZeroOutside (v : α → ℝ) (S : Set α) : Prop :=
  ∀ j, j ∉ S → v j = 0

def WitnessFeasible (C : Set (α → ℝ)) (i : α) (S : Set α) : Prop :=
  ∃ v, v ∈ C ∧ (∀ j, 0 ≤ v j) ∧ 0 < v i ∧ ZeroOutside v S

theorem witnessFeasible_monotone (C : Set (α → ℝ)) (i : α) :
    Monotone (WitnessFeasible C i) := by
  intro S T hST h
  rcases h with ⟨v, hvC, hvnonneg, hvi, hvS⟩
  refine ⟨v, hvC, hvnonneg, hvi, ?_⟩
  intro j hjT
  exact hvS j (fun hjS => hjT (hST hjS))

theorem witnessFeasible_contains_target (C : Set (α → ℝ)) (i : α)
    {S : Set α} (h : WitnessFeasible C i S) : i ∈ S := by
  rcases h with ⟨v, _, _, hvi, hvS⟩
  by_contra hi
  have hz := hvS i hi
  linarith

def PositiveSupport (C : Set (α → ℝ)) : Set α :=
  {j | ∃ v, v ∈ C ∧ (∀ k, 0 ≤ v k) ∧ 0 < v j}

def FaceReduce (C : Set (α → ℝ)) (S : Set α) : Set (α → ℝ) :=
  {v | v ∈ C ∧ ZeroOutside v S}

/-- All nonnegative vectors already vanish outside the positive support. -/
theorem nonnegative_zeroOutside_positiveSupport (C : Set (α → ℝ))
    {v : α → ℝ} (hvC : v ∈ C) (hv : ∀ j, 0 ≤ v j) :
    ZeroOutside v (PositiveSupport C) := by
  intro j hj
  apply le_antisymm ?_ (hv j)
  apply le_of_not_gt
  intro hjpos
  exact hj ⟨v, hvC, hv, hjpos⟩

/-- The full side decision permits every forced zero to be imposed at once,
without discarding any nonnegative witness. -/
theorem faceReduce_preserves_witness (C : Set (α → ℝ)) (i : α) (S : Set α) :
    WitnessFeasible (FaceReduce C (PositiveSupport C)) i S ↔
      WitnessFeasible C i S := by
  constructor
  · rintro ⟨v, hvC, hv, hvi, hvS⟩
    exact ⟨v, hvC.1, hv, hvi, hvS⟩
  · rintro ⟨v, hvC, hv, hvi, hvS⟩
    exact ⟨v, ⟨hvC, nonnegative_zeroOutside_positiveSupport C hvC hv⟩,
      hv, hvi, hvS⟩

/-- A witness on an inclusion-minimal permitted support is positive at every
permitted coordinate. This is the premise of the paper's circuit argument. -/
theorem minimal_support_witness_positive (C : Set (α → ℝ)) (i : α)
    {S : Set α}
    (hmin : ∀ T, T ⊆ S → WitnessFeasible C i T → S ⊆ T)
    {v : α → ℝ} (hvC : v ∈ C) (hv : ∀ j, 0 ≤ v j)
    (hvi : 0 < v i) (hvS : ZeroOutside v S) :
    ∀ j ∈ S, 0 < v j := by
  intro j hjS
  by_contra hjpos
  have hjzero : v j = 0 := le_antisymm (le_of_not_gt hjpos) (hv j)
  have hdelete : WitnessFeasible C i (S \ {j}) := by
    refine ⟨v, hvC, hv, hvi, ?_⟩
    intro k hk
    by_cases hkS : k ∈ S
    · have hkj : k = j := by
        by_contra h
        exact hk ⟨hkS, by simpa only [Set.mem_singleton_iff] using h⟩
      simpa [hkj] using hjzero
    · exact hvS k hkS
  have hjdeleted := hmin (S \ {j}) (fun _ h => h.1) hdelete hjS
  exact hjdeleted.2 (by simp)

section FiniteCharging

variable {β : Type*} [DecidableEq α] [DecidableEq β]

/-- At one depth of the balanced deletion tree, pairwise-disjoint failed
blocks can be charged injectively to the final support. -/
theorem disjoint_hit_blocks_card_le (nodes : Finset β) (blocks : β → Finset α)
    (finalSupport : Finset α)
    (hhit : ∀ a ∈ nodes, (blocks a ∩ finalSupport).Nonempty)
    (hdisj : ∀ a ∈ nodes, ∀ b ∈ nodes, a ≠ b → Disjoint (blocks a) (blocks b)) :
    nodes.card ≤ finalSupport.card := by
  classical
  have hwitness : ∀ a : nodes, ∃ x, x ∈ blocks a ∧ x ∈ finalSupport := by
    intro a
    rcases hhit a a.property with ⟨x, hx⟩
    exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  choose rep hblock hfinal using hwitness
  let f : nodes → finalSupport := fun a => ⟨rep a, hfinal a⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro a b hab
  have heq : rep a = rep b := congrArg Subtype.val hab
  apply Subtype.ext
  by_contra hne
  have hd := hdisj a a.property b b.property hne
  exact (Finset.disjoint_left.mp hd) (hblock a) (heq ▸ hblock b)

end FiniteCharging

section ProjectionCounterexample

open scoped BigOperators

def exampleNormal : Fin 3 → ℝ := ![6, 2, -1]
def examplePositive : Fin 3 → ℝ := ![1, 1, 8]
def exampleProjection : Fin 3 → ℝ := ![-(1 / 41), 27 / 41, 48 / 41]

theorem examplePositive_in_plane :
    (∑ i : Fin 3, exampleNormal i * examplePositive i) = 0 := by
  norm_num [Fin.sum_univ_succ, exampleNormal, examplePositive]

theorem examplePositive_strict (i : Fin 3) : 0 < examplePositive i := by
  fin_cases i <;> norm_num [examplePositive]

theorem exampleProjection_in_plane :
    (∑ i : Fin 3, exampleNormal i * exampleProjection i) = 0 := by
  norm_num [Fin.sum_univ_succ, exampleNormal, exampleProjection]

theorem exampleProjection_normal_residual (i : Fin 3) :
    1 - exampleProjection i = (7 / 41) * exampleNormal i := by
  fin_cases i <;> norm_num [exampleProjection, exampleNormal]

theorem exampleProjection_negative : exampleProjection 0 < 0 := by
  norm_num [exampleProjection]

end ProjectionCounterexample

end

end LPCompression.SupportRecovery
