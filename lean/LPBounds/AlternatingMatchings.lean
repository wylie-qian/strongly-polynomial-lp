import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Matchings in a finite square bipartite support, relative to a fixed
matching. A cycle permutation on rows follows a nonmatching edge across
and the fixed matching back. Its edge set includes both edges at each
moved row. For edge-disjoint simple cycles the admissible matchings are
in bijection with the subsets of admissible single-cycle flips. -/

namespace LPBounds

noncomputable section

open Equiv
open scoped BigOperators

universe u v w x
variable {Row : Type u} {Col : Type v} [Fintype Row] [DecidableEq Row]

/-- The matching described by `σ` assigns column `M (σ i)` to row `i`. -/
def SupportedMatchingPerm (E : Row → Col → Prop) (M : Row ≃ Col)
    (σ : Perm Row) : Prop := ∀ i, E i (M (σ i))

/-- Bipartite edges of the flip relative to `M`, restricted to its moved rows. -/
def matchingFlipEdges (M : Row ≃ Col) (σ : Perm Row) : Set (Row × Col) :=
  {e | e.1 ∈ σ.support ∧ (e.2 = M e.1 ∨ e.2 = M (σ e.1))}

/-- A flip embedded in an arbitrary rectangular bipartite graph. Each
moved label supplies a distinct row and a distinct column. -/
def embeddedMatchingFlip {I : Type*} (r : I ↪ Row) (c : I ↪ Col) (σ : Perm I) :
    Set (Row × Col) :=
  {e | ∃ i, σ i ≠ i ∧ (e = (r i, c i) ∨ e = (r i, c (σ i)))}

/-- An even simple cycle, encoded by a finite cyclic permutation and
two embeddings into the row and column vertices. This definition applies
also when the two parts of the ambient graph have different sizes. -/
def IsBipartiteCycleEdges (E : Row → Col → Prop) (C : Set (Row × Col)) : Prop :=
  ∃ (I : Type u) (r : I ↪ Row) (c : I ↪ Col) (σ : Perm I),
    Finite I ∧ σ.IsCycle ∧ C = embeddedMatchingFlip r c σ ∧ ∀ e ∈ C, E e.1 e.2

/-- Every edge is in at most one simple cycle. Forest components are allowed. -/
def BipartiteCyclesEdgeDisjoint (E : Row → Col → Prop) : Prop :=
  ∀ C, IsBipartiteCycleEdges E C → ∀ D, IsBipartiteCycleEdges E D →
    C ≠ D → Disjoint C D

omit [Fintype Row] [DecidableEq Row] in
theorem embeddedMatchingFlip_map {I : Type*} {R : Type w} {K : Type x}
    (r : I ↪ Row) (c : I ↪ Col) (σ : Perm I) (ρ : Row ↪ R) (κ : Col ↪ K) :
    Prod.map ρ κ '' embeddedMatchingFlip r c σ =
      embeddedMatchingFlip (r.trans ρ) (c.trans κ) σ := by
  ext e
  constructor
  · rintro ⟨_, ⟨i, hi, rfl | rfl⟩, rfl⟩
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact ⟨(r i, c i), ⟨i, hi, Or.inl rfl⟩, rfl⟩
    · exact ⟨(r i, c (σ i)), ⟨i, hi, Or.inr rfl⟩, rfl⟩

omit [Fintype Row] [DecidableEq Row] in
/-- Selecting rows and columns preserves the edge-cactus property. -/
theorem bipartiteCyclesEdgeDisjoint_submatrix {R : Type u} {K : Type x}
    {E : R → K → Prop} (hE : BipartiteCyclesEdgeDisjoint E)
    (ρ : Row ↪ R) (κ : Col ↪ K) :
    BipartiteCyclesEdgeDisjoint (fun i j => E (ρ i) (κ j)) := by
  let f := Prod.map ρ κ
  have hf : Function.Injective f := ρ.injective.prodMap κ.injective
  have liftCycle (C : Set (Row × Col))
      (hc : IsBipartiteCycleEdges (fun i j => E (ρ i) (κ j)) C) :
      IsBipartiteCycleEdges E (f '' C) := by
    obtain ⟨I, r, c, σ, hfin, hcyc, rfl, hsup⟩ := hc
    refine ⟨I, r.trans ρ, c.trans κ, σ, hfin, hcyc, embeddedMatchingFlip_map .., ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hsup p hp
  intro C hC D hD hne
  have hdis := hE _ (liftCycle C hC) _ (liftCycle D hD)
    (fun he => hne (Set.image_injective.mpr hf he))
  exact Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp hdis ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩

theorem matchingFlipEdges_eq_embedded (M : Row ≃ Col) (σ : Perm Row) :
    matchingFlipEdges M σ = embeddedMatchingFlip (Function.Embedding.refl Row) M.toEmbedding σ := by
  ext ⟨i, j⟩
  change (i ∈ σ.support ∧ (j = M i ∨ j = M (σ i))) ↔
    ∃ k, σ k ≠ k ∧ ((i, j) = (k, M k) ∨ (i, j) = (k, M (σ k)))
  constructor
  · rintro ⟨hi, hj | hj⟩
    · exact ⟨i, Equiv.Perm.mem_support.mp hi, Or.inl (Prod.ext rfl hj)⟩
    · exact ⟨i, Equiv.Perm.mem_support.mp hi, Or.inr (Prod.ext rfl hj)⟩
  · rintro ⟨k, hk, he | he⟩
    · cases he
      exact ⟨Equiv.Perm.mem_support.mpr hk, Or.inl rfl⟩
    · cases he
      exact ⟨Equiv.Perm.mem_support.mpr hk, Or.inr rfl⟩

theorem matchedEdge_mem_flip_iff (M : Row ≃ Col) (σ : Perm Row) (i : Row) :
    (i, M i) ∈ matchingFlipEdges M σ ↔ i ∈ σ.support := by
  simp [matchingFlipEdges]

theorem matchingFlipEdges_injective (M : Row ≃ Col) :
    Function.Injective (matchingFlipEdges M) := by
  intro σ τ h
  ext i
  by_cases hi : i ∈ σ.support
  · have he : (i, M (σ i)) ∈ matchingFlipEdges M σ := ⟨hi, Or.inr rfl⟩
    rw [h] at he
    rcases he.2 with he | he
    · exact False.elim ((Equiv.Perm.mem_support.mp hi) (M.injective he))
    · exact M.injective he
  · have hj : i ∉ τ.support := by
      simpa only [← matchedEdge_mem_flip_iff M, ← h] using hi
    exact (Equiv.Perm.notMem_support.mp hi).trans (Equiv.Perm.notMem_support.mp hj).symm

/-- Two flips that share a row share its base matching edge. -/
theorem disjointPerm_of_disjointFlipEdges (M : Row ≃ Col) {σ τ : Perm Row}
    (h : Disjoint (matchingFlipEdges M σ) (matchingFlipEdges M τ)) :
    Equiv.Perm.Disjoint σ τ := by
  apply Equiv.Perm.disjoint_iff_eq_or_eq.mpr
  intro i
  by_cases hs : σ i = i
  · exact Or.inl hs
  · right
    by_contra ht
    exact Set.disjoint_left.mp h
      ((matchedEdge_mem_flip_iff M σ i).mpr (Equiv.Perm.mem_support.mpr hs))
      ((matchedEdge_mem_flip_iff M τ i).mpr (Equiv.Perm.mem_support.mpr ht))

theorem column_mem_matchingFlipSupport {M : Row ≃ Col} {σ : Perm Row}
    {i : Row} {j : Col} (h : (i, j) ∈ matchingFlipEdges M σ) :
    M.symm j ∈ σ.support := by
  change i ∈ σ.support ∧ (j = M i ∨ j = M (σ i)) at h
  rcases h with ⟨hi, rfl | rfl⟩
  · simpa using hi
  · simpa using (Equiv.Perm.apply_mem_support.mpr hi)

/-- All supported flips consisting of one cycle and its unchanged base edges. -/
def supportedMatchingCycles (E : Row → Col → Prop) (M : Row ≃ Col) :
    Finset (Perm Row) := by
  classical
  exact Finset.univ.filter fun c => c.IsCycle ∧ SupportedMatchingPerm E M c

theorem mem_supportedMatchingCycles {E : Row → Col → Prop} {M : Row ≃ Col}
    {c : Perm Row} :
    c ∈ supportedMatchingCycles E M ↔ c.IsCycle ∧ SupportedMatchingPerm E M c := by
  classical
  simp [supportedMatchingCycles]

theorem supportedMatchingCycles_pairwise {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E) :
    (supportedMatchingCycles E M : Set (Perm Row)).Pairwise Equiv.Perm.Disjoint := by
  intro σ hs τ ht hst
  have isCycleEdges (c : Perm Row) (hc : c ∈ supportedMatchingCycles E M) :
      IsBipartiteCycleEdges E (matchingFlipEdges M c) := by
    obtain ⟨hcyc, hsup⟩ := mem_supportedMatchingCycles.mp hc
    refine ⟨Row, Function.Embedding.refl Row, M.toEmbedding, c, inferInstance, hcyc,
      matchingFlipEdges_eq_embedded M c, ?_⟩
    rintro ⟨i, j⟩ ⟨_, hj | hj⟩
    · exact hj ▸ hM i
    · exact hj ▸ hsup i
  exact disjointPerm_of_disjointFlipEdges M
    (hcactus _ (isCycleEdges σ hs) _ (isCycleEdges τ ht)
      (fun he => hst (matchingFlipEdges_injective M he)))

/-- The cycle factors of an actual matching are themselves supported,
and conversely they detect support of every used edge. -/
theorem supportedMatching_iff_cycleFactors_subset {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (σ : Perm Row) :
    SupportedMatchingPerm E M σ ↔ σ.cycleFactorsFinset ⊆ supportedMatchingCycles E M := by
  constructor
  · intro hs c hc
    obtain ⟨hc', hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
    refine mem_supportedMatchingCycles.mpr ⟨hc', fun i => ?_⟩
    by_cases hi : i ∈ c.support
    · rw [hagree i hi]
      exact hs i
    · rw [Equiv.Perm.notMem_support.mp hi]
      exact hM i
  · intro h i
    by_cases hi : i ∈ σ.support
    · obtain ⟨c, hc, hic⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
      rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hic]
      exact (mem_supportedMatchingCycles.mp (h hc)).2 i
    · rw [Equiv.Perm.notMem_support.mp hi]
      exact hM i

/-- Every subset of the alternating cycles gives exactly one perfect matching. -/
theorem existsUnique_matching_for_cycleSubset {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E)
    (s : Finset (Perm Row)) (hs : s ⊆ supportedMatchingCycles E M) :
    ∃! σ : Perm Row, SupportedMatchingPerm E M σ ∧ σ.cycleFactorsFinset = s := by
  classical
  have hd : (s : Set (Perm Row)).Pairwise Equiv.Perm.Disjoint :=
    fun _ ha _ hb hab => supportedMatchingCycles_pairwise hM hcactus (hs ha) (hs hb) hab
  let σ := s.noncommProd id (hd.mono' fun _ _ => Equiv.Perm.Disjoint.commute)
  have hσ : σ.cycleFactorsFinset = s := Equiv.Perm.cycleFactorsFinset_eq_finset.mpr
    ⟨fun c hc => (mem_supportedMatchingCycles.mp (hs hc)).1, hd, rfl⟩
  refine ⟨σ, ⟨(supportedMatching_iff_cycleFactors_subset hM σ).mpr (hσ ▸ hs), hσ⟩, ?_⟩
  intro τ hτ
  exact Equiv.Perm.cycleFactorsFinset_injective (hτ.2.trans hσ.symm)

/-- The simultaneous flip of a selected subset. For arguments outside the
powerset, return the identity so indexed determinant sums have a total map. -/
def cactusSubsetFlip {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E)
    (s : Finset (Perm Row)) : Perm Row := by
  classical
  exact if hs : s ⊆ supportedMatchingCycles E M then
    (existsUnique_matching_for_cycleSubset hM hcactus s hs).exists.choose else 1

theorem cactusSubsetFlip_spec {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E)
    {s : Finset (Perm Row)} (hs : s ⊆ supportedMatchingCycles E M) :
    SupportedMatchingPerm E M (cactusSubsetFlip hM hcactus s) ∧
      (cactusSubsetFlip hM hcactus s).cycleFactorsFinset = s := by
  classical
  simpa only [cactusSubsetFlip, dite_eq_left hs] using
    (existsUnique_matching_for_cycleSubset hM hcactus s hs).exists.choose_spec

/-- The actual row-to-column matching after the selected flips. -/
def cactusSubsetMatching {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E)
    (s : Finset (Perm Row)) : Row ≃ Col := (cactusSubsetFlip hM hcactus s).trans M

theorem cactusSubsetMatching_injOn {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E) :
    Set.InjOn (cactusSubsetMatching hM hcactus)
      ↑(supportedMatchingCycles E M).powerset := by
  intro s hs t ht h
  have heq : cactusSubsetFlip hM hcactus s = cactusSubsetFlip hM hcactus t := by
    ext i
    exact M.injective (Equiv.congr_fun h i)
  exact (cactusSubsetFlip_spec hM hcactus (Finset.mem_powerset.mp hs)).2.symm.trans
    ((congrArg Equiv.Perm.cycleFactorsFinset heq).trans
      (cactusSubsetFlip_spec hM hcactus (Finset.mem_powerset.mp ht)).2)

theorem supported_iff_exists_cactusSubsetMatching {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E) (P : Row ≃ Col) :
    (∀ i, E i (P i)) ↔ ∃ s ∈ (supportedMatchingCycles E M).powerset,
      cactusSubsetMatching hM hcactus s = P := by
  constructor
  · intro hp
    let σ : Perm Row := P.trans M.symm
    have hσ : SupportedMatchingPerm E M σ := by
      intro i
      simpa [σ] using hp i
    have hs := (supportedMatching_iff_cycleFactors_subset hM σ).mp hσ
    have hf := Equiv.Perm.cycleFactorsFinset_injective (cactusSubsetFlip_spec hM hcactus hs).2
    refine ⟨σ.cycleFactorsFinset, Finset.mem_powerset.mpr hs, ?_⟩
    ext i
    change M (cactusSubsetFlip hM hcactus σ.cycleFactorsFinset i) = P i
    rw [hf]
    simp [σ]
  · rintro ⟨s, hs, rfl⟩
    exact (cactusSubsetFlip_spec hM hcactus (Finset.mem_powerset.mp hs)).1

theorem unsupported_edge_outside_cactusSubsetMatching {E : Row → Col → Prop}
    {M : Row ≃ Col} (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E)
    (P : Row ≃ Col)
    (houtside : ∀ s ∈ (supportedMatchingCycles E M).powerset, cactusSubsetMatching hM hcactus s ≠ P) :
    ∃ i, ¬ E i (P i) := by
  classical
  by_contra! h
  obtain ⟨s, hs, heq⟩ := (supported_iff_exists_cactusSubsetMatching hM hcactus P).mp h
  exact houtside s hs heq

/-- Actual row-to-column perfect matchings versus subsets of the allowed flips. -/
def cactusMatchingEquiv {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E) :
    {P : Row ≃ Col // ∀ i, E i (P i)} ≃
      {s : Finset (Perm Row) // s ∈ (supportedMatchingCycles E M).powerset} := by
  classical
  let relative (P : Row ≃ Col) : Perm Row := P.trans M.symm
  let toSubset (P : {P : Row ≃ Col // ∀ i, E i (P i)}) :
      {s : Finset (Perm Row) // s ∈ (supportedMatchingCycles E M).powerset} :=
    ⟨(relative P.1).cycleFactorsFinset, Finset.mem_powerset.mpr
      ((supportedMatching_iff_cycleFactors_subset hM _).mp
        (fun i => by simpa [relative] using P.property i))⟩
  apply Equiv.ofBijective toSubset
  constructor
  · intro P Q h
    have hr : relative P.1 = relative Q.1 :=
      Equiv.Perm.cycleFactorsFinset_injective (congrArg Subtype.val h)
    apply Subtype.ext
    ext i
    exact M.symm.injective (Equiv.congr_fun hr i)
  · rintro ⟨s, hs⟩
    obtain ⟨σ, ⟨hadm, hfac⟩, _⟩ :=
      existsUnique_matching_for_cycleSubset hM hcactus s (Finset.mem_powerset.mp hs)
    refine ⟨⟨σ.trans M, hadm⟩, Subtype.ext ?_⟩
    suffices relative (σ.trans M) = σ by
      change (relative (σ.trans M)).cycleFactorsFinset = s
      rwa [this]
    ext i
    simp [relative]

theorem card_cactus_perfectMatchings {E : Row → Col → Prop} {M : Row ≃ Col}
    (hM : ∀ i, E i (M i)) (hcactus : BipartiteCyclesEdgeDisjoint E) :
    Nat.card {P : Row ≃ Col // ∀ i, E i (P i)} = 2 ^ (supportedMatchingCycles E M).card := by
  classical
  rw [Nat.card_congr (cactusMatchingEquiv hM hcactus), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powerset]

end
end LPBounds
