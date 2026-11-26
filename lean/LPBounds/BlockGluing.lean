import LPBounds.AlternatingMatchings
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Sign.Basic

/-! Edge blocks of a bipartite matrix support. The graph input is a labeling
whose restriction to each simple cycle is constant. Different cycles may
overlap inside one block. A fixed perfect matching then assigns every row
and every column to the same edge block in all supported perfect matchings.
The determinant splits over the resulting square pieces. -/

namespace LPBounds

open Equiv
open scoped BigOperators

universe u v w

variable {Row : Type u} {Col : Type v} {B : Type w}

/-- Every simple cycle belongs to a single edge block. Bridges may get
individual labels. The label of an absent edge is immaterial. -/
def CyclesInEdgeBlocks (E : Row → Col → Prop) (tag : Row → Col → B) : Prop :=
  ∀ C, IsBipartiteCycleEdges E C → ∃ b, ∀ e ∈ C, tag e.1 e.2 = b

/-- The relation identifying two edges of the same simple support cycle. -/
def shareBipartiteCycle (E : Row → Col → Prop) (e f : Row × Col) : Prop :=
  ∃ C, IsBipartiteCycleEdges E C ∧ e ∈ C ∧ f ∈ C

/-- The quotient identifies edges along chains of shared simple cycles. -/
def cycleBlockClass (E : Row → Col → Prop) (i : Row) (j : Col) :
    Quot (shareBipartiteCycle E) := Quot.mk _ (i, j)

theorem bipartiteCycleEdges_nonempty {E : Row → Col → Prop} {C : Set (Row × Col)}
    (hC : IsBipartiteCycleEdges E C) : C.Nonempty := by
  obtain ⟨I, r, c, σ, _, ⟨i, hi, _⟩, rfl, _⟩ := hC
  exact ⟨(r i, c i), ⟨i, hi, Or.inl rfl⟩⟩

theorem cyclesIn_canonicalEdgeBlocks (E : Row → Col → Prop) :
    CyclesInEdgeBlocks E (cycleBlockClass E) := by
  intro C hC
  obtain ⟨e, he⟩ := bipartiteCycleEdges_nonempty hC
  refine ⟨Quot.mk _ e, fun f hf => ?_⟩
  exact Quot.sound ⟨C, hC, hf, he⟩

/-- Every labeling that keeps each cycle together factors through the
canonical classes; the quotient therefore identifies exactly the forced
classes of edges. -/
theorem edgeBlockLabelling_factors {E : Row → Col → Prop} {tag : Row → Col → B}
    (h : CyclesInEdgeBlocks E tag) :
    ∃ color : Quot (shareBipartiteCycle E) → B,
      ∀ i j, color (cycleBlockClass E i j) = tag i j := by
  let label : Row × Col → B := fun e => tag e.1 e.2
  have respect : ∀ e f, shareBipartiteCycle E e f → label e = label f := by
    rintro e f ⟨C, hC, he, hf⟩
    obtain ⟨_, hb⟩ := h C hC
    exact (hb e he).trans (hb f hf).symm
  exact ⟨Quot.lift label respect, fun _ _ => rfl⟩

theorem cyclesInEdgeBlocks_map {E : Row → Col → Prop} {tag : Row → Col → B}
    {L : Type*} (h : CyclesInEdgeBlocks E tag) (f : B → L) :
    CyclesInEdgeBlocks E (fun i j => f (tag i j)) := by
  intro C hC
  obtain ⟨b, hb⟩ := h C hC
  exact ⟨f b, fun e he => congrArg f (hb e he)⟩

/-- Finite support graphs admit injective natural-number names for their
canonical blocks, suitable for the ordered product of determinants below. -/
theorem finite_canonical_edgeBlock_ids [Finite Row] [Finite Col] (E : Row → Col → Prop) :
    ∃ idBlock : Quot (shareBipartiteCycle E) → ℕ, Function.Injective idBlock ∧
      CyclesInEdgeBlocks E (fun i j => idBlock (cycleBlockClass E i j)) := by
  classical
  let Q := Quot (shareBipartiteCycle E)
  let _ : Fintype Q := Fintype.ofFinite Q
  let enc : Q → ℕ := fun q => (Fintype.equivFin Q q).val
  exact ⟨enc, fun _ _ h => (Fintype.equivFin Q).injective (Fin.ext h),
    cyclesInEdgeBlocks_map (cyclesIn_canonicalEdgeBlocks E) enc⟩

theorem bipartiteCycleEdges_map {R : Type u} {K : Type*}
    {E : R → K → Prop} (ρ : Row ↪ R) (κ : Col ↪ K) {C : Set (Row × Col)}
    (hC : IsBipartiteCycleEdges (fun i j => E (ρ i) (κ j)) C) :
    IsBipartiteCycleEdges E (Prod.map ρ κ '' C) := by
  obtain ⟨I, r, c, σ, hfin, hcyc, rfl, hsup⟩ := hC
  refine ⟨I, r.trans ρ, c.trans κ, σ, hfin, hcyc, embeddedMatchingFlip_map .., ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hsup p hp

theorem cyclesInEdgeBlocks_submatrix {R : Type u} {K : Type*} {E : R → K → Prop}
    {tag : R → K → B} (ht : CyclesInEdgeBlocks E tag) (ρ : Row ↪ R) (κ : Col ↪ K) :
    CyclesInEdgeBlocks (fun i j => E (ρ i) (κ j)) (fun i j => tag (ρ i) (κ j)) := by
  intro C hC
  obtain ⟨b, hb⟩ := ht _ (bipartiteCycleEdges_map ρ κ hC)
  exact ⟨b, fun e he => hb (Prod.map ρ κ e) ⟨e, he, rfl⟩⟩

section Matching

variable [Fintype Row] [DecidableEq Row] {M : Row ≃ Col} {E : Row → Col → Prop}
  {tag : Row → Col → B}

theorem supportedCycle_flipEdges (hM : ∀ i, E i (M i)) {σ : Perm Row}
    (hσ : σ ∈ supportedMatchingCycles E M) :
    IsBipartiteCycleEdges E (matchingFlipEdges M σ) := by
  obtain ⟨hcyc, hsup⟩ := mem_supportedMatchingCycles.mp hσ
  refine ⟨Row, Function.Embedding.refl Row, M.toEmbedding, σ, inferInstance, hcyc,
    matchingFlipEdges_eq_embedded M σ, ?_⟩
  rintro ⟨i, j⟩ ⟨_, hj | hj⟩
  · exact hj ▸ hM i
  · exact hj ▸ hsup i

/-- In a supported relative matching, the new edge at a row has the block
of the original edge at that row and of the original edge at its new column. -/
theorem matching_preserves_endpoint_blocks (hM : ∀ i, E i (M i))
    (hblocks : CyclesInEdgeBlocks E tag) {σ : Perm Row} (hσ : SupportedMatchingPerm E M σ)
    (i : Row) :
    tag i (M (σ i)) = tag i (M i) ∧ tag (σ i) (M (σ i)) = tag i (M i) := by
  by_cases hi : i ∈ σ.support
  · obtain ⟨c, hc, hic⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
    have heq := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hic
    have hallow := (supportedMatching_iff_cycleFactors_subset hM σ).mp hσ hc
    obtain ⟨b, hb⟩ := hblocks _ (supportedCycle_flipEdges hM hallow)
    have h₁ := hb (i, M i) ((matchedEdge_mem_flip_iff M c i).mpr hic)
    have h₂ := hb (i, M (c i)) ⟨hic, Or.inr rfl⟩
    have h₃ := hb (c i, M (c i))
      ((matchedEdge_mem_flip_iff M c (c i)).mpr (Equiv.Perm.apply_mem_support.mpr hic))
    rw [← heq]
    exact ⟨h₂.trans h₁.symm, h₃.trans h₁.symm⟩
  · simp [Equiv.Perm.notMem_support.mp hi]

/-- The edge block at every row and at every column is unchanged if a
different perfect matching of the same support is used. -/
theorem all_perfectMatchings_same_blocks (hM : ∀ i, E i (M i))
    (hblocks : CyclesInEdgeBlocks E tag) (P : Row ≃ Col) (hP : ∀ i, E i (P i)) :
    (∀ i, tag i (P i) = tag i (M i)) ∧
      ∀ j, tag (P.symm j) j = tag (M.symm j) j := by
  let σ : Perm Row := P.trans M.symm
  have hσ : SupportedMatchingPerm E M σ := fun i => by simpa [σ] using hP i
  have hmatch := matching_preserves_endpoint_blocks hM hblocks hσ
  constructor
  · intro i
    simpa [σ] using (hmatch i).1
  · intro j
    simpa [σ] using (hmatch (P.symm j)).1.trans (hmatch (P.symm j)).2.symm

end Matching

section Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
variable [LinearOrder B]

/-- After aligning the reference matching to the diagonal, retain a matrix
entry only when both endpoints and the edge itself carry the same block. -/
def matchingBlockMask (A : Matrix n n R) (tag : n → n → B) : Matrix n n R :=
  fun i j => if tag i i = tag j j ∧ tag j i = tag j j then A i j else 0

/-- The rows of the original matrix in block `b` are `M i` for the matched
indices `i` in that block. Columns keep their original indices. The entry
mask discards edges assigned to other blocks, even at cut vertices. -/
def matchingBlockPiece (A : Matrix n n R) (M : Perm n) (tag : n → n → B) (b : B) :
    Matrix {i : n // tag i (M i) = b} {j : n // tag j (M j) = b} R :=
  fun i j => if tag j.1 (M i.1) = b then A (M i.1) j.1 else 0

theorem det_matchingBlockMask (A : Matrix n n R) {E : n → n → Prop}
    {tag : n → n → B} (hdiag : ∀ i, E i i)
    (hsup : ∀ i j, A j i ≠ 0 → E i j) (hblocks : CyclesInEdgeBlocks E tag) :
    A.det = (matchingBlockMask A tag).det := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  by_cases hσ : ∀ i, A (σ i) i ≠ 0
  · apply Finset.prod_congr rfl
    intro i _
    have hs : SupportedMatchingPerm E (Equiv.refl n) σ := fun j => hsup j (σ j) (hσ j)
    have he := matching_preserves_endpoint_blocks (M := Equiv.refl n) hdiag hblocks hs i
    change tag i (σ i) = tag i i ∧ tag (σ i) (σ i) = tag i i at he
    simp [matchingBlockMask, he.1, he.2]
  · push Not at hσ
    obtain ⟨i, hi⟩ := hσ
    have hz : matchingBlockMask A tag (σ i) i = 0 := by simp [matchingBlockMask, hi]
    rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ i) hi,
      Finset.prod_eq_zero (f := fun j => matchingBlockMask A tag (σ j) j) (Finset.mem_univ i) hz]

theorem det_matchingBlockMask_product (A : Matrix n n R) (tag : n → n → B) :
    (matchingBlockMask A tag).det = ∏ b ∈ Finset.univ.image (fun i => tag i i),
      (matchingBlockPiece A (Equiv.refl n) tag b).det := by
  classical
  have htri : Matrix.BlockTriangular (matchingBlockMask A tag) (fun i => tag i i) := by
    intro i j h
    simp [matchingBlockMask, ne_of_gt h]
  rw [htri.det]
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  ext i j
  change (if tag i.1 i.1 = tag j.1 j.1 ∧ tag j.1 i.1 = tag j.1 j.1 then
      A i.1 j.1 else 0) = (if tag j.1 i.1 = b then A i.1 j.1 else 0)
  simp [i.property, j.property]

/-- The exact determinant after one row permutation. Each factor is an
actual square submatrix of one edge block with its other entries zeroed. -/
theorem det_product_of_edgeBlocks (A : Matrix n n R) (M : Perm n) {E : n → n → Prop}
    {tag : n → n → B} (hM : ∀ i, E i (M i)) (hsup : ∀ i j, A j i ≠ 0 → E i j)
    (hblocks : CyclesInEdgeBlocks E tag) :
    (A.submatrix M id).det = ∏ b ∈ Finset.univ.image (fun i => tag i (M i)),
      (matchingBlockPiece A M tag b).det := by
  let t : n → n → B := fun i j => tag i (M j)
  let G : n → n → Prop := fun i j => E i (M j)
  have ht : CyclesInEdgeBlocks G t :=
    cyclesInEdgeBlocks_submatrix hblocks (Function.Embedding.refl n) M.toEmbedding
  calc
    (A.submatrix M id).det = (matchingBlockMask (A.submatrix M id) t).det :=
      det_matchingBlockMask _ hM (fun i j h => hsup i (M j) h) ht
    _ = ∏ b ∈ Finset.univ.image (fun i => t i i),
        (matchingBlockPiece (A.submatrix M id) (Equiv.refl n) t b).det :=
      det_matchingBlockMask_product _ t
    _ = _ := rfl

open SignType in
/-- Equal signs for the matched square pieces imply equal signs for the
original determinants. Singular pieces and empty matrices are included. -/
theorem det_sign_of_edgeBlock_pieces [LinearOrder R] [IsStrictOrderedRing R]
    (A A' : Matrix n n R) (M : Perm n) {E : n → n → Prop} {tag : n → n → B}
    (hM : ∀ i, E i (M i))
    (hsup : ∀ i j, A j i ≠ 0 → E i j) (hsup' : ∀ i j, A' j i ≠ 0 → E i j)
    (hblocks : CyclesInEdgeBlocks E tag)
    (hlocal : ∀ b ∈ Finset.univ.image (fun i => tag i (M i)),
      sign (matchingBlockPiece A M tag b).det = sign (matchingBlockPiece A' M tag b).det) :
    sign A.det = sign A'.det := by
  have hpermuted :
      sign (A.submatrix M id).det = sign (A'.submatrix M id).det := by
    rw [det_product_of_edgeBlocks A M hM hsup hblocks, det_product_of_edgeBlocks A' M hM hsup' hblocks]
    change signHom (∏ b ∈ _, _) = signHom (∏ b ∈ _, _)
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl hlocal
  have recover (X : Matrix n n R) : (X.submatrix M id).submatrix M.symm id = X := by
    ext i j
    simp [Matrix.submatrix_apply]
  calc
    sign A.det = sign (((A.submatrix M id).submatrix M.symm id).det) := by rw [recover]
    _ = sign (((A'.submatrix M id).submatrix M.symm id).det) := by
      simp only [Matrix.det_permute M.symm, sign_mul, hpermuted]
    _ = sign A'.det := by rw [recover]

end Matrix

section Minors

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [LinearOrder B]
variable {Rows : Type v} {Cols : Type u}

/-- Keep exactly the entries of one block of an ambient rectangular matrix. -/
def edgeBlockMatrix (A : Matrix Rows Cols R) (tag : Cols → Rows → B) (b : B) :
    Matrix Rows Cols R := fun i j => if tag j i = b then A i j else 0

omit [LinearOrder R] [IsStrictOrderedRing R] [LinearOrder B] in
theorem det_zero_of_missing_perfectMatching {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) {E : ι → ι → Prop} (hsup : ∀ i j, A j i ≠ 0 → E i j)
    (hnone : ¬ ∃ σ : Perm ι, ∀ i, E i (σ i)) : A.det = 0 := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hz : ¬ ∀ i, A (σ i) i ≠ 0 :=
    fun hn => hnone ⟨σ, fun i => hsup i (σ i) (hn i)⟩
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  rw [Finset.prod_eq_zero (f := fun j => A (σ j) j) (Finset.mem_univ i) hi, mul_zero]

open SignType in
/-- Equality of all signed minors of every individual edge block gives equality
of all signed minors of the original rectangular matrices. Both supports may
be contained in a common bipartite graph. -/
theorem minor_sign_of_edgeBlock_minors (A A' : Matrix Rows Cols R) {E : Cols → Rows → Prop}
    {tag : Cols → Rows → B} (hblocks : CyclesInEdgeBlocks E tag)
    (hsup : ∀ i j, A j i ≠ 0 → E i j) (hsup' : ∀ i j, A' j i ≠ 0 → E i j)
    (hlocal : ∀ (b : B) (J : Type u) [Fintype J] [DecidableEq J] (ri : J ↪ Rows) (ci : J ↪ Cols),
      sign (((edgeBlockMatrix A tag b).submatrix ri ci).det) =
        sign (((edgeBlockMatrix A' tag b).submatrix ri ci).det))
    {I : Type u} [Fintype I] [DecidableEq I] (ri : I ↪ Rows) (ci : I ↪ Cols) :
    sign (A.submatrix ri ci).det = sign (A'.submatrix ri ci).det := by
  classical
  let G : I → I → Prop := fun i j => E (ci i) (ri j)
  let t : I → I → B := fun i j => tag (ci i) (ri j)
  have hG : CyclesInEdgeBlocks G t := cyclesInEdgeBlocks_submatrix hblocks ci ri
  have hA : ∀ i j, A.submatrix ri ci j i ≠ 0 → G i j := fun i j => hsup (ci i) (ri j)
  have hA' : ∀ i j, A'.submatrix ri ci j i ≠ 0 → G i j := fun i j => hsup' (ci i) (ri j)
  by_cases hex : ∃ M : Perm I, ∀ i, G i (M i)
  · obtain ⟨M, hM⟩ := hex
    apply det_sign_of_edgeBlock_pieces _ _ M hM hA hA' hG
    intro b _
    let e := Function.Embedding.subtype (fun i : I => t i (M i) = b)
    exact hlocal b _ ((e.trans M.toEmbedding).trans ri) (e.trans ci)
  · rw [det_zero_of_missing_perfectMatching _ hA hex, det_zero_of_missing_perfectMatching _ hA' hex]

end Minors

end LPBounds
