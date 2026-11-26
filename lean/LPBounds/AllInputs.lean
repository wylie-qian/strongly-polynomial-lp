import LPBounds.LayeredLP
import LPBounds.Circuit
import LPBounds.Branch
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Basic

/-!
# A gate lower bound using all coefficients of the layered LP

A translation invisible to the two affine inputs of every nonlinear gate
can change the output by a constant. For the trilinear optimum this forces
all three components of the translation to vanish, already on an arbitrary
nonempty open set. The proof extends the translation identity along a
univariate polynomial, so it does not require differentiable gate functions.
-/

namespace LPBounds

open Filter Set Topology
open scoped BigOperators

variable {m n : ℕ}

private noncomputable def score (z : LPData m n) : ℝ := matrixPairing z.1 z.2.1 z.2.2

private noncomputable def linePoly (z d : LPData m n) : Polynomial ℝ :=
  let lin (a b : ℝ) := Polynomial.C a + Polynomial.X * Polynomial.C b
  ∑ i, ∑ j, lin (z.2.1 i) (d.2.1 i) * lin (z.1 (i,j)) (d.1 (i,j)) *
    lin (z.2.2 j) (d.2.2 j)

private theorem linePoly_eval (z d : LPData m n) (t : ℝ) :
    (linePoly z d).eval t = score (z + t • d) := by
  simp [linePoly, score, matrixPairing, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Equality of a translate of the trilinear value up to a constant on an
open set implies the same equality everywhere. Only the value polynomial
is extended; the actual program may be arbitrary away from its branch. -/
private theorem extend_displacement (W : Set (LPData m n)) (hW : IsOpen W)
    (hw : W.Nonempty) (d : LPData m n) (k : ℝ)
    (h : ∀ x ∈ W, score (x + d) = score x + k) :
    ∀ x, score (x + d) = score x + k := by
  obtain ⟨b, hb⟩ := hw
  intro x
  let v := x - b
  have hc : Continuous (fun t : ℝ => b + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnear : {t : ℝ | b + t • v ∈ W} ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hb)
  have hp : linePoly (b + d) v = linePoly b v + Polynomial.C k := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (infinite_of_mem_nhds 0 hnear).mono
    intro t ht
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_C, linePoly_eval]
    simpa only [add_right_comm b d (t • v)] using h _ ht
  have hp1 := congrArg (Polynomial.eval (1 : ℝ)) hp
  have hbv : b + (1 : ℝ) • v = x := by dsimp [v]; rw [one_smul]; abel
  have hbdv : b + d + (1 : ℝ) • v = x + d := by
    rw [add_right_comm, hbv]
  simpa only [Polynomial.eval_add, Polynomial.eval_C, linePoly_eval, hbv, hbdv] using hp1

private theorem score_translation_injective (hm : 0 < m) (hn : 0 < n)
    (d : LPData m n) (k : ℝ) (h : ∀ x, score (x + d) = score x + k) :
    d = 0 := by
  classical
  obtain ⟨D, a, b⟩ := d
  have hfull (X : Fin m × Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
      matrixPairing (X+D) (u+a) (v+b) = matrixPairing X u v + k :=
    h (X,u,v)
  have htrans (X : Fin m × Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
      matrixPairing X (u+a) (v+b) = matrixPairing X u v := by
    have hD := hfull 0 u v
    simp only [zero_add, matrixPairing_zero_matrix] at hD
    have hx := hfull X u v
    rw [matrixPairing_add_matrix, hD] at hx
    exact add_right_cancel hx
  have ha : a = 0 := by
    funext i
    let j : Fin n := ⟨0, hn⟩
    let X : Fin m × Fin n → ℝ := fun p => if p.1 = i then 1 else 0
    have he := htrans X 0 ((Pi.single j 1 : Fin n → ℝ) - b)
    simp [X, matrixPairing, Pi.single_apply, mul_ite] at he
    exact he
  have hb : b = 0 := by
    funext j
    let i : Fin m := ⟨0, hm⟩
    let X : Fin m × Fin n → ℝ := fun p => if p.2 = j then 1 else 0
    have he := htrans X ((Pi.single i 1 : Fin m → ℝ) - a) 0
    simp [X, matrixPairing, Pi.single_apply, mul_ite, ite_mul] at he
    exact he
  subst a; subst b
  have hk : k = 0 := by simpa using (hfull 0 0 0).symm
  have hDz : D = 0 := by
    funext p
    obtain ⟨i,j⟩ := p
    simpa [matrixPairing_units, hk] using hfull 0 (Pi.single i 1) (Pi.single j 1)
  subst D; rfl

/-- Full-coordinate kernel separation on *any* nonempty open patch. -/
theorem allInputs_kernel_zero {I : Type*}
    (hm : 0 < m) (hn : 0 < n)
    (enc : LPData m n →ₗ[ℝ] (I → ℝ))
    (f : LPData m n → ℝ) (shift : LPData m n → ℝ)
    (S : Set (LPData m n)) (hS : IsOpen S) (hse : S.Nonempty)
    (hcorrect : ∀ x ∈ S, f x = matrixPairing x.1 x.2.1 x.2.2)
    (hshift : ∀ d, enc d = 0 → ∀ x, f (x+d) = f x + shift d) :
    ∀ d, enc d = 0 → d = 0 := by
  classical
  intro d hd
  obtain ⟨x, hx⟩ := hse
  have hc : Continuous (fun t : ℝ => x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnear : {t : ℝ | x + t • d ∈ S} ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hS.mem_nhds hx)
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let t := e / 2
  have ht : 0 < t := half_pos he
  have hxt : x + t • d ∈ S :=
    hball (show t ∈ Metric.ball 0 e by simpa [t, Metric.mem_ball, Real.dist_eq, abs_of_pos he] using half_lt_self he)
  have htd : enc (t • d) = 0 := by simp [hd]
  let W := S ∩ (fun z => z + t • d) ⁻¹' S
  have hw : IsOpen W := hS.inter (hS.preimage (continuous_id.add continuous_const))
  have hnw : W.Nonempty := ⟨x,hx,hxt⟩
  have hh : ∀ z ∈ W, score (z+t • d) = score z + shift (t • d) := by
    intro z hz
    exact (hcorrect _ hz.2).symm.trans ((hshift _ htd z).trans (by rw [hcorrect z hz.1]; rfl))
  have hevery := extend_displacement W hw hnw _ _ hh
  have hzero := score_translation_injective hm hn _ _ hevery
  exact (smul_eq_zero.mp hzero).resolve_left ht.ne'

/-- A register program agreeing with the LP value on a nonempty open set
must pay for at least half of the `m*n + m + n` independent coefficient
directions. The nonlinear operation need not be multiplication or division. -/
theorem allInputs_register_lower (hm : 0 < m) (hn : 0 < n)
    (code : List (ScalarInstruction ℝ (LPData m n) Unit)) (out : ℕ)
    (S : Set (LPData m n)) (hS : IsOpen S) (hne : S.Nonempty)
    (h : ∀ x ∈ S, registerOutput code out x () = matrixPairing x.1 x.2.1 x.2.2) :
    m*n + m + n ≤ 2 * binaryCost code := by
  classical
  obtain ⟨g, port, hs⟩ := normalize_register_program code out
  let enc : LPData m n →ₗ[ℝ] (Fin (binaryCost code) × Bool → ℝ) :=
    LinearMap.pi (fun a => ((g a.1).arg a.2).matrixForm)
  have hinj : Function.Injective enc := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    apply allInputs_kernel_zero hm hn enc (fun x => evalCircuit g port x ()) port.matrixForm S hS hne
    · intro x hx; exact (hs x ()).trans (h x hx)
    · intro d hd x
      exact evalCircuit_add_of_annihilates g port x d () (fun i b => congrFun hd (i,b))
  simpa [LPData, Module.finrank_prod, Module.finrank_pi, Nat.add_assoc, Nat.mul_comm]
    using LinearMap.finrank_le_finrank_of_injective hinj

/-- A finite comparison tree solving the actual LP family must reach a leaf
with the stated cost on a nonempty open set of positive instances. -/
theorem allInputs_LP_tree_lower (hm : 0 < m) (hn : 0 < n)
    (tree : BranchTree (LPData m n) (List (ScalarInstruction ℝ (LPData m n) Unit) × ℕ))
    (h : ∀ d ∈ positiveData m n,
      IsGreatest (objectiveValues d) (registerOutput (tree.eval d).1 (tree.eval d).2 d ())) :
    ∃ leaf, tree.HasLeaf leaf ∧
      (∃ U : Set (LPData m n), IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveData m n ∧
        ∀ d ∈ U, tree.eval d = leaf) ∧ m*n + m + n ≤ 2 * binaryCost leaf.1 := by
  obtain ⟨leaf,U,hleaf,hU,hne,hsub,hpick⟩ := tree.exists_open_leaf (positiveData_isOpen) positiveData_nonempty
  refine ⟨leaf, hleaf, ⟨U,hU,hne,hsub,hpick⟩, allInputs_register_lower hm hn leaf.1 leaf.2 U hU hne ?_⟩
  intro x hx
  have hop := h x (hsub hx)
  rw [hpick x hx] at hop
  exact hop.unique (layeredLP_optimum x (hsub hx))

end LPBounds
