import LPBounds.SharpLP
import LPBounds.RegularContinuity
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Dense input promises for finite adaptive comparison trees. -/

namespace LPBounds

open Filter Topology
noncomputable section

variable {m n : ℕ}

/-- A rational instance stores every matrix and both parameter vectors over ℚ. -/
abbrev QLPData (m n : ℕ) :=
  (Fin m × Fin n → ℚ) × (Fin m → ℚ) × (Fin n → ℚ)

def realizeQLP (q : QLPData m n) : LPData m n :=
  (fun ij => (q.1 ij : ℝ), fun i => (q.2.1 i : ℝ), fun j => (q.2.2 j : ℝ))

theorem denseRange_realizeQLP : DenseRange (realizeQLP (m := m) (n := n)) := by
  have hd (ι : Type) : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  exact (hd (Fin m × Fin n)).prodMap ((hd (Fin m)).prodMap (hd (Fin n)))

private theorem continuous_pairing_data :
    Continuous (fun d : LPData m n => matrixPairing d.1 d.2.1 d.2.2) := by
  unfold matrixPairing
  fun_prop

private theorem extend_on_dense_open {D : Type*} [TopologicalSpace D] {S W : Set D}
    (hd : Dense S) (ho : IsOpen W) {f g : D → ℝ}
    (hf : ContinuousOn f W) (hg : ContinuousOn g W) (he : Set.EqOn f g (S ∩ W)) :
    Set.EqOn f g W := by
  apply he.of_subset_closure hf hg Set.inter_subset_right
  intro x hx
  apply mem_closure_iff.2
  intro Z hZ hxZ
  obtain ⟨y, hy, hS⟩ := hd.inter_open_nonempty (Z ∩ W) (hZ.inter ho) ⟨x, hxZ, hx⟩
  exact ⟨y, hy.1, hS, hy.2⟩

/-- On every open positive domain, correctness and defined division only on a
dense promise suffice. A single actually reached leaf costs at least m*n,
and all promised inputs on one open patch follow that leaf. -/
theorem layeredLP_dense_open_leaf_lower (tree : BranchTree (LPData m n) (LPLeaf m n))
    (S : Set (LPData m n)) (hS : Dense S) {U : Set (LPData m n)}
    (hU : IsOpen U) (hne : U.Nonempty) (hpos : U ⊆ positiveData m n)
    (bias : ∀ p, tree.HasLeaf p → continuousBiases p.code)
    (regular : ∀ d ∈ U, d ∈ S → regularRun d.2 (tree.eval d).code (fun _ => 0) d.1)
    (correct : ∀ d ∈ U, d ∈ S → IsGreatest (objectiveValues d) ((tree.eval d).value d)) :
    ∃ (p : LPLeaf m n) (V : Set (LPData m n)) (d : LPData m n),
      tree.HasLeaf p ∧ IsOpen V ∧ d ∈ V ∧ d ∈ S ∧ V ⊆ U ∧
      (∀ z ∈ V, tree.eval z = p) ∧ m * n ≤ binaryCost p.code := by
  obtain ⟨p, V, hp, hVo, hVn, hVU, hpath⟩ := tree.exists_open_leaf hU hne
  obtain ⟨d, hdV, hdS⟩ := hS.inter_open_nonempty V hVo hVn
  have hr := regular d (hVU hdV) hdS
  rw [hpath d hdV] at hr
  let W := V ∩ {z : LPData m n | regularRun z.2 p.code (fun _ => 0) z.1}
  have hWo : IsOpen W := hVo.inter (regular_register_isOpen p.code (bias p hp))
  have hdW : d ∈ W := ⟨hdV, hr⟩
  have hval : Set.EqOn p.value (fun z => matrixPairing z.1 z.2.1 z.2.2) W := by
    apply extend_on_dense_open hS hWo
    · intro z hz
      exact (regular_register_continuousAt p.code p.output z hz.2).continuousWithinAt
    · exact continuous_pairing_data.continuousOn
    · intro z hz
      have hzU := hVU hz.2.1
      have answer := correct z hzU hz.1
      rw [hpath z hz.2.1] at answer
      exact answer.unique (layeredLP_optimum z (hpos hzU))
  refine ⟨p, W, d, hp, hWo, hdW, hdS, Set.inter_subset_left.trans hVU,
    fun z hz => hpath z hz.1, ?_⟩
  apply regular_register_pairing_lower p.code p.output d.1 d.2 hr
  filter_upwards [hWo.mem_nhds hdW] with z hz
  exact hval hz

/-- The actual expensive input has rational coordinates. The algorithm is
only required to be correct, and to avoid zero divisors, on those inputs. -/
theorem layeredLP_rational_open_leaf_lower (tree : BranchTree (LPData m n) (LPLeaf m n))
    {U : Set (LPData m n)} (hU : IsOpen U) (hne : U.Nonempty) (hpos : U ⊆ positiveData m n)
    (bias : ∀ p, tree.HasLeaf p → continuousBiases p.code)
    (regular : ∀ q : QLPData m n, let d := realizeQLP q
      d ∈ U → regularRun d.2 (tree.eval d).code (fun _ => 0) d.1)
    (correct : ∀ q : QLPData m n, let d := realizeQLP q
      d ∈ U → IsGreatest (objectiveValues d) ((tree.eval d).value d)) :
    ∃ (p : LPLeaf m n) (V : Set (LPData m n)) (q : QLPData m n),
      tree.HasLeaf p ∧ IsOpen V ∧ realizeQLP q ∈ V ∧ V ⊆ U ∧
      (∀ z ∈ V, tree.eval z = p) ∧ m * n ≤ binaryCost p.code := by
  obtain ⟨p, V, d, hp, hVo, hdV, ⟨q, rfl⟩, hVU, hpath, hcost⟩ :=
    layeredLP_dense_open_leaf_lower tree (Set.range realizeQLP) denseRange_realizeQLP
      hU hne hpos bias
      (fun _ hz ⟨q, hq⟩ => hq ▸ regular q (hq.symm ▸ hz))
      (fun _ hz ⟨q, hq⟩ => hq ▸ correct q (hq.symm ▸ hz))
  exact ⟨p, V, q, hp, hVo, hdV, hVU, hpath, hcost⟩

/-- Exact scalar optimal values on positive rational data force m*n
executed multiplications or regular divisions on a positive rational input. -/
theorem layeredLP_rational_sharp_lower (tree : BranchTree (LPData m n) (LPLeaf m n))
    (bias : ∀ p, tree.HasLeaf p → continuousBiases p.code)
    (regular : ∀ q : QLPData m n, let d := realizeQLP q
      d ∈ positiveData m n → regularRun d.2 (tree.eval d).code (fun _ => 0) d.1)
    (correct : ∀ q : QLPData m n, let d := realizeQLP q
      d ∈ positiveData m n → IsGreatest (objectiveValues d) ((tree.eval d).value d)) :
    ∃ q : QLPData m n, realizeQLP q ∈ positiveData m n ∧
      m * n ≤ binaryCost (tree.eval (realizeQLP q)).code := by
  obtain ⟨p, V, q, _, _, hq, hVU, hpath, hcost⟩ :=
    layeredLP_rational_open_leaf_lower tree positiveData_isOpen positiveData_nonempty
      Set.Subset.rfl bias regular correct
  exact ⟨q, hVU hq, hpath (realizeQLP q) hq ▸ hcost⟩

end
end LPBounds
