import LPBounds.LayeredLP
import LPBounds.Local
import LPBounds.Terminating
import Mathlib.Topology.Baire.CompleteMetrizable
import LPBounds.Circuit

/-! An arithmetic lower bound for returning one scalar optimal objective. -/
namespace LPBounds

variable {m n : ℕ}

abbrev MatrixInputs (m n : ℕ) := Fin m × Fin n → ℝ
abbrev VectorInputs (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

/-- A register program on one branch; the output is one selected register. -/
structure LPLeaf (m n : ℕ) where
  code : List (ScalarInstruction ℝ (MatrixInputs m n) (VectorInputs m n))
  output : ℕ

noncomputable def LPLeaf.value (p : LPLeaf m n) (d : LPData m n) : ℝ :=
  registerOutput p.code p.output d.1 d.2

/-- A register program giving the correct trilinear scalar on any nonempty
open set must perform at least one binary operation per two matrix entries. -/
theorem open_register_lower (p : LPLeaf m n) {U : Set (LPData m n)}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hcorrect : ∀ d ∈ U, p.value d = matrixPairing d.1 d.2.1 d.2.2) :
    m * n ≤ 2 * binaryCost p.code := by
  classical
  obtain ⟨g, port, hg⟩ := normalize_register_program p.code p.output
  let forms := fun a : Fin (binaryCost p.code) × Bool => ((g a.1).arg a.2).matrixForm
  let encode := LinearMap.pi forms
  have hker := localPairing_kernel_zero encode port.matrixForm
    (fun X u v => evalCircuit g port X (u,v)) U hU hne
    (fun X u v hd => (hg X (u,v)).trans (hcorrect (X,u,v) hd))
    (by
      intro D hz X u v
      apply evalCircuit_add_of_annihilates
      intro i b
      exact congrFun hz (i,b))
  have hdim := matrixChannels_lower_of_annihilates forms (fun D hz => hker D (funext hz))
  simpa [Nat.mul_comm] using hdim

/-- One and the same open set of positive feasible LP inputs reaches a leaf
whose *executed* register code has the stated cost. Comparisons are free. -/
theorem layeredLP_comparison_lower (tree : BranchTree (LPData m n) (LPLeaf m n))
    (correct : ∀ d ∈ positiveData m n,
      IsGreatest (objectiveValues d) ((tree.eval d).value d)) :
    ∃ (p : LPLeaf m n) (V : Set (LPData m n)),
      tree.HasLeaf p ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ positiveData m n ∧
      (∀ d ∈ V, tree.eval d = p) ∧ m * n ≤ 2 * binaryCost p.code := by
  obtain ⟨p, V, hleaf, hop, hne, hpos, hpath⟩ :=
    tree.exists_open_leaf positiveData_isOpen positiveData_nonempty
  refine ⟨p, V, hleaf, hop, hne, hpos, hpath, open_register_lower p hop hne ?_⟩
  intro d hd
  have hv := correct d (hpos hd)
  rw [hpath d hd] at hv
  exact hv.unique (layeredLP_optimum d (hpos hd))

/-- The comparison phase may have unbounded running time across inputs. Only
pointwise termination is required. A common stopping time and a costly leaf
are attained on a nonempty open set of actual inputs. -/
theorem layeredLP_terminating_lower {σ : Type*}
    (step : σ → TerminalStep (LPData m n) σ (LPLeaf m n)) (start : σ)
    (terminates : ∀ d ∈ positiveData m n, ∃ k p, runFor step k start d = some p)
    (correct : ∀ d ∈ positiveData m n, ∀ k p, runFor step k start d = some p →
      IsGreatest (objectiveValues d) (p.value d)) :
    ∃ (k : ℕ) (p : LPLeaf m n) (V : Set (LPData m n)),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ positiveData m n ∧
      (∀ d ∈ V, runFor step k start d = some p) ∧ m * n ≤ 2 * binaryCost p.code := by
  obtain ⟨k, p, V, hop, hne, hpos, hpath⟩ :=
    exists_open_terminal_run_of_traces step start positiveData_isOpen positiveData_nonempty terminates
  refine ⟨k, p, V, hop, hne, hpos, hpath, open_register_lower p hop hne ?_⟩
  intro d hd
  exact (correct d (hpos hd) k p (hpath d hd)).unique (layeredLP_optimum d (hpos hd))

end LPBounds
