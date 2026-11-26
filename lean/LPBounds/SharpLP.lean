import LPBounds.GeneralLP
import LPBounds.Elimination
import LPBounds.SharpUpper

/-! Elimination for ordinary multiplication and division on an actually executed LP trace. -/
namespace LPBounds

open Filter Topology
variable {m n : ℕ}

/-- A pointwise-terminating comparison algorithm for exact LP optimal values.
On a nonempty open set its ordinary register program needs at least m*n
data-dependent multiplications/divisions, with affine instructions free. -/
theorem layeredLP_sharp_lower {σ : Type*}
    (step : σ → TerminalStep (LPData m n) σ (LPLeaf m n)) (start : σ)
    (terminates : ∀ d ∈ positiveData m n, ∃ t p, runFor step t start d = some p)
    (regular : ∀ d ∈ positiveData m n, ∀ t p, runFor step t start d = some p →
      regularRun d.2 p.code (fun _ => 0) d.1)
    (correct : ∀ d ∈ positiveData m n, ∀ t p, runFor step t start d = some p →
      IsGreatest (objectiveValues d) (p.value d)) :
    ∃ (t : ℕ) (p : LPLeaf m n) (V : Set (LPData m n)),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ positiveData m n ∧
      (∀ d ∈ V, runFor step t start d = some p) ∧ m * n ≤ binaryCost p.code := by
  obtain ⟨t, p, V, hop, hne, hpos, hpath⟩ :=
    exists_open_terminal_run_of_traces step start positiveData_isOpen positiveData_nonempty terminates
  refine ⟨t, p, V, hop, hne, hpos, hpath, ?_⟩
  obtain ⟨⟨X₀, p₀⟩, hx⟩ := hne
  apply regular_register_pairing_lower p.code p.output X₀ p₀
    (regular _ (hpos hx) t p (hpath _ hx))
  filter_upwards [hop.mem_nhds hx] with d hd
  exact (correct d (hpos hd) t p (hpath d hd)).unique (layeredLP_optimum d (hpos hd))

/-- Exact minimum for a single regular register program solving the promised
LP family. Continuous functions of the two query vectors are free biases. -/
theorem layeredLP_exact_gate_minimum (m n : ℕ) :
    IsLeast {g : ℕ | ∃ p : LPLeaf m n, binaryCost p.code = g ∧
      ∀ d ∈ positiveData m n, regularRun d.2 p.code (fun _ => 0) d.1 ∧
        IsGreatest (objectiveValues d) (p.value d)} (m * n) := by
  constructor
  · exact ⟨exactPairingProgram m n, exactPairingProgram_cost m n, fun d hd =>
      ⟨exactPairingProgram_regular d.1 d.2, exactPairingProgram_optimal d hd⟩⟩
  · rintro _ ⟨p, rfl, hp⟩
    obtain ⟨⟨x, q⟩, hx⟩ := positiveData_nonempty (m := m) (n := n)
    apply regular_register_pairing_lower p.code p.output x q (hp _ hx).1
    filter_upwards [positiveData_isOpen.mem_nhds hx] with d hd
    exact (hp d hd).2.unique (layeredLP_optimum d hd)

end LPBounds
