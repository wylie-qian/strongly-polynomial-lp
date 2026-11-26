import LPBounds.TraceBarrier
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Matrix

/-! The block count for trace itself is attained with three inequalities
and two LP variables. Every input block selects one diagonal entry. -/
namespace LPBounds
noncomputable section
open Matrix Filter Topology

private def traceRows (r : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; -1, 0; -r, 1]

private def traceLeft {d : ℕ} (i : Fin d) : Matrix (Fin 3) (Fin d) ℝ :=
  Matrix.single 2 i (-1)

private def traceRight {d : ℕ} (i : Fin d) : Matrix (Fin d) (Fin 2) ℝ :=
  Matrix.single i 0 1

private theorem trace_loaded_rows {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    blockLoaded (traceRows 0) traceLeft traceRight W = traceRows W.trace := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockLoaded, traceRows, traceLeft, traceRight, Matrix.sum_apply, Matrix.trace]

private theorem trace_rows_optimal (r : ℝ) :
    IsGreatest (traceLPValues (traceRows r) ![1, -1, 0] ![0, 1]) r := by
  constructor
  · refine ⟨![1, r], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [Matrix.mulVec, traceRows]
    · simp
  · rintro z ⟨x, hx, hz⟩
    have h₀ := hx 0
    have h₁ := hx 1
    have h₂ := hx 2
    simp [Matrix.mulVec, traceRows] at h₀ h₁ h₂ hz
    simpa only [le_antisymm h₀ h₁, mul_one, hz] using h₂

/-- A single fixed LP representation, using exactly d double-sided blocks,
has optimum trace(W) for every real d by d input W. -/
theorem traceLP_block_attained (d : ℕ) :
    ∃ (A₀ : Matrix (Fin 3) (Fin 2) ℝ) (P : Fin d → Matrix (Fin 3) (Fin d) ℝ)
      (Q : Fin d → Matrix (Fin d) (Fin 2) ℝ) (b : Fin 3 → ℝ) (c : Fin 2 → ℝ),
      ∀ W : Matrix (Fin d) (Fin d) ℝ,
        IsGreatest (traceLPValues (blockLoaded A₀ P Q W) b c) W.trace :=
  ⟨traceRows 0, traceLeft, traceRight, ![1,-1,0], ![0,1],
    fun W => trace_loaded_rows W ▸ trace_rows_optimal W.trace⟩

/-- The local lower bound and the global construction have the same block count,
even when the dimensions of the representing LP may be chosen freely. -/
theorem traceLP_exact_block_minimum (d : ℕ) :
    IsLeast {k : ℕ | ∃ (m n : ℕ) (A₀ : Matrix (Fin m) (Fin n) ℝ)
      (P : Fin k → Matrix (Fin m) (Fin d) ℝ) (Q : Fin k → Matrix (Fin d) (Fin n) ℝ)
      (b : Fin m → ℝ) (c : Fin n → ℝ) (W₀ : Matrix (Fin d) (Fin d) ℝ) (offset : ℝ),
      ∀ᶠ W in 𝓝 W₀, IsGreatest (traceLPValues (blockLoaded A₀ P Q W) b c)
        (offset + W.trace)} d := by
  constructor
  · obtain ⟨A₀, P, Q, b, c, h⟩ := traceLP_block_attained d
    exact ⟨3, 2, A₀, P, Q, b, c, 0, 0, .of_forall (fun W => by simpa using h W)⟩
  · rintro k ⟨m, n, A₀, P, Q, b, c, W₀, offset, h⟩
    exact traceLP_block_lower A₀ P Q b c W₀ offset h

/-- For fixed invertible C, the same obstruction applies to trace(CW).
This includes any fixed U,V with invertible product C = UV. -/
theorem traceLP_invertible_weight_lower {d k m n : ℕ}
    (A₀ : Matrix (Fin m) (Fin n) ℝ) (P : Fin k → Matrix (Fin m) (Fin d) ℝ)
    (Q : Fin k → Matrix (Fin d) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (C H W₀ : Matrix (Fin d) (Fin d) ℝ) (offset : ℝ) (hl : H * C = 1) (hr : C * H = 1)
    (hopt : ∀ᶠ W in 𝓝 W₀, IsGreatest (traceLPValues (blockLoaded A₀ P Q W) b c)
      (offset + (C * W).trace)) : d ≤ k := by
  have hc : Continuous (fun Z : Matrix (Fin d) (Fin d) ℝ => H * Z) :=
    continuous_const.mul continuous_id
  have ht : Tendsto (fun Z => H * Z) (𝓝 (C * W₀)) (𝓝 W₀) := by
    simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul] using
      (hc.continuousAt (x := C * W₀)).tendsto
  apply traceLP_block_lower A₀ (fun i => P i * H) Q b c (C * W₀) offset
  filter_upwards [ht.eventually hopt] with Z hz
  change IsGreatest _ (offset + (C * (H * Z)).trace) at hz
  rw [← Matrix.mul_assoc, hr, Matrix.one_mul] at hz
  simpa only [blockLoaded, Matrix.mul_assoc] using hz

end
end LPBounds
