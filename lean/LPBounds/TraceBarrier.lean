import LPBounds.TraceDirection
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# Trace values in a linear program with two-sided matrix blocks

A single feasible primal point witnesses a lower bound on a maximization
problem. Fewer than `d` observed products of the variable matrix with fixed
vectors leave a positive-trace perturbation invisible. Moving a small distance
in its negative direction preserves the feasible point but lowers the claimed
optimal value. The constraint matrix may change rank along this perturbation.
-/

namespace LPBounds

open Set Filter Topology

variable {d m n k : ℕ}

/-- Objective values attained by the LP with free variables, constraints
`A.mulVec x ≤ b` and a fixed linear objective. -/
def traceLPValues (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    Set ℝ := {z | ∃ x : Fin n → ℝ, A.mulVec x ≤ b ∧ dotProduct c x = z}

/-- Loading `W` into the constraint matrix through fixed left and right blocks. -/
def blockLoaded (A₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Fin k → Matrix (Fin m) (Fin d) ℝ) (Q : Fin k → Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  A₀ + ∑ i, (P i * W) * Q i

/-- It is enough to preserve feasibility of a base optimizer. The vector
observations can depend on that point and need not be specified in advance. -/
theorem traceLP_observation_lower
    (A : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (W₀ : Matrix (Fin d) (Fin d) ℝ) (offset : ℝ)
    (hopt : ∀ᶠ W in 𝓝 W₀, IsGreatest (traceLPValues (A W) b c) (offset + W.trace))
    (hpreserve : ∀ x : Fin n → ℝ, (A W₀).mulVec x ≤ b →
      dotProduct c x = offset + W₀.trace → ∃ v : Fin k → Fin d → ℝ,
      ∀ D : Matrix (Fin d) (Fin d) ℝ, (∀ i, D.mulVec (v i) = 0) →
        (A (W₀ + D)).mulVec x ≤ b) :
    d ≤ k := by
  by_contra! hk
  have atBase : IsGreatest (traceLPValues (A W₀) b c) (offset + W₀.trace) :=
    hopt.self_of_nhds
  obtain ⟨x, hx, hv⟩ := atBase.1
  obtain ⟨v, hstable⟩ := hpreserve x hx hv
  obtain ⟨D, hzero, htrace⟩ := exists_trace_direction hk v
  have hc : Continuous (fun t : ℝ => W₀ + (-t) • D) :=
    continuous_const.add (continuous_neg.smul continuous_const)
  have htend : Tendsto (fun t : ℝ => W₀ + (-t) • D) (𝓝 0) (𝓝 W₀) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hnear : ∀ᶠ t : ℝ in 𝓝 0,
      IsGreatest (traceLPValues (A (W₀ + (-t) • D)) b c) (offset + (W₀ + (-t) • D).trace) :=
    htend.eventually hopt
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let t := e / 2
  have ht : 0 < t := half_pos he
  have htOpt : IsGreatest (traceLPValues (A (W₀ + (-t) • D)) b c)
      (offset + (W₀ + (-t) • D).trace) :=
    hball (by simpa [t, Metric.mem_ball, Real.dist_eq, abs_of_pos he] using half_lt_self he)
  have hx' := hstable ((-t) • D) (fun i => by rw [Matrix.smul_mulVec, hzero, smul_zero])
  have hle := htOpt.2 (show offset + W₀.trace ∈ traceLPValues (A (W₀ + (-t) • D)) b c
    from ⟨x, hx', hv⟩)
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, neg_mul] at hle
  linarith only [hle, mul_pos ht htrace]

/-- At each primal point `x`, the complete change in the constraint left-hand
side is invisible if `D` annihilates the vectors `(Q i).mulVec x`. -/
theorem blockLoaded_mulVec_eq (A₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Fin k → Matrix (Fin m) (Fin d) ℝ) (Q : Fin k → Matrix (Fin d) (Fin n) ℝ)
    (W D : Matrix (Fin d) (Fin d) ℝ) (x : Fin n → ℝ)
    (hn : ∀ i, D.mulVec ((Q i).mulVec x) = 0) :
    (blockLoaded A₀ P Q (W + D)).mulVec x = (blockLoaded A₀ P Q W).mulVec x := by
  classical
  simp only [blockLoaded, Matrix.add_mulVec, Matrix.sum_mulVec]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, hn, add_zero]

/-- A local exact trace value in the two-sided-block LP requires at least
`d` blocks, for any number of constraints and any number of variables. -/
theorem traceLP_block_lower (A₀ : Matrix (Fin m) (Fin n) ℝ)
    (P : Fin k → Matrix (Fin m) (Fin d) ℝ) (Q : Fin k → Matrix (Fin d) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (W₀ : Matrix (Fin d) (Fin d) ℝ) (offset : ℝ)
    (hopt : ∀ᶠ W in 𝓝 W₀, IsGreatest (traceLPValues (blockLoaded A₀ P Q W) b c)
      (offset + W.trace)) :
    d ≤ k := by
  apply traceLP_observation_lower (blockLoaded A₀ P Q) b c W₀ offset hopt
  intro x hx _
  exact ⟨fun i => (Q i).mulVec x, fun D h => (blockLoaded_mulVec_eq A₀ P Q W₀ D x h).le.trans hx⟩

end LPBounds
