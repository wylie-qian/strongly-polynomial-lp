import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic

/-! A trace-changing matrix perturbation invisible to fewer than `d` vector queries. -/

namespace LPBounds

/-- Given fewer than `d` query vectors, one matrix annihilates all of them while
having positive trace. The witness is the outer product of a nonzero vector in
the common orthogonal complement with itself. -/
theorem exists_trace_direction {k d : ℕ} (hk : k < d) (v : Fin k → Fin d → ℝ) :
    ∃ D : Matrix (Fin d) (Fin d) ℝ, (∀ i, D.mulVec (v i) = 0) ∧ 0 < D.trace := by
  classical
  let V : Matrix (Fin k) (Fin d) ℝ := Matrix.of v
  have hker : ∃ w : Fin d → ℝ, V.mulVecLin w = 0 ∧ w ≠ 0 := by
    by_contra! h
    have hinj : Function.Injective V.mulVecLin :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    exact hk.not_ge hle
  obtain ⟨w, hw, hn⟩ := hker
  refine ⟨Matrix.vecMulVec w w, ?_, ?_⟩
  · intro i
    have hzero : dotProduct (v i) w = 0 := congrFun hw i
    rw [Matrix.vecMulVec_mulVec, dotProduct_comm w (v i), hzero]
    simp
  · rw [Matrix.trace_vecMulVec]
    have hs : ∃ j, w j ≠ 0 := by
      by_contra! hz
      exact hn (funext hz)
    obtain ⟨j, hj⟩ := hs
    exact Finset.sum_pos' (fun t _ => mul_self_nonneg (w t))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

end LPBounds
