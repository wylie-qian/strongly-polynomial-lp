import LPBounds.Elimination
import LPBounds.GeneralLP

/-!
# Attaining one charged multiplication per matrix entry

The register model admits a free continuous scalar function of the two context
vectors as the bias of an affine instruction. Use this facility to read each
coefficient `u i * v j`, multiply by the corresponding matrix entry, and
accumulate. This counts the operations in this register model.
-/

namespace LPBounds

open scoped BigOperators
noncomputable section
variable {m n : Nat}

private abbrev Instr (m n : Nat) := ScalarInstruction ℝ (MatrixInputs m n) (VectorInputs m n)

private def weight (k : Fin m × Fin n) (p : VectorInputs m n) : ℝ := p.1 k.1 * p.2 k.2

private def entryBlock (k : Fin m × Fin n) : List (Instr m n) :=
  [.affine (LinearMap.proj k) (fun _ => 0) 0 0 0 0,
   .affine 0 (weight k) 0 0 0 0,
   .binary (· * ·) 1 0,
   .affine 0 (fun _ => 0) 1 1 0 3]

private def after (code : List (Instr m n)) (x : MatrixInputs m n) (p : VectorInputs m n)
    (saved : Nat → ℝ) : Nat → ℝ :=
  code.foldl (fun regs ins => ins.execute x p regs) saved

private theorem after_block (k : Fin m × Fin n) (x : MatrixInputs m n) (p : VectorInputs m n)
    (saved : Nat → ℝ) : after (entryBlock k) x p saved 0 = x k * weight k p + saved 0 := by
  change 0 + 0 + 1 * ((x k + 0 + 0 * saved 0 + 0 * saved 0) *
    (0 + weight k p + 0 * _ + 0 * _)) + 1 * saved 0 = _
  simp

private theorem after_blocks (ks : List (Fin m × Fin n)) (x : MatrixInputs m n)
    (p : VectorInputs m n) (saved : Nat → ℝ) :
    after (ks.flatMap entryBlock) x p saved 0 =
      (ks.map (fun k => x k * weight k p)).sum + saved 0 := by
  induction ks generalizing saved with
  | nil => simp [after]
  | cons k ks ih =>
    change after (entryBlock k ++ ks.flatMap entryBlock) x p saved 0 = _
    rw [show after (entryBlock k ++ ks.flatMap entryBlock) x p saved =
      after (ks.flatMap entryBlock) x p (after (entryBlock k) x p saved) by simp [after]]
    rw [ih, after_block]
    simp only [List.map_cons, List.sum_cons]
    ac_rfl

private theorem cost_blocks (ks : List (Fin m × Fin n)) :
    binaryCost (ks.flatMap entryBlock) = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change 0 + (0 + (1 + (0 + binaryCost (ks.flatMap entryBlock)))) = ks.length + 1
    rw [ih]
    omega

private theorem regular_blocks (ks : List (Fin m × Fin n)) (x : MatrixInputs m n)
    (p : VectorInputs m n) (saved : Nat → ℝ) : regularRun p (ks.flatMap entryBlock) saved x := by
  induction ks generalizing saved with
  | nil => trivial
  | cons k ks ih =>
    have hc : Continuous (weight k) :=
      ((continuous_apply k.1).comp continuous_fst).mul ((continuous_apply k.2).comp continuous_snd)
    exact ⟨continuousAt_const, hc.continuousAt, Or.inl rfl, continuousAt_const, ih _⟩

/-- The concrete program stores its running sum in the newest register. -/
def exactPairingProgram (m n : Nat) : LPLeaf m n where
  code := (Finset.univ : Finset (Fin m × Fin n)).val.toList.flatMap entryBlock
  output := 0

theorem exactPairingProgram_cost (m n : Nat) :
    binaryCost (exactPairingProgram m n).code = m * n := by
  simp [exactPairingProgram, cost_blocks]

theorem exactPairingProgram_regular (x : MatrixInputs m n) (p : VectorInputs m n) :
    regularRun p (exactPairingProgram m n).code (fun _ => 0) x :=
  regular_blocks _ _ _ _

theorem exactPairingProgram_value (d : LPData m n) :
    (exactPairingProgram m n).value d = matrixPairing d.1 d.2.1 d.2.2 := by
  let f := fun k : Fin m × Fin n => d.1 k * weight k d.2
  change after ((Finset.univ : Finset (Fin m × Fin n)).val.toList.flatMap entryBlock) d.1 d.2 (fun _ => 0) 0 = _
  rw [after_blocks, add_zero]
  change (((Finset.univ : Finset (Fin m × Fin n)).val.toList.map f).sum) = _
  rw [Multiset.sum_map_toList]
  change (∑ k, f k) = _
  simp [f, weight, matrixPairing, Fintype.sum_prod_type, mul_comm, mul_assoc]

theorem exactPairingProgram_optimal (d : LPData m n) (hd : d ∈ positiveData m n) :
    IsGreatest (objectiveValues d) ((exactPairingProgram m n).value d) := by
  rw [exactPairingProgram_value]
  exact layeredLP_optimum d hd

end
end LPBounds
