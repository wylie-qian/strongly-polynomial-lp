import LPBounds.Bilinear
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A full-dimensional family on positive data, with fixed objective and right-hand side.
The scalar maximum is attained at all upper bounds of a four-layer linear program. -/
namespace LPBounds

open scoped BigOperators
variable {m n : ℕ}

abbrev LPData (m n : ℕ) :=
  (Fin m × Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)

def rowProduct (X : Fin m × Fin n → ℝ) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j, X (i, j) * x j

/-- The variables are t, x, y, z. Each has two linear inequalities.
Only coefficients of the constraint matrix depend on the input. -/
def layeredFeasible (d : LPData m n) (t : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) (z : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ (∀ j, 0 ≤ x j ∧ x j ≤ d.2.2 j * t) ∧
    (∀ i, 0 ≤ y i ∧ y i ≤ rowProduct d.1 x i) ∧
    0 ≤ z ∧ z ≤ ∑ i, d.2.1 i * y i

def objectiveValues (d : LPData m n) : Set ℝ :=
  {z | ∃ t x y, layeredFeasible d t x y z}

def positiveData (m n : ℕ) : Set (LPData m n) :=
  {d | (∀ a, 0 < d.1 a) ∧ (∀ i, 0 < d.2.1 i) ∧ (∀ j, 0 < d.2.2 j)}

theorem positiveData_isOpen : IsOpen (positiveData m n) := by
  change IsOpen ({d : LPData m n | ∀ a, 0 < d.1 a} ∩
    ({d : LPData m n | ∀ i, 0 < d.2.1 i} ∩ {d : LPData m n | ∀ j, 0 < d.2.2 j}))
  apply IsOpen.inter
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const
      ((continuous_apply a).comp continuous_fst)
  apply IsOpen.inter
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  · rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      ((continuous_apply j).comp (continuous_snd.comp continuous_snd))

theorem positiveData_nonempty : (positiveData m n).Nonempty :=
  ⟨(fun _ => 1, fun _ => 1, fun _ => 1), fun _ => zero_lt_one,
    fun _ => zero_lt_one, fun _ => zero_lt_one⟩

theorem matrixPairing_eq_dot_rows (d : LPData m n) :
    matrixPairing d.1 d.2.1 d.2.2 = ∑ i, d.2.1 i * rowProduct d.1 d.2.2 i := by
  simp [matrixPairing, rowProduct, Finset.mul_sum, mul_assoc]

/-- The exact optimal objective of the actual inequality family. -/
theorem layeredLP_optimum (d : LPData m n) (hd : d ∈ positiveData m n) :
    IsGreatest (objectiveValues d) (matrixPairing d.1 d.2.1 d.2.2) := by
  obtain ⟨hX, hu, hv⟩ := hd
  have hrow : ∀ i, 0 ≤ rowProduct d.1 d.2.2 i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hX (i,j)).le (hv j).le
  rw [matrixPairing_eq_dot_rows]
  constructor
  · refine ⟨1, d.2.2, rowProduct d.1 d.2.2, zero_le_one, le_rfl, ?_, ?_, ?_, le_rfl⟩
    · intro j
      exact ⟨(hv j).le, by simp⟩
    · intro i
      exact ⟨hrow i, le_rfl⟩
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i).le (hrow i)
  · rintro z ⟨t, x, y, _, ht, hx, hy, _, hz⟩
    have hbound (j) : x j ≤ d.2.2 j := calc
      x j ≤ d.2.2 j * t := (hx j).2
      _ ≤ d.2.2 j * 1 := mul_le_mul_of_nonneg_left ht (hv j).le
      _ = d.2.2 j := mul_one _
    apply hz.trans
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hu i).le
    apply (hy i).2.trans
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbound j) (hX (i,j)).le

end LPBounds
