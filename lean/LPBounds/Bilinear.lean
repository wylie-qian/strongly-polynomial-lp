import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring

/-!
# Flattening the matrix–vector product

Evaluate the matrix input on all matrix units, and the vector input on a
coordinate vector. Reading each output coordinate produces every coordinate
vector of an `m * n`-dimensional space. This applies even if the two factors
of a separated product are arbitrary functions of their respective inputs.
-/

namespace LPBounds

open Submodule
open scoped BigOperators

variable {K : Type*} [Field K] {m n r : ℕ}

/-- A subspace containing all matrix-entry unit vectors has full dimension. -/
theorem entry_count_eq_finrank_of_units_mem
    (S : Submodule K (Fin m × Fin n → K))
    (h : ∀ p : Fin m × Fin n, Pi.single p (1 : K) ∈ S) :
    m * n = Module.finrank K S := by
  classical
  have htop : S = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun K (Fin m × Fin n))).mpr
      (by simpa only [Pi.basisFun_apply] using h)
  subst S
  rw [finrank_top, Module.finrank_pi]
  simp

/-- At least `m * n` vectors are necessary to span all matrix-entry unit vectors. -/
theorem entry_count_le_of_units_mem_span
    (forms : Fin r → (Fin m × Fin n → K))
    (h : ∀ p : Fin m × Fin n, Pi.single p (1 : K) ∈ span K (Set.range forms)) :
    m * n ≤ r := by
  classical
  have htop : span K (Set.range forms) = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun K (Fin m × Fin n))).mpr
      (by simpa only [Pi.basisFun_apply] using h)
  simpa [Module.finrank_pi] using (finrank_le_of_span_eq_top htop)

/-- If a matrix–vector product is a sum of `r` separated terms, then
`r ≥ m*n`. The output coordinate may be used by the right-hand factor. -/
theorem matVec_separated_lower
    (left : Fin r → (Fin m × Fin n → K) → K)
    (right : Fin r → Fin m → (Fin n → K) → K)
    (h : ∀ (X : Fin m × Fin n → K) (v : Fin n → K) (i : Fin m),
      (∑ j, X (i, j) * v j) = ∑ a, left a X * right a i v) :
    m * n ≤ r := by
  classical
  let forms : Fin r → (Fin m × Fin n → K) := fun a p => left a (Pi.single p 1)
  apply entry_count_le_of_units_mem_span forms
  rintro ⟨i, j⟩
  let v : Fin n → K := Pi.single j 1
  have hsum : (∑ a, right a i v • forms a) = Pi.single (i, j) (1 : K) := by
    funext p
    let X : Fin m × Fin n → K := Pi.single p 1
    have hcol : (∑ c, X (i, c) * v c) = X (i, j) := by
      simp [v, Pi.single_apply, mul_ite]
    calc
      (∑ a, right a i v • forms a) p = ∑ a, left a X * right a i v := by
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, forms, X, mul_comm]
      _ = ∑ c, X (i, c) * v c := (h X v i).symm
      _ = X (i, j) := hcol
      _ = (Pi.single (i, j) (1 : K) : Fin m × Fin n → K) p := by simp [X, Pi.single_apply, eq_comm]
  rw [← hsum]
  exact Submodule.sum_mem _ (fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a)))

/-- One separated product per entry attains the lower bound. The index
type has cardinality `m * n`. -/
theorem matVec_entrywise_decomposition
    (X : Fin m × Fin n → K) (v : Fin n → K) (i : Fin m) :
    (∑ j, X (i, j) * v j) =
      ∑ p : Fin m × Fin n, X p * (if p.1 = i then v p.2 else 0) := by
  classical
  simp [Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel]

/-- A single scalar linear-programming value can contain every matrix entry
when the left and right vectors are allowed to vary. -/
def matrixPairing (X : Fin m × Fin n → K) (u : Fin m → K) (v : Fin n → K) : K :=
  ∑ i, ∑ j, u i * X (i, j) * v j

@[simp] theorem matrixPairing_zero_left (X : Fin m × Fin n → K) (v : Fin n → K) :
    matrixPairing X 0 v = 0 := by simp [matrixPairing]

@[simp] theorem matrixPairing_zero_matrix (u : Fin m → K) (v : Fin n → K) :
    matrixPairing (0 : Fin m × Fin n → K) u v = 0 := by simp [matrixPairing]

theorem matrixPairing_units (X : Fin m × Fin n → K) (i : Fin m) (j : Fin n) :
    matrixPairing X (Pi.single i 1) (Pi.single j 1) = X (i, j) := by
  classical
  simp [matrixPairing, Pi.single_apply, ite_mul, mul_ite]

/-- The `i,j` coefficient of the matrix is the mixed finite difference of
the value with respect to its left and right test vectors. -/
theorem matrixPairing_add_left (X : Fin m × Fin n → K) (u a : Fin m → K) (v : Fin n → K) :
    matrixPairing X (u + a) v = matrixPairing X u v + matrixPairing X a v := by
  simp [matrixPairing, add_mul, Finset.sum_add_distrib]

theorem matrixPairing_add_right (X : Fin m × Fin n → K) (u : Fin m → K) (v b : Fin n → K) :
    matrixPairing X u (v + b) = matrixPairing X u v + matrixPairing X u b := by
  simp [matrixPairing, mul_add, Finset.sum_add_distrib]

theorem matrixPairing_add_matrix (X D : Fin m × Fin n → K) (u : Fin m → K) (v : Fin n → K) :
    matrixPairing (X + D) u v = matrixPairing X u v + matrixPairing D u v := by
  simp [matrixPairing, mul_add, add_mul, Finset.sum_add_distrib]

theorem matrixPairing_smul_left (X : Fin m × Fin n → K) (s : K) (u : Fin m → K)
    (v : Fin n → K) :
    matrixPairing X (s • u) v = s * matrixPairing X u v := by
  simp [matrixPairing, Finset.mul_sum, mul_assoc]

theorem matrixPairing_smul_right (X : Fin m × Fin n → K) (t : K) (u : Fin m → K)
    (v : Fin n → K) :
    matrixPairing X u (t • v) = t * matrixPairing X u v := by
  simp [matrixPairing, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem matrixPairing_smul_matrix (X : Fin m × Fin n → K) (t : K) (u : Fin m → K)
    (v : Fin n → K) :
    matrixPairing (t • X) u v = t * matrixPairing X u v := by
  simp [matrixPairing, Finset.mul_sum, mul_comm, mul_left_comm]

theorem matrixPairing_box_difference (X : Fin m × Fin n → K)
    (u : Fin m → K) (v : Fin n → K) (i : Fin m) (j : Fin n) (s t : K) :
    (matrixPairing X (u + s • Pi.single i 1) (v + t • Pi.single j 1)
      - matrixPairing X (u + s • Pi.single i 1) v)
      - (matrixPairing X u (v + t • Pi.single j 1) - matrixPairing X u v)
      = s * t * X (i, j) := by
  simp only [matrixPairing_add_left, matrixPairing_add_right,
    matrixPairing_smul_left, matrixPairing_smul_right, matrixPairing_units]
  ring

/-- If a matrix pairs to the same scalar at all corners of a nondegenerate
coordinate box, its selected entry is zero. The base test vectors are arbitrary. -/
theorem matrixPairing_local_zero_entry (D : Fin m × Fin n → K)
    (u : Fin m → K) (v : Fin n → K) (i : Fin m) (j : Fin n)
    {s t c : K} (hs : s ≠ 0) (ht : t ≠ 0)
    (h00 : matrixPairing D u v = c)
    (h10 : matrixPairing D (u + s • Pi.single i 1) v = c)
    (h01 : matrixPairing D u (v + t • Pi.single j 1) = c)
    (h11 : matrixPairing D (u + s • Pi.single i 1) (v + t • Pi.single j 1) = c) :
    D (i, j) = 0 := by
  have h := matrixPairing_box_difference D u v i j s t
  simp only [h11, h10, h01, h00, sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hs ht)

/-- Linear measurements with no common invisible matrix direction require
at least `m*n` channels. -/
theorem matrixChannels_lower_of_annihilates {I : Type*} [Fintype I]
    (forms : I → (Fin m × Fin n → K) →ₗ[K] K)
    (h : ∀ D, (∀ a, forms a D = 0) → D = 0) :
    m * n ≤ Fintype.card I := by
  classical
  let enc := LinearMap.pi forms
  have hinj : Function.Injective enc := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro D hD
    exact h D (fun a => congrFun hD a)
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- All `m * n` linear measurements of dimension are required even when
postprocessing is arbitrary and an independent, arbitrary function of the
matrix is supplied additively to the output. -/
theorem scalarValue_channel_lower
    (encode : (Fin m × Fin n → K) →ₗ[K] (Fin r → K))
    (skip : (Fin m × Fin n → K) → K)
    (post : (Fin r → K) → (Fin m → K) → (Fin n → K) → K)
    (h : ∀ X u v, matrixPairing X u v = skip X + post (encode X) u v) :
    m * n ≤ r := by
  classical
  have hinj : Function.Injective encode := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    have hskip : skip X = skip 0 := by
      have hx := h X 0 0
      have hz := h 0 0 0
      rw [hX, matrixPairing_zero_left] at hx
      rw [map_zero, matrixPairing_zero_left] at hz
      exact add_right_cancel (hx.symm.trans hz)
    funext p
    rcases p with ⟨i, j⟩
    have hx := h X (Pi.single i 1) (Pi.single j 1)
    have hz := h 0 (Pi.single i 1) (Pi.single j 1)
    rw [hX, hskip, matrixPairing_units] at hx
    rw [map_zero, matrixPairing_zero_matrix] at hz
    exact hx.trans hz.symm
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

end LPBounds
