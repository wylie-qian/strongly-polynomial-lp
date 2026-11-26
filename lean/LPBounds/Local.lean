import LPBounds.Bilinear
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Reading the matrix directions on any open set

The computation need only agree with the scalar LP value on an open piece of
its input domain. Varying the matrix, the left vector and the right vector
within a product neighborhood recovers each entry of a matrix direction.
-/

namespace LPBounds

open Filter Set Topology
open scoped Pointwise

variable {m n : ℕ}

/-- Every neighborhood contains a nonzero positive step in any specified direction. -/
private theorem exists_pos_step {ι : Type*} [Fintype ι] {x : ι → ℝ} {s : Set (ι → ℝ)}
    (hs : s ∈ 𝓝 x) (d : ι → ℝ) : ∃ t : ℝ, 0 < t ∧ x + t • d ∈ s := by
  have hc : Continuous (fun t : ℝ => x + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hn : {t : ℝ | x + t • d ∈ s} ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨e / 2, half_pos he, hball ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos he] using half_lt_self he

/-- A bilinear matrix pairing constant on a product of neighborhoods has
zero matrix. The two neighborhoods may be centered anywhere. -/
theorem matrixPairing_zero_of_constant_on_nhds
    (D : Fin m × Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (Su : Set (Fin m → ℝ)) (Sv : Set (Fin n → ℝ)) (k : ℝ)
    (hu : Su ∈ 𝓝 u) (hv : Sv ∈ 𝓝 v)
    (h : ∀ u' ∈ Su, ∀ v' ∈ Sv, matrixPairing D u' v' = k) : D = 0 := by
  classical
  funext p
  obtain ⟨i, j⟩ := p
  let e : Fin m → ℝ := Pi.single i 1
  let g : Fin n → ℝ := Pi.single j 1
  obtain ⟨b, hb, hub⟩ := exists_pos_step hu e
  obtain ⟨c, hc, hvc⟩ := exists_pos_step hv g
  have h00 := h _ (mem_of_mem_nhds hu) _ (mem_of_mem_nhds hv)
  have h10 := h _ hub _ (mem_of_mem_nhds hv)
  have h01 := h _ (mem_of_mem_nhds hu) _ hvc
  have h11 := h _ hub _ hvc
  exact matrixPairing_local_zero_entry D u v i j hb.ne' hc.ne' h00 h10 h01 h11

/-- Suppose the increment of a scalar computation in any invisible matrix
direction is independent of the left/right inputs. If the computation equals
the LP's scalar trilinear value on a nonempty open set, every invisible
direction vanishes. The correct branch is not required to agree elsewhere. -/
theorem localPairing_kernel_zero {α : Type*}
    (encode : (Fin m × Fin n → ℝ) →ₗ[ℝ] (α → ℝ))
    (shift : (Fin m × Fin n → ℝ) → ℝ)
    (f : (Fin m × Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (S : Set ((Fin m × Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)))
    (hopen : IsOpen S) (hne : S.Nonempty)
    (hcorrect : ∀ X u v, (X, u, v) ∈ S → f X u v = matrixPairing X u v)
    (hshift : ∀ D, encode D = 0 → ∀ X u v, f (X + D) u v = f X u v + shift D) :
    ∀ D, encode D = 0 → D = 0 := by
  classical
  obtain ⟨⟨X, u, v⟩, hbase⟩ := hne
  obtain ⟨SX, hX, Suv, huv, hrect₁⟩ := mem_nhds_prod_iff.mp (hopen.mem_nhds hbase)
  obtain ⟨Su, hu, Sv, hv, hrect₂⟩ := mem_nhds_prod_iff.mp huv
  have hrect : ∀ {X' u' v'}, X' ∈ SX → u' ∈ Su → v' ∈ Sv → (X', u', v') ∈ S :=
    fun hx hu' hv' => hrect₁ ⟨hx, hrect₂ ⟨hu', hv'⟩⟩
  intro D hD
  obtain ⟨a, ha, hXa⟩ := exists_pos_step hX D
  have hinv : encode (a • D) = 0 := by rw [map_smul, hD, smul_zero]
  have hz : a • D = 0 := by
    apply matrixPairing_zero_of_constant_on_nhds _ u v Su Sv (shift (a • D)) hu hv
    intro u' hu' v' hv'
    have h := hshift (a • D) hinv X u' v'
    rw [hcorrect _ _ _ (hrect hXa hu' hv'),
        hcorrect _ _ _ (hrect (mem_of_mem_nhds hX) hu' hv'), matrixPairing_add_matrix] at h
    exact add_left_cancel h
  exact (smul_eq_zero.mp hz).resolve_left ha.ne'

end LPBounds
