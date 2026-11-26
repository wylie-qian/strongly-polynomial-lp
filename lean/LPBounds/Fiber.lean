import LPBounds.Local

/-!
# Rigidity on a continuously moving affine fiber

A branch can freeze one matrix form at a time by moving its matrix base point
as the objective and right-hand-side parameters vary. Any remaining direction
must vanish as soon as the scalar LP value is affine along that fiber, with the
same slope at every nearby parameter.
-/

namespace LPBounds

open Set Filter Topology

variable {m n : ℕ}

/-- If a local computation of the LP value has a parameter-independent increment
along each direction of a moving matrix fiber, that fiber has zero direction
space. Only continuity at the base parameter is needed. -/
theorem movingFiber_eq_bot
    (V : Submodule ℝ (Fin m × Fin n → ℝ))
    (base : ((Fin m → ℝ) × (Fin n → ℝ)) → (Fin m × Fin n → ℝ))
    (p₀ : (Fin m → ℝ) × (Fin n → ℝ)) (hbase : ContinuousAt base p₀)
    (f : (Fin m × Fin n → ℝ) → ((Fin m → ℝ) × (Fin n → ℝ)) → ℝ)
    (L : (Fin m × Fin n → ℝ) → ℝ)
    (hcorrect : ∀ᶠ z in 𝓝 (base p₀, p₀), f z.1 z.2 = matrixPairing z.1 z.2.1 z.2.2)
    (hshift : ∀ D ∈ V, ∀ᶠ p in 𝓝 p₀, f (base p + D) p = f (base p) p + L D) :
    V = ⊥ := by
  apply le_antisymm _ bot_le
  intro D hD
  change D = 0
  obtain ⟨O, hO, hOopen, hxO⟩ := mem_nhds_iff.mp hcorrect
  have hc : Continuous (fun t : ℝ => (base p₀ + t • D, p₀)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hn : {t : ℝ | (base p₀ + t • D, p₀) ∈ O} ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hOopen.mem_nhds hxO)
  obtain ⟨e, he, hinside⟩ := Metric.mem_nhds_iff.mp hn
  let a := e / 2
  have ha : 0 < a := half_pos he
  have hxD : (base p₀ + a • D, p₀) ∈ O :=
    hinside (by simpa [a, Metric.mem_ball, Real.dist_eq, abs_of_pos he] using half_lt_self he)
  have h₀ : ∀ᶠ p in 𝓝 p₀, (base p, p) ∈ O :=
    (hbase.prodMk (continuousAt_id)).preimage_mem_nhds (hOopen.mem_nhds hxO)
  have h₁ : ∀ᶠ p in 𝓝 p₀, (base p + a • D, p) ∈ O :=
    ((hbase.add continuousAt_const).prodMk continuousAt_id).preimage_mem_nhds (hOopen.mem_nhds hxD)
  have hp : ∀ᶠ p in 𝓝 p₀, matrixPairing (a • D) p.1 p.2 = L (a • D) := by
    filter_upwards [h₀, h₁, hshift (a • D) (V.smul_mem a hD)] with p hp₀ hp₁ h
    have hstart := hO hp₀
    have hend := hO hp₁
    change f (base p) p = matrixPairing (base p) p.1 p.2 at hstart
    change f (base p + a • D) p = matrixPairing (base p + a • D) p.1 p.2 at hend
    rw [hend, hstart, matrixPairing_add_matrix] at h
    exact add_left_cancel h
  obtain ⟨Su, hu, Sv, hv, hrect⟩ := mem_nhds_prod_iff.mp hp
  have hz := matrixPairing_zero_of_constant_on_nhds (a • D) p₀.1 p₀.2 Su Sv (L (a • D))
    hu hv (fun u' hu' v' hv' => @hrect (u', v') ⟨hu', hv'⟩)
  exact (smul_eq_zero.mp hz).resolve_left ha.ne'

end LPBounds
