import Mathlib.Tactic

/-!
# Stage 38: original incidence certificates and a sparse-lift obstruction

The Python prepass recognizes a signed row scaling of an incidence matrix
before forming a basic tableau.  The lemmas below verify its local row
formula, weighted cycle cancellation, and strict positivity on intercomponent
edges.  They also verify the local facet argument that rules out an exact
coordinate-projection TVPI lift of `x₁+x₂ ≥ x₃+x₄`.

Scope: SCC computation, graph recognition, Fourier--Motzkin closure, bit-height
and global running-time bounds are handwritten arguments, not formalized here.
-/

namespace LPBounds.DirectGeometry

open scoped BigOperators

theorem gaugeEdgeRowFormula (ru rv au av pu pv anchor γ : ℝ)
    (hu : ru * au = -γ) (hv : rv * av = γ) :
    (ru * (pu - anchor)) * au + (rv * (pv - anchor)) * av =
      γ * (pv - pu) := by
  calc
    (ru * (pu - anchor)) * au + (rv * (pv - anchor)) * av =
        (pu - anchor) * (ru * au) + (pv - anchor) * (rv * av) := by ring
    _ = (pu - anchor) * (-γ) + (pv - anchor) * γ := by rw [hu, hv]
    _ = γ * (pv - pu) := by ring

theorem positiveAcrossComponents (γ pu pv : ℝ)
    (hγ : 0 < γ) (hp : pu < pv) : 0 < γ * (pv - pu) := by
  exact mul_pos hγ (sub_pos.mpr hp)

theorem zeroInsideComponent (γ pu pv : ℝ) (hp : pu = pv) :
    γ * (pv - pu) = 0 := by simp [hp]

theorem singletonAnchorFormula (r a p anchor γ : ℝ)
    (h : r * a = γ) :
    (r * (p - anchor)) * a = γ * (p - anchor) := by
  calc
    (r * (p - anchor)) * a = (r * a) * (p - anchor) := by ring
    _ = γ * (p - anchor) := by rw [h]

theorem permutationDifferenceSum {I : Type*} [Fintype I]
    (σ : Equiv.Perm I) (f : I → ℝ) :
    (∑ i : I, (f (σ i) - f i)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h : (∑ i : I, f (σ i)) = ∑ i : I, f i := Equiv.sum_comp σ f
  rw [h, sub_self]

/-- The two appearances of each vertex cancel even when several indexed
edge occurrences refer to the same original edge or vertex. -/
theorem weightedCycleCancellation {I : Type*} [Fintype I]
    (σ : Equiv.Perm I) (f γ : I → ℝ) (hγ : ∀ i, γ i ≠ 0) :
    (∑ i : I, (γ i * (f (σ i) - f i)) / γ i) = 0 := by
  calc
    (∑ i : I, (γ i * (f (σ i) - f i)) / γ i) =
        ∑ i : I, (f (σ i) - f i) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hγ i]
    _ = 0 := permutationDifferenceSum σ f

/-- A valid affine inequality tight at `(1,1,1,1)` on the boundary facet of
`x₁+x₂ ≥ x₃+x₄` has normal proportional to `(1,1,-1,-1)`.
The six hypotheses are its values at three opposite pairs of facet points. -/
theorem fourCoordinateFacetNormal (a b c d rhs : ℝ)
    (htight : a + b + c + d = rhs)
    (h₁ : 2*a + c + d ≤ rhs) (h₂ : 2*b + c + d ≤ rhs)
    (h₃ : a + b + 2*c ≤ rhs) (h₄ : a + b + 2*d ≤ rhs)
    (h₅ : 2*a + b + 2*c + d ≤ rhs) (h₆ : b + d ≤ rhs) :
    a = b ∧ c = d ∧ a + c = 0 := by
  constructor
  · linarith
  constructor <;> linarith

/-- In particular, a tight valid inequality with even one missing coordinate
is trivial.  Every two-variable inequality has a missing coordinate. -/
theorem sparseTightFacetInequalityTrivial (a b c d rhs : ℝ)
    (htight : a + b + c + d = rhs)
    (h₁ : 2*a + c + d ≤ rhs) (h₂ : 2*b + c + d ≤ rhs)
    (h₃ : a + b + 2*c ≤ rhs) (h₄ : a + b + 2*d ≤ rhs)
    (h₅ : 2*a + b + 2*c + d ≤ rhs) (h₆ : b + d ≤ rhs)
    (hsparse : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ rhs = 0 := by
  obtain ⟨hab, hcd, hac⟩ :=
    fourCoordinateFacetNormal a b c d rhs htight h₁ h₂ h₃ h₄ h₅ h₆
  have ha : a = 0 := by
    rcases hsparse with ha | hb | hc | hd <;> linarith
  exact ⟨ha, by linarith, by linarith, by linarith, by linarith⟩

end LPBounds.DirectGeometry
