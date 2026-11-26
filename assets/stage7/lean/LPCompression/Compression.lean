import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-!
# Local compression and signed-price lemmas

This module formalizes local algebraic ingredients of
`compression_refinement.md`. It does not assert that the whole LP algorithm,
the complete graph no-negative-cycle theorem, or its total complexity has
been formalized.

The threshold comparison explicitly assumes `t ≤ d`; applying it to
`t = ceil(log₂(d+1))` additionally requires the elementary logarithmic bound.
The signed-potential lemmas explicitly assume the two complementary edge
inequalities; obtaining all such edges from nonnegative cycles is a separate
graph-theoretic step.
-/

namespace LPCompression

noncomputable section

open scoped BigOperators

/-- Polynomial identity used to prove the smaller threshold is below the old one. -/
theorem threshold_polynomial_certificate (d : ℝ) :
    (d + 1)^6 - (7*d^3 + 8*d + 1) =
      d^6 + 6*d^5 + 15*d^4 + 13*d^3 + 13*d^2 + 2*d*(d-1) := by
  ring

/-- The right-hand side of the certificate is nonnegative for `d ≥ 1`. -/
theorem threshold_polynomial_bound (d : ℝ) (hd : 1 ≤ d) :
    7*d^3 + 8*d + 1 ≤ (d+1)^6 := by
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hd1 : (0 : ℝ) ≤ d-1 := by linarith
  have hnonneg : (0 : ℝ) ≤
      d^6 + 6*d^5 + 15*d^4 + 13*d^3 + 13*d^2 + 2*d*(d-1) := by
    positivity
  rw [← threshold_polynomial_certificate d] at hnonneg
  linarith

/-- For `t ≤ d`, the proposed explicit threshold is below `(d+1)^6`.

The ceiling/logarithm fact needed for the application is deliberately an
explicit hypothesis, rather than an unproved hidden assumption.
-/
theorem improved_threshold_le_original (d t : ℝ)
    (hd : 1 ≤ d) (ht : t ≤ d) :
    (7*d^2+8)*t+1 ≤ (d+1)^6 := by
  have hc : (0 : ℝ) ≤ 7*d^2+8 := by positivity
  calc
    (7*d^2+8)*t+1 ≤ (7*d^2+8)*d+1 := by
      have hm := mul_le_mul_of_nonneg_left ht hc
      linarith
    _ = 7*d^3+8*d+1 := by ring
    _ ≤ (d+1)^6 := threshold_polynomial_bound d hd

/-- First algebraic identity bounding the input of a logarithm in the count. -/
theorem first_counting_polynomial_identity (d : ℝ) :
    (d+1)^7 - (d*(d+1)^6+1) = (d+1)^6-1 := by
  ring

/-- Second algebraic identity bounding the input of a logarithm in the count. -/
theorem second_counting_polynomial_identity (d : ℝ) :
    (d+1)^8 - (2+(d+1)^6*(1+d^2)) = 2*d*(d+1)^6-2 := by
  ring

/-- A Boolean sign: `true` is `+1` and `false` is `-1`. -/
def signedCoefficient (s : Bool) : ℝ := if s then 1 else -1

/-- Symmetrize an arbitrary potential on the two signed copies of each vertex. -/
def symmetrizedPrice {ι : Type*} (z : ι → Bool → ℝ) (i : ι) : ℝ :=
  (z i true - z i false)/2

/-- The exact averaging identity behind the octagonal-constraint reduction.

No distinctness assumption on `i,j` is used, so both zero-variable and `±2p_i`
constraints are covered by the same statement.
-/
theorem signed_potential_symmetrization_identity {ι : Type*}
    (z : ι → Bool → ℝ) (i j : ι) (si sj : Bool) :
    signedCoefficient si * symmetrizedPrice z i +
      signedCoefficient sj * symmetrizedPrice z j =
      ((z i si - z j (!sj)) + (z j sj - z i (!si)))/2 := by
  cases si <;> cases sj <;>
    simp [signedCoefficient, symmetrizedPrice] <;> ring

/-- Two complementary weak edge constraints imply the original signed-price one. -/
theorem signed_potential_symmetrization_le {ι : Type*}
    (z : ι → Bool → ℝ) (i j : ι) (si sj : Bool) (b : ℝ)
    (h₁ : z i si - z j (!sj) ≤ b)
    (h₂ : z j sj - z i (!si) ≤ b) :
    signedCoefficient si * symmetrizedPrice z i +
      signedCoefficient sj * symmetrizedPrice z j ≤ b := by
  rw [signed_potential_symmetrization_identity]
  linarith

/-- The same averaging preserves strict inequalities. -/
theorem signed_potential_symmetrization_lt {ι : Type*}
    (z : ι → Bool → ℝ) (i j : ι) (si sj : Bool) (b : ℝ)
    (h₁ : z i si - z j (!sj) < b)
    (h₂ : z j sj - z i (!si) < b) :
    signedCoefficient si * symmetrizedPrice z i +
      signedCoefficient sj * symmetrizedPrice z j < b := by
  rw [signed_potential_symmetrization_identity]
  linarith

/-- Embed a price vector as an antisymmetric signed potential. -/
def embeddedPotential {ι : Type*} (p : ι → ℝ) (i : ι) (s : Bool) : ℝ :=
  signedCoefficient s * p i

/-- The first graph edge is exactly the original signed-price left-hand side. -/
theorem embedded_edge_identity {ι : Type*}
    (p : ι → ℝ) (i j : ι) (si sj : Bool) :
    embeddedPotential p i si - embeddedPotential p j (!sj) =
      signedCoefficient si * p i + signedCoefficient sj * p j := by
  cases si <;> cases sj <;> simp [embeddedPotential, signedCoefficient] <;> ring

/-- Feasible signed-price inequalities give the associated graph-edge inequality. -/
theorem price_constraint_implies_edge {ι : Type*}
    (p : ι → ℝ) (i j : ι) (si sj : Bool) (b : ℝ)
    (h : signedCoefficient si * p i + signedCoefficient sj * p j ≤ b) :
    embeddedPotential p i si - embeddedPotential p j (!sj) ≤ b := by
  rw [embedded_edge_identity]
  exact h

/-- Embedding and symmetrizing recovers the original prices exactly. -/
theorem symmetrize_embedded {ι : Type*} (p : ι → ℝ) (i : ι) :
    symmetrizedPrice (embeddedPotential p) i = p i := by
  simp [symmetrizedPrice, embeddedPotential, signedCoefficient]

/-- Exact feasibility equivalence for an arbitrary family of signed two-variable
constraints and the corresponding pair of graph edges. Repeated variables,
parallel constraints, and zero left-hand sides need no separate hypotheses. -/
theorem signed_system_iff_potential_system {ι κ : Type*}
    (i j : κ → ι) (si sj : κ → Bool) (b : κ → ℝ) :
    (∃ p : ι → ℝ, ∀ a : κ,
      signedCoefficient (si a)*p (i a) +
        signedCoefficient (sj a)*p (j a) ≤ b a) ↔
    (∃ z : ι → Bool → ℝ, ∀ a : κ,
      z (i a) (si a) - z (j a) (!(sj a)) ≤ b a ∧
      z (j a) (sj a) - z (i a) (!(si a)) ≤ b a) := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨embeddedPotential p, ?_⟩
    intro a
    constructor
    · exact price_constraint_implies_edge p (i a) (j a) (si a) (sj a) (b a) (hp a)
    · apply price_constraint_implies_edge p (j a) (i a) (sj a) (si a) (b a)
      simpa [add_comm] using hp a
  · rintro ⟨z, hz⟩
    refine ⟨symmetrizedPrice z, ?_⟩
    intro a
    exact signed_potential_symmetrization_le z (i a) (j a) (si a) (sj a) (b a)
      (hz a).1 (hz a).2

/-- Potential differences telescope when the successor map permutes the vertices.

A directed simple cycle is one application; more generally this also covers
a disjoint union of cycles. -/
theorem potential_differences_telescope {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (z : ι → ℝ) :
    (∑ i : ι, (z (σ i) - z i)) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp]
  exact sub_self _

/-- Summing feasible edge inequalities around a cycle gives nonnegative weight.

This is the necessary direction of the no-negative-cycle theorem. The converse
shortest-path construction is not asserted as formalized in this module. -/
theorem cycle_weight_nonnegative {ι : Type*} [Fintype ι]
    (σ : Equiv.Perm ι) (z w : ι → ℝ)
    (h : ∀ i, z (σ i) - z i ≤ w i) :
    (0 : ℝ) ≤ ∑ i : ι, w i := by
  have hs : (∑ i : ι, (z (σ i) - z i)) ≤ ∑ i : ι, w i :=
    Finset.sum_le_sum (fun i _ => h i)
  rw [potential_differences_telescope] at hs
  exact hs

end

end LPCompression
