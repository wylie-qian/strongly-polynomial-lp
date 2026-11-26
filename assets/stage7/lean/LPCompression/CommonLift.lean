import LPCompression.GraphPotential

/-!
# A common lift for a finite family of signed price constraints

This file handles arbitrary parallel edges without adding vertices: for each
ordered vertex pair, select a minimum edge at the target parameter vector.
The resulting simple graph transfers feasibility, and its minimum constraints
imply all the original parallel constraints. Composing this construction with
signed-potential symmetrization gives the exact 2 * card prices * A bound.

The hypotheses are the explicit integer coefficient bound and preservation
of nonnegativity of all forms up to that bound. No graph feasibility oracle,
cycle theorem, or common-lift conclusion is assumed.
-/

namespace LPCompression.CommonLift

open GraphPotential
open scoped BigOperators

noncomputable section

variable {V κ I : Type*} [Fintype V] [Fintype κ] [Fintype I]

/-- Feasibility transfer for a finite directed multigraph, with the same
vertex count as for a simple graph. The number of parallel edges is absent
from the required coefficient-norm threshold. -/
theorem multigraph_feasibility_transfer
    (src dst : κ → V) (a : κ → I → ℤ)
    (f g : I → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ e : κ, coefficientNorm (a e) ≤ A)
    (hpres : ∀ b : I → ℤ, coefficientNorm b ≤ (Fintype.card V : ℝ)*A →
      0 ≤ evaluate b f → 0 ≤ evaluate b g)
    (hfeas : ∃ z : V → ℝ, ∀ e : κ,
      z (dst e) - z (src e) ≤ evaluate (a e) f) :
    ∃ z : V → ℝ, ∀ e : κ,
      z (dst e) - z (src e) ≤ evaluate (a e) g := by
  classical
  let E : V → V → Prop := fun u v => ∃ e : κ, src e = u ∧ dst e = v
  have hchoose : ∀ u v : V, E u v →
      ∃ e : κ, (src e = u ∧ dst e = v) ∧
        ∀ e' : κ, src e' = u → dst e' = v →
          evaluate (a e) g ≤ evaluate (a e') g := by
    intro u v huv
    let s := Finset.univ.filter (fun e : κ => src e = u ∧ dst e = v)
    have hs : s.Nonempty := by
      obtain ⟨e, he⟩ := huv
      exact ⟨e, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; exact he⟩
    obtain ⟨e, he, hmin⟩ := s.exists_min_image (fun e => evaluate (a e) g) hs
    refine ⟨e, ?_, ?_⟩
    · simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using he
    · intro e' hs' hd'
      apply hmin e'
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hs', hd'⟩
  let chooseEdge := fun (u v : V) (h : E u v) => Classical.choose (hchoose u v h)
  have hchoice (u v : V) (h : E u v) :
      (src (chooseEdge u v h) = u ∧ dst (chooseEdge u v h) = v) ∧
        ∀ e' : κ, src e' = u → dst e' = v →
          evaluate (a (chooseEdge u v h)) g ≤ evaluate (a e') g :=
    Classical.choose_spec (hchoose u v h)
  let b : V → V → I → ℤ :=
    fun u v => if h : E u v then a (chooseEdge u v h) else 0
  have hb (u v : V) (h : E u v) :
      b u v = a (chooseEdge u v h) := by simp only [b, dite_eq_left h]
  have hbA : ∀ u v : V, E u v → coefficientNorm (b u v) ≤ A := by
    intro u v h
    rw [hb u v h]
    exact ha _
  obtain ⟨zf, hzf⟩ := hfeas
  have hsimple : ∃ z : V → ℝ, ∀ u v : V, E u v →
      z v - z u ≤ evaluate (b u v) f := by
    refine ⟨zf, ?_⟩
    intro u v h
    rw [hb u v h]
    have hc := (hchoice u v h).1
    simpa only [hc.1, hc.2] using hzf (chooseEdge u v h)
  obtain ⟨zg, hzg⟩ :=
    graph_feasibility_transfer E b f g A hA hbA hpres hsimple
  refine ⟨zg, ?_⟩
  intro e
  have he : E (src e) (dst e) := ⟨e, rfl, rfl⟩
  calc
    zg (dst e) - zg (src e) ≤ evaluate (b (src e) (dst e)) g := hzg _ _ he
    _ = evaluate (a (chooseEdge (src e) (dst e) he)) g := by rw [hb _ _ he]
    _ ≤ evaluate (a e) g := (hchoice _ _ he).2 e rfl rfl

variable {ι : Type*} [Fintype ι]

/-- Common-lift feasibility for all signed two-price inequalities.

Repeated variables, zero left-hand sides, ties, and arbitrarily many parallel
constraints are included. The coefficient vector can include a constant
coordinate, evaluated as one by the caller, so affine right-hand sides are
covered without changing the statement.
-/
theorem signed_price_feasibility_transfer
    (i j : κ → ι) (si sj : κ → Bool) (a : κ → I → ℤ)
    (f g : I → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ e : κ, coefficientNorm (a e) ≤ A)
    (hpres : ∀ b : I → ℤ,
      coefficientNorm b ≤ (2 * (Fintype.card ι : ℝ))*A →
      0 ≤ evaluate b f → 0 ≤ evaluate b g)
    (hfeas : ∃ p : ι → ℝ, ∀ e : κ,
      signedCoefficient (si e)*p (i e) +
        signedCoefficient (sj e)*p (j e) ≤ evaluate (a e) f) :
    ∃ p : ι → ℝ, ∀ e : κ,
      signedCoefficient (si e)*p (i e) +
        signedCoefficient (sj e)*p (j e) ≤ evaluate (a e) g := by
  classical
  let src : κ × Bool → ι × Bool := fun e =>
    if e.2 then (j e.1, !(sj e.1)) else (i e.1, !(si e.1))
  let dst : κ × Bool → ι × Bool := fun e =>
    if e.2 then (i e.1, si e.1) else (j e.1, sj e.1)
  let aa : κ × Bool → I → ℤ := fun e => a e.1
  have hpres' : ∀ b : I → ℤ,
      coefficientNorm b ≤ (Fintype.card (ι × Bool) : ℝ)*A →
      0 ≤ evaluate b f → 0 ≤ evaluate b g := by
    intro b hb hf
    apply hpres b _ hf
    simpa only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat, mul_comm (Fintype.card ι : ℝ) 2] using hb
  obtain ⟨zf, hzf⟩ :=
    (signed_system_iff_potential_system i j si sj (fun e => evaluate (a e) f)).mp hfeas
  have hgraph : ∃ z : ι × Bool → ℝ, ∀ e : κ × Bool,
      z (dst e) - z (src e) ≤ evaluate (aa e) f := by
    refine ⟨fun v => zf v.1 v.2, ?_⟩
    rintro ⟨e, s⟩
    cases s
    · simpa only [src, dst, aa, Bool.false_eq_true, ↓reduceIte] using (hzf e).2
    · simpa only [src, dst, aa, ↓reduceIte] using (hzf e).1
  obtain ⟨zg, hzg⟩ := multigraph_feasibility_transfer src dst aa f g A hA
    (fun e => ha e.1) hpres' hgraph
  apply (signed_system_iff_potential_system i j si sj (fun e => evaluate (a e) g)).mpr
  refine ⟨fun v s => zg (v, s), ?_⟩
  intro e
  constructor
  · simpa only [src, dst, aa, ↓reduceIte] using hzg (e, true)
  · simpa only [src, dst, aa, Bool.false_eq_true, ↓reduceIte] using hzg (e, false)

end

end LPCompression.CommonLift
