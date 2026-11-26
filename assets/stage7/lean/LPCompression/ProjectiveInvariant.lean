import LPCompression.GraphPotential

/-!
# Cycle defects and the anchored common-lift interface

The finite graph criterion below is an application of classical difference
constraints.  It measures compatibility with one common coordinate potential,
not merely realizability of each row chart separately.

The explicit algebraic counterexamples concern the normalized-cofactor ratios
used in `calibration.tex`. They do not assert that oriented-matroid equivalence
fails to preserve positive-circuit supports or the LP side decision.
-/

namespace LPCompression.ProjectiveInvariant

open LPCompression.GraphPotential

noncomputable section

variable {V : Type*}

theorem path_cost_add_constant {E : V → V → Prop} (a : V → V → ℝ)
    (c : ℝ) {u v : V} (p : Path E u v) :
    p.cost (fun x y => a x y + c) = p.cost a + (p.length : ℝ) * c := by
  induction p with
  | nil => simp [Path.cost, Path.length]
  | @cons u v t h p ih =>
      simp only [Path.cost, Path.length, Nat.cast_add, Nat.cast_one, ih]
      ring

theorem path_cost_neg {E : V → V → Prop} (a : V → V → ℝ)
    {u v : V} (p : Path E u v) :
    p.cost (fun x y => -a x y) = -p.cost a := by
  induction p with
  | nil => simp [Path.cost]
  | @cons u v t h p ih =>
      simp only [Path.cost, ih]
      ring

/-- Every common potential bounds the absolute discrepancy around every closed
walk, not just cycles in a chosen spanning tree. -/
theorem closed_walk_defect_bound
    (E : V → V → Prop) (a : V → V → ℝ) (ε : ℝ) (z : V → ℝ)
    (hz : ∀ u v : V, E u v → |z v - z u - a u v| ≤ ε)
    (u : V) (p : Path E u u) :
    |p.cost a| ≤ (p.length : ℝ) * ε := by
  have hu : ∀ u v : V, E u v → z v - z u ≤ a u v + ε := by
    intro u v h
    have hh := (abs_le.mp (hz u v h)).2
    linarith
  have hl : ∀ u v : V, E u v → -z v - -z u ≤ -a u v + ε := by
    intro u v h
    have hh := (abs_le.mp (hz u v h)).1
    linarith
  have hp := potential_difference_le_path_cost E (fun x y => a x y + ε) z hu p
  have hm := potential_difference_le_path_cost E (fun x y => -a x y + ε)
    (fun x => -z x) hl p
  rw [path_cost_add_constant] at hp hm
  rw [path_cost_neg] at hm
  apply abs_le.mpr
  constructor <;> linarith

/-- Exact finite compatibility criterion. Each comparison edge is available in
both directions, with antisymmetric desired increments. Absolute cycle defects
of size at most `length * ε` are necessary and sufficient for one potential to
fit every comparison within `ε`. It suffices to check closed walks no longer
than the number of vertices. -/
theorem exists_common_potential_iff_cycle_defect [Fintype V]
    (E : V → V → Prop)
    (hsym : ∀ u v : V, E u v → E v u)
    (a : V → V → ℝ)
    (hanti : ∀ u v : V, E u v → a v u = -a u v)
    (ε : ℝ) :
    (∃ z : V → ℝ, ∀ u v : V, E u v → |z v - z u - a u v| ≤ ε) ↔
    (∀ u : V, ∀ p : Path E u u, p.length ≤ Fintype.card V →
      |p.cost a| ≤ (p.length : ℝ) * ε) := by
  constructor
  · rintro ⟨z, hz⟩ u p _
    exact closed_walk_defect_bound E a ε z hz u p
  · intro hcycle
    have hnonneg : ∀ u : V, ∀ p : Path E u u,
        p.length ≤ Fintype.card V →
        0 ≤ p.cost (fun x y => a x y + ε) := by
      intro u p hp
      have hh := (abs_le.mp (hcycle u p hp)).1
      rw [path_cost_add_constant]
      linarith
    obtain ⟨z, hz⟩ := exists_potential_of_short_closed_walks_nonnegative
      E (fun x y => a x y + ε) hnonneg
    refine ⟨z, ?_⟩
    intro u v h
    have hforward := hz u v h
    have hbackward := hz v u (hsym u v h)
    rw [hanti u v h] at hbackward
    apply abs_le.mpr
    constructor <;> linarith

/-- The zero-error special case gives the usual vanishing-holonomy criterion. -/
theorem exists_exact_common_potential_iff_zero_cycles [Fintype V]
    (E : V → V → Prop)
    (hsym : ∀ u v : V, E u v → E v u)
    (a : V → V → ℝ)
    (hanti : ∀ u v : V, E u v → a v u = -a u v) :
    (∃ z : V → ℝ, ∀ u v : V, E u v → z v - z u = a u v) ↔
    (∀ u : V, ∀ p : Path E u u, p.length ≤ Fintype.card V → p.cost a = 0) := by
  simpa only [mul_zero, abs_nonpos_iff, sub_eq_zero] using
    (exists_common_potential_iff_cycle_defect E hsym a hanti 0)

/-- The three normalized-cofactor targets of the `γ = 2` proxy conflict with
the `γ = 4` input even with absolute error `1/10` in each target. -/
theorem normalized_ratio_obstruction (x y z : ℝ)
    (hx : |x - 1| ≤ 1 / 10)
    (hy : |y - 1| ≤ 1 / 10)
    (hz : |z - 1 / 2| ≤ 1 / 10)
    (hrel : x = 4 * y * z) : False := by
  have hxupper : x ≤ 11 / 10 := by
    have hh := (abs_le.mp hx).2
    linarith
  have hylower : 9 / 10 ≤ y := by
    have hh := (abs_le.mp hy).1
    linarith
  have hzlower : 2 / 5 ≤ z := by
    have hh := (abs_le.mp hz).1
    linarith
  have hprod : (9 / 10 : ℝ) * (2 / 5) ≤ y * z := by
    exact mul_le_mul hylower hzlower (by norm_num) (by linarith)
  nlinarith

theorem scaled_family_ratio_identity (d₁ d₃ d₄ : ℝ)
    (h₁ : 0 < d₁) (h₄ : 0 < d₄) :
    d₃ / d₁ = 4 * (d₄ / d₁) * (d₃ / (4 * d₄)) := by
  field_simp [ne_of_gt h₁, ne_of_gt h₄]

/-- This is a common-lift obstruction for actual normalized row entries,
stronger than a claim about exact diagonal equivalence alone. -/
theorem no_common_lift_four_two (d₁ d₃ d₄ : ℝ)
    (h₁ : 0 < d₁) (h₄ : 0 < d₄)
    (hfirst : |d₃ / d₁ - 1| ≤ 1 / 10)
    (hsecond : |d₄ / d₁ - 1| ≤ 1 / 10)
    (hthird : |d₃ / (4 * d₄) - 1 / 2| ≤ 1 / 10) : False := by
  exact normalized_ratio_obstruction _ _ _ hfirst hsecond hthird
    (scaled_family_ratio_identity d₁ d₃ d₄ h₁ h₄)

/-- Maximal minors in column order are `1, 1, γ, -1, -1, γ - 1`;
this is their exact Grassmann-Plücker identity. -/
theorem rank_two_plucker_identity (γ : ℝ) :
    1 * (γ - 1) - 1 * (-1) + γ * (-1) = 0 := by
  ring

/-- Positive chart cycle with three rows. Every pair is compatible. -/
theorem any_two_cycle_charts_fit (γ : ℝ) (hγ : 0 < γ) :
    (∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y ∧ y = z) ∧
    (∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x = y ∧ γ * x = z) ∧
    (∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ y = z ∧ γ * x = z) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨1, 1, 1, by norm_num⟩
  · exact ⟨1, 1, γ, by simpa using hγ⟩
  · exact ⟨1, γ, γ, by simpa using hγ⟩

/-- All three charts impose a nontrivial holonomy and fail simultaneously. -/
theorem all_three_cycle_charts_fail (γ x y z : ℝ)
    (hγ : γ ≠ 1) (hx : 0 < x)
    (hxy : x = y) (hyz : y = z) (hcycle : γ * x = z) : False := by
  have hm : (γ - 1) * x = 0 := by nlinarith
  rcases mul_eq_zero.mp hm with hzero | hzero
  · exact hγ (by linarith)
  · exact (ne_of_gt hx) hzero

end

end LPCompression.ProjectiveInvariant
