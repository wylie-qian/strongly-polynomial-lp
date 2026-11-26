import Mathlib.Tactic
import LPCompression.GraphPotential

/-!
# Positive multiplicative potentials and basis-compatible transport

The Stage 7 note reduces reconstruction of an LP-specific reciprocal scaling
to positive constraints `d v ≤ w u v * d u`.  This module checks the two-sided
ratio algebra, positive path products, loop erasure, and feasibility of minima
over paths shorter than the number of vertices.  It also checks local row-error
and inverse-scaling identities.

Scope: this is not a formalization of the source-paper calibration algorithm,
the cofactor block-purity argument, rational bit-height bounds, a Bellman-Ford
implementation, or the full LP algorithm.  The minimum-attainment hypothesis
below is the finite path enumeration interface, not an LP oracle.
-/

namespace LPCompression.ConeTransport

open scoped BigOperators
open LPCompression.GraphPotential

noncomputable section

theorem positive_ratio_upper_iff (a x y U : ℝ)
    (ha : 0 < a) (hy : 0 < y) :
    a * (x / y) ≤ U ↔ x ≤ (U / a) * y := by
  have heq : (U / a) * y = (U * y) / a := by ring
  rw [← mul_div_assoc, div_le_iff₀ hy, heq, le_div_iff₀ ha]
  simp only [mul_comm]

theorem positive_ratio_lower_iff (a x y L : ℝ)
    (_ha : 0 < a) (hy : 0 < y) (hL : 0 < L) :
    L ≤ a * (x / y) ↔ y ≤ (a / L) * x := by
  have heq : (a / L) * x = (a * x) / L := by ring
  rw [← mul_div_assoc, le_div_iff₀ hy, heq, le_div_iff₀ hL]
  simp only [mul_comm]

theorem negative_ratio_upper_iff (a x y U : ℝ)
    (ha : 0 < a) (hx : 0 < x) :
    a * (y / x) ≤ U ↔ y ≤ (U / a) * x :=
  positive_ratio_upper_iff a y x U ha hx

theorem negative_ratio_lower_iff (a x y L : ℝ)
    (ha : 0 < a) (hx : 0 < x) (hL : 0 < L) :
    L ≤ a * (y / x) ↔ x ≤ (a / L) * y :=
  positive_ratio_lower_iff a y x L ha hx hL

theorem widened_upper_positive (b trueValue η : ℝ)
    (ht : 0 < trueValue) (hη : 0 < η)
    (herror : |b - trueValue| ≤ η) : 0 < b + 2 * η := by
  have h := (abs_le.mp herror).1
  linarith

theorem interval_gives_error (b value η : ℝ)
    (hl : b - η ≤ value) (hu : value ≤ b + η) :
    |value - b| ≤ η := by
  apply abs_le.mpr
  constructor <;> linarith

variable {V : Type*} {E : V → V → Prop}

namespace Path

def product (w : V → V → ℝ) {u v : V} : GraphPotential.Path E u v → ℝ
  | .nil _ => 1
  | @GraphPotential.Path.cons _ _ u v _ _ p => w u v * product w p

theorem product_positive (w : V → V → ℝ)
    (hw : ∀ u v, E u v → 0 < w u v)
    {u v : V} (p : GraphPotential.Path E u v) : 0 < product w p := by
  induction p with
  | nil => simp [product]
  | @cons u v t he p ih => exact mul_pos (hw u v he) ih

theorem product_append (w : V → V → ℝ)
    {u v t : V} (p : GraphPotential.Path E u v)
    (q : GraphPotential.Path E v t) :
    product w (p.append q) = product w p * product w q := by
  induction p with
  | nil => simp [GraphPotential.Path.append, product]
  | cons he p ih => simp [GraphPotential.Path.append, product, ih, mul_assoc]

theorem feasible_along_path (w : V → V → ℝ) (d : V → ℝ)
    (hw : ∀ u v, E u v → 0 < w u v)
    (hfeas : ∀ u v, E u v → d v ≤ w u v * d u)
    {u v : V} (p : GraphPotential.Path E u v) :
    d v ≤ product w p * d u := by
  induction p with
  | nil => simp [product]
  | @cons u v t he p ih =>
      have hp := (product_positive w hw p).le
      calc
        d t ≤ product w p * d v := ih
        _ ≤ product w p * (w u v * d u) :=
          mul_le_mul_of_nonneg_left (hfeas u v he) hp
        _ = product w (.cons he p) * d u := by simp [product]; ring

theorem feasible_closed_product_ge_one (w : V → V → ℝ) (d : V → ℝ)
    (hw : ∀ u v, E u v → 0 < w u v) (hd : ∀ v, 0 < d v)
    (hfeas : ∀ u v, E u v → d v ≤ w u v * d u)
    {u : V} (p : GraphPotential.Path E u u) : 1 ≤ product w p := by
  have h := feasible_along_path w d hw hfeas p
  nlinarith [hd u]

/-- Positive loop products at least one let us erase loops without increasing
the product.  This is the reason no numerical logarithms are needed. -/
theorem erase_product_loops [Fintype V] (w : V → V → ℝ)
    (hw : ∀ u v, E u v → 0 < w u v)
    (hclosed : ∀ u : V, ∀ q : GraphPotential.Path E u u,
      q.length ≤ Fintype.card V → 1 ≤ product w q)
    {u v : V} (p : GraphPotential.Path E u v) :
    ∃ q : GraphPotential.Path E u v,
      q.nodes.Nodup ∧ product w q ≤ product w p := by
  classical
  induction p with
  | nil u => exact ⟨.nil u, by simp [GraphPotential.Path.nodes], le_rfl⟩
  | @cons u v t he p ih =>
      obtain ⟨r, hr, hprod⟩ := ih
      by_cases hu : u ∈ r.nodes
      · obtain ⟨q, s, hqs⟩ := r.split_at_node hu
        subst r
        have hlen := hr.length_le_card
        rw [GraphPotential.Path.length_nodes,
          GraphPotential.Path.length_append] at hlen
        have hqbound : (GraphPotential.Path.cons he q).length ≤ Fintype.card V := by
          simp only [GraphPotential.Path.length]
          omega
        have hloop := hclosed u (.cons he q) hqbound
        refine ⟨s, GraphPotential.Path.nodup_append_right q s hr, ?_⟩
        have hs := (product_positive w hw s).le
        calc
          product w s ≤ product w (.cons he q) * product w s := by
            nlinarith
          _ = w u v * product w (q.append s) := by
            rw [product_append]
            simp [product, mul_assoc]
          _ ≤ w u v * product w p :=
            mul_le_mul_of_nonneg_left hprod (hw u v he).le
          _ = product w (.cons he p) := rfl
      · refine ⟨.cons he r, ?_, ?_⟩
        · simpa only [GraphPotential.Path.nodes, List.nodup_cons] using And.intro hu hr
        · exact mul_le_mul_of_nonneg_left hprod (hw u v he).le

theorem shorter_product_path [Fintype V] (w : V → V → ℝ)
    (hw : ∀ u v, E u v → 0 < w u v)
    (hclosed : ∀ u : V, ∀ q : GraphPotential.Path E u u,
      q.length ≤ Fintype.card V → 1 ≤ product w q)
    {u v : V} (p : GraphPotential.Path E u v) :
    ∃ q : GraphPotential.Path E u v,
      q.length < Fintype.card V ∧ product w q ≤ product w p := by
  obtain ⟨q, hq, hprod⟩ := erase_product_loops w hw hclosed p
  refine ⟨q, ?_, hprod⟩
  have hn := hq.length_le_card
  rw [GraphPotential.Path.length_nodes] at hn
  omega

end Path

/-- Taking the minimum product over paths of fewer than `card V` edges gives
a feasible positive potential.  The separate minimum-attainment and lower
bound hypotheses state exactly what finite enumeration or a synchronous
min-times dynamic program supplies. -/
theorem bounded_path_minimum_feasible [Fintype V]
    (w : V → V → ℝ) (d : V → ℝ)
    (hw : ∀ u v, E u v → 0 < w u v)
    (hclosed : ∀ u : V, ∀ q : GraphPotential.Path E u u,
      q.length ≤ Fintype.card V → 1 ≤ Path.product w q)
    (hattain : ∀ v, ∃ u, ∃ p : GraphPotential.Path E u v,
      p.length < Fintype.card V ∧ d v = Path.product w p)
    (hmin : ∀ u v, ∀ p : GraphPotential.Path E u v,
      p.length < Fintype.card V → d v ≤ Path.product w p) :
    (∀ v, 0 < d v) ∧ (∀ u v, E u v → d v ≤ w u v * d u) := by
  constructor
  · intro v
    obtain ⟨u, p, hp, hd⟩ := hattain v
    rw [hd]
    exact Path.product_positive w hw p
  · intro u v he
    obtain ⟨s, p, hp, hd⟩ := hattain u
    let edge : GraphPotential.Path E u v := .cons he (.nil v)
    obtain ⟨q, hq, hprod⟩ := Path.shorter_product_path w hw hclosed (p.append edge)
    calc
      d v ≤ Path.product w q := hmin s v q hq
      _ ≤ Path.product w (p.append edge) := hprod
      _ = w u v * d u := by
        rw [Path.product_append, hd]
        simp [edge, Path.product, mul_comm]

section RowTransport

variable {R I : Type*} [Fintype R]

theorem coefficient_error_bound (B exactB : R → I → ℝ)
    (ξ : R → ℝ) (H η : ℝ) (hH : 0 ≤ H) (_hη : 0 ≤ η)
    (hξ : ∀ j, |ξ j| ≤ H) (herr : ∀ j i, |B j i - exactB j i| ≤ η)
    (i : I) :
    |(∑ j, ξ j * B j i) - ∑ j, ξ j * exactB j i| ≤
      (Fintype.card R : ℝ) * H * η := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j, (ξ j * B j i - ξ j * exactB j i)| ≤
        ∑ j, |ξ j * B j i - ξ j * exactB j i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : R, H * η := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hξ j) (herr j i) (abs_nonneg _) hH
    _ = _ := by simp; ring

theorem strict_margin_survives (y exactY δ : ℝ)
    (herr : |y - exactY| ≤ δ) (hmargin : δ < y) : 0 < exactY := by
  have h := (abs_le.mp herr).2
  linarith

/-- Once a compatible scaling and row factors are explicit, undoing the
coordinate scaling gives an exact combination of original cofactor rows. -/
theorem inverse_scaled_row_sum (q : R → I → ℝ) (α ξ : R → ℝ)
    (d : I → ℝ) (hd : ∀ i, d i ≠ 0) (i : I) :
    (∑ j, ξ j * (α j * q j i * d i)) / d i =
      ∑ j, (ξ j * α j) * q j i := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hd i]

end RowTransport

end

end LPCompression.ConeTransport
