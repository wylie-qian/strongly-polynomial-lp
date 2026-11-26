import Mathlib.Tactic
import LPCompression.Compression

/-!
# Finite directed graphs: short nonnegative closed walks give a potential

The hypothesis checks closed walks of length at most the number of vertices.
This is particularly convenient for the common-lift coefficient bound: every
such walk uses at most `2N` edge affine forms. This module does not presume a
shortest-path oracle or the LP algorithm whose complexity is being studied.
-/

namespace LPCompression.GraphPotential

open scoped BigOperators

noncomputable section

variable {V : Type*}

inductive Path (E : V → V → Prop) : V → V → Type _
  | nil (v : V) : Path E v v
  | cons {u v t : V} (edge : E u v) (tail : Path E v t) : Path E u t

namespace Path

variable {E : V → V → Prop}

def length {u v : V} : Path E u v → ℕ
  | .nil _ => 0
  | .cons _ p => p.length + 1

def nodes {u v : V} : Path E u v → List V
  | .nil v => [v]
  | @cons _ _ u _ _ _ p => u :: p.nodes

def cost (w : V → V → ℝ) {u v : V} : Path E u v → ℝ
  | .nil _ => 0
  | @cons _ _ u v _ _ p => w u v + p.cost w

def append {u v t : V} (p : Path E u v) (q : Path E v t) : Path E u t :=
  match p with
  | .nil _ => q
  | .cons h p => .cons h (p.append q)

theorem length_nodes {u v : V} (p : Path E u v) :
    p.nodes.length = p.length + 1 := by
  induction p with
  | nil => simp [nodes, length]
  | cons h p ih => simp [nodes, length, ih]

theorem length_append {u v t : V} (p : Path E u v) (q : Path E v t) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append, length]
  | cons h p ih => simp [append, length, ih]; omega

theorem cost_append (w : V → V → ℝ) {u v t : V}
    (p : Path E u v) (q : Path E v t) :
    (p.append q).cost w = p.cost w + q.cost w := by
  induction p with
  | nil => simp [append, cost]
  | cons h p ih => simp [append, cost, ih]; ring

theorem split_at_node {u v a : V} (p : Path E u v) (ha : a ∈ p.nodes) :
    ∃ q : Path E u a, ∃ r : Path E a v, p = q.append r := by
  induction p with
  | nil u =>
      simp [nodes] at ha
      subst a
      exact ⟨.nil u, .nil u, rfl⟩
  | @cons u v t h p ih =>
      simp only [nodes, List.mem_cons] at ha
      rcases ha with ha | ha
      · subst a
        exact ⟨.nil u, .cons h p, rfl⟩
      · obtain ⟨q, r, hqr⟩ := ih ha
        subst p
        exact ⟨.cons h q, r, rfl⟩

theorem nodup_append_right {u v t : V} (p : Path E u v) (q : Path E v t)
    (h : (p.append q).nodes.Nodup) : q.nodes.Nodup := by
  induction p with
  | nil => simpa [append] using h
  | cons edge p ih =>
      simp only [append, nodes, List.nodup_cons] at h
      exact ih q h.2

/-- Erase loops without increasing cost, assuming only short closed walks are
nonnegative. The loop removed in the inductive step lies inside an already
loop-free tail and therefore has at most `card V` edges. -/
theorem erase_loops [Fintype V] (w : V → V → ℝ)
    (hclosed : ∀ u : V, ∀ q : Path E u u,
      q.length ≤ Fintype.card V → 0 ≤ q.cost w)
    {u v : V} (p : Path E u v) :
    ∃ q : Path E u v, q.nodes.Nodup ∧ q.cost w ≤ p.cost w := by
  classical
  induction p with
  | nil u => exact ⟨.nil u, by simp [nodes], le_rfl⟩
  | @cons u v t h p ih =>
      obtain ⟨r, hr, hcost⟩ := ih
      by_cases hu : u ∈ r.nodes
      · obtain ⟨q, s, hqs⟩ := r.split_at_node hu
        subst r
        have hlen := hr.length_le_card
        rw [length_nodes, length_append] at hlen
        have hqbound : (Path.cons h q).length ≤ Fintype.card V := by
          simp only [length]
          omega
        have hloop := hclosed u (.cons h q) hqbound
        refine ⟨s, nodup_append_right q s hr, ?_⟩
        rw [cost_append] at hcost
        simp only [cost] at hloop ⊢
        linarith
      · refine ⟨.cons h r, ?_, ?_⟩
        · simpa only [nodes, List.nodup_cons] using And.intro hu hr
        · simp only [cost]
          linarith

theorem cost_lower_bound (w : V → V → ℝ) (M : ℝ)
    (hedge : ∀ u v : V, -M ≤ w u v)
    {u v : V} (p : Path E u v) :
    -M * (p.length : ℝ) ≤ p.cost w := by
  induction p with
  | nil => simp [length, cost]
  | @cons u v t h p ih =>
      have he := hedge u v
      simp only [length, cost, Nat.cast_add, Nat.cast_one]
      nlinarith

end Path

/-- Costs of all paths ending at v, with arbitrary starting vertex and initial
cost zero. The empty path makes this set nonempty for every v. -/
def endingCosts (E : V → V → Prop) (w : V → V → ℝ) (v : V) : Set ℝ :=
  {c | ∃ u : V, ∃ p : Path E u v, p.cost w = c}

theorem endingCosts_nonempty (E : V → V → Prop) (w : V → V → ℝ) (v : V) :
    (endingCosts E w v).Nonempty := by
  exact ⟨0, v, Path.nil v, rfl⟩

theorem endingCosts_bddBelow [Fintype V]
    (E : V → V → Prop) (w : V → V → ℝ)
    (hclosed : ∀ u : V, ∀ q : Path E u u,
      q.length ≤ Fintype.card V → 0 ≤ q.cost w) (v : V) :
    BddBelow (endingCosts E w v) := by
  classical
  let M : ℝ := ∑ i : V, ∑ j : V, |w i j|
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hM : ∀ i j : V, |w i j| ≤ M := by
    intro i j
    calc
      |w i j| ≤ ∑ j' : V, |w i j'| :=
        Finset.single_le_sum (fun j' _ => abs_nonneg (w i j')) (Finset.mem_univ j)
      _ ≤ M := by
        change (∑ j' : V, |w i j'|) ≤ ∑ i' : V, ∑ j' : V, |w i' j'|
        exact Finset.single_le_sum
          (fun i' _ => Finset.sum_nonneg (fun j' _ => abs_nonneg (w i' j')))
          (Finset.mem_univ i)
  have hedge : ∀ i j : V, -M ≤ w i j := by
    intro i j
    have ha := neg_abs_le (w i j)
    have hb := hM i j
    linarith
  refine ⟨-M * (Fintype.card V : ℝ), ?_⟩
  intro c hc
  obtain ⟨u, p, rfl⟩ := hc
  obtain ⟨q, hq, hcost⟩ := p.erase_loops w hclosed
  have hlen := hq.length_le_card
  rw [Path.length_nodes] at hlen
  have hlen' : (q.length : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show q.length ≤ Fintype.card V by omega)
  have hlow := q.cost_lower_bound w M hedge
  nlinarith

/-- A finite directed graph with no negative closed walk of length at most its
number of vertices has a feasible difference potential. -/
theorem exists_potential_of_short_closed_walks_nonnegative [Fintype V]
    (E : V → V → Prop) (w : V → V → ℝ)
    (hclosed : ∀ u : V, ∀ q : Path E u u,
      q.length ≤ Fintype.card V → 0 ≤ q.cost w) :
    ∃ z : V → ℝ, ∀ u v : V, E u v → z v - z u ≤ w u v := by
  classical
  let z : V → ℝ := fun v => sInf (endingCosts E w v)
  have hb := endingCosts_bddBelow E w hclosed
  refine ⟨z, ?_⟩
  intro u v huv
  have hlow : z v - w u v ≤ z u := by
    apply le_csInf (endingCosts_nonempty E w u)
    intro c hc
    obtain ⟨s, p, rfl⟩ := hc
    let edge : Path E u v := .cons huv (.nil v)
    have hmem : (p.cost w + w u v) ∈ endingCosts E w v := by
      refine ⟨s, p.append edge, ?_⟩
      simp [Path.cost_append, edge, Path.cost]
    have hi : z v ≤ p.cost w + w u v := csInf_le (hb v) hmem
    linarith
  linarith

/-- Feasible potentials telescope along every directed path. -/
theorem potential_difference_le_path_cost
    (E : V → V → Prop) (w : V → V → ℝ) (z : V → ℝ)
    (hz : ∀ u v : V, E u v → z v - z u ≤ w u v)
    {u v : V} (p : Path E u v) : z v - z u ≤ p.cost w := by
  induction p with
  | nil => simp [Path.cost]
  | @cons u v t h p ih =>
      have he := hz u v h
      simp only [Path.cost]
      linarith

section CoefficientTransfer

variable {I : Type*} [Fintype I]

/-- Coefficient vectors may include a distinguished constant coordinate. For
affine forms the caller sets that parameter coordinate to one. -/
def evaluate (a : I → ℤ) (x : I → ℝ) : ℝ := ∑ i : I, (a i : ℝ) * x i

def coefficientNorm (a : I → ℤ) : ℝ := ∑ i : I, |(a i : ℝ)|

theorem evaluate_add (a b : I → ℤ) (x : I → ℝ) :
    evaluate (a+b) x = evaluate a x + evaluate b x := by
  simp [evaluate, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem coefficientNorm_add_le (a b : I → ℤ) :
    coefficientNorm (a+b) ≤ coefficientNorm a + coefficientNorm b := by
  unfold coefficientNorm
  simp only [Pi.add_apply, Int.cast_add]
  calc
    (∑ i : I, |(a i : ℝ) + (b i : ℝ)|) ≤
        ∑ i : I, (|(a i : ℝ)| + |(b i : ℝ)|) :=
      Finset.sum_le_sum (fun i _ => abs_add_le (a i : ℝ) (b i : ℝ))
    _ = _ := Finset.sum_add_distrib

def pathCoefficients {E : V → V → Prop} (a : V → V → I → ℤ)
    {u v : V} : Path E u v → (I → ℤ)
  | .nil _ => 0
  | @Path.cons _ _ u v _ _ p => a u v + pathCoefficients a p

theorem evaluate_pathCoefficients {E : V → V → Prop}
    (a : V → V → I → ℤ) (x : I → ℝ) {u v : V} (p : Path E u v) :
    evaluate (pathCoefficients a p) x = p.cost (fun i j => evaluate (a i j) x) := by
  induction p with
  | nil => simp [pathCoefficients, evaluate, Path.cost]
  | cons h p ih => simp only [pathCoefficients, evaluate_add, Path.cost, ih]

/-- A path with k edges has coefficient 1-norm at most kA. -/
theorem path_coefficient_norm_le {E : V → V → Prop}
    (a : V → V → I → ℤ) (A : ℝ)
    (ha : ∀ u v : V, E u v → coefficientNorm (a u v) ≤ A)
    {u v : V} (p : Path E u v) :
    coefficientNorm (pathCoefficients a p) ≤ (p.length : ℝ) * A := by
  induction p with
  | nil => simp [pathCoefficients, coefficientNorm, Path.length]
  | @cons u v t h p ih =>
      have he := ha u v h
      have hs := coefficientNorm_add_le (a u v) (pathCoefficients a p)
      simp only [pathCoefficients, Path.length, Nat.cast_add, Nat.cast_one]
      linarith

/-- The refined graph projection bound: preserving nonnegativity for integer
coefficient forms of norm at most `card V * A` transfers feasibility of all
edge constraints. This is the mathematical source of the `2N A` common-lift
bound when the vertex set consists of two signed copies of N prices. -/
theorem graph_feasibility_transfer [Fintype V]
    (E : V → V → Prop) (a : V → V → I → ℤ)
    (f g : I → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ u v : V, E u v → coefficientNorm (a u v) ≤ A)
    (hpres : ∀ b : I → ℤ, coefficientNorm b ≤ (Fintype.card V : ℝ)*A →
      0 ≤ evaluate b f → 0 ≤ evaluate b g)
    (hfeas : ∃ z : V → ℝ, ∀ u v : V, E u v →
      z v - z u ≤ evaluate (a u v) f) :
    ∃ z : V → ℝ, ∀ u v : V, E u v → z v - z u ≤ evaluate (a u v) g := by
  obtain ⟨zf, hzf⟩ := hfeas
  apply exists_potential_of_short_closed_walks_nonnegative E
    (fun i j => evaluate (a i j) g)
  intro u p hlen
  have hlen' : (p.length : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hlen
  have hbound : coefficientNorm (pathCoefficients a p) ≤
      (Fintype.card V : ℝ)*A :=
    le_trans (path_coefficient_norm_le a A ha p)
      (mul_le_mul_of_nonneg_right hlen' hA)
  have hf := potential_difference_le_path_cost E
    (fun i j => evaluate (a i j) f) zf hzf p
  have hf' : 0 ≤ evaluate (pathCoefficients a p) f := by
    rw [evaluate_pathCoefficients]
    simpa using hf
  have hg := hpres (pathCoefficients a p) hbound hf'
  simpa only [evaluate_pathCoefficients] using hg

end CoefficientTransfer

end

end LPCompression.GraphPotential
