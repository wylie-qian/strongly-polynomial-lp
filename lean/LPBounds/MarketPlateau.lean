import Mathlib.Tactic

/-!
# Stage 38: signed reachability and market residual plateaus

The finite graph and rank lemmas below formalize the combinatorial core of the
canonical-minimum-support rule. The conversion from the implicit market to a
signed tight-constraint graph and the number of strict-residual phases are not
asserted. The handwritten note proves the market interfaces and their limits.
-/

namespace LPBounds.MarketPlateau
set_option autoImplicit false

inductive Reached {V : Type*} (edge : V → V → Prop) (seed : V → Prop) : V → Prop
  | base {v : V} : seed v → Reached edge seed v
  | step {u v : V} : Reached edge seed u → edge u v → Reached edge seed v

/-- Unit-bounded monotone labels equal one at every node forced from a unit seed. -/
theorem reached_label_one {V : Type*}
    (edge : V → V → Prop) (seed : V → Prop) (label : V → ℝ)
    (hseed : ∀ v, seed v → label v = 1)
    (hmono : ∀ u v, edge u v → label u ≤ label v)
    (hbound : ∀ v, label v ≤ 1) (v : V) (hv : Reached edge seed v) :
    label v = 1 := by
  induction hv with
  | base h => exact hseed _ h
  | @step u v hu huv ih =>
    apply le_antisymm (hbound v)
    rw [← ih]
    exact hmono u v huv

/-- Reachability is preserved if all old edges out of old reached nodes remain. -/
theorem reached_transfer {V : Type*}
    (edge next : V → V → Prop) (seed : V → Prop)
    (hkeep : ∀ u v, Reached edge seed u → edge u v → next u v)
    (v : V) (hv : Reached edge seed v) :
    Reached next seed v := by
  induction hv with
  | base h => exact Reached.base h
  | @step u v hu huv ih => exact Reached.step ih (hkeep u v hu huv)

/-- During a canonical step, the edges used by old propagation have equal unit
labels at both ends; preserving equal-label tight edges preserves the closure. -/
theorem reached_transfer_of_equal_labels {V : Type*}
    (edge next : V → V → Prop) (seed : V → Prop) (label : V → ℝ)
    (hforced : ∀ v, Reached edge seed v → label v = 1)
    (hkeep : ∀ u v, edge u v → label u = label v → next u v)
    (v : V) (hv : Reached edge seed v) :
    Reached next seed v := by
  apply reached_transfer edge next seed ?_ v hv
  intro u v hu huv
  apply hkeep u v huv
  rw [hforced u hu, hforced v (Reached.step hu huv)]

/-- The signed label determined by positive reachability. -/
noncomputable def forcedLabel {V : Type*} (neg : V → V) (P : V → Prop) (v : V) : ℤ := by
  classical
  exact if P v then 1 else if P (neg v) then -1 else 0

/-- A conjugation-closed graph and a forward-closed positive set produce
feasible ternary labels for all order constraints. -/
theorem forcedLabel_feasible {V : Type*}
    (neg : V → V) (edge : V → V → Prop) (P : V → Prop)
    (hmirror : ∀ u v, edge u v → edge (neg v) (neg u))
    (hclosed : ∀ u v, edge u v → P u → P v)
    (u v : V) (huv : edge u v) :
    forcedLabel neg P u ≤ forcedLabel neg P v := by
  classical
  by_cases hu : P u
  · have hv := hclosed u v huv hu
    simp [forcedLabel, hu, hv]
  · by_cases hv : P v
    · simp only [forcedLabel, hu, hv, ite_false, ite_true]
      split_ifs <;> norm_num
    · by_cases hnu : P (neg u)
      · simp only [forcedLabel, hu, hv, hnu, ite_false, ite_true]
        split_ifs <;> norm_num
      · have hnv : ¬ P (neg v) := fun h => hnu (hclosed _ _ (hmirror u v huv) h)
        simp [forcedLabel, hu, hv, hnu, hnv]

/-- Consistent reachability makes the labels antisymmetric under slot negation. -/
theorem forcedLabel_neg {V : Type*}
    (neg : V → V) (P : V → Prop)
    (hinvol : ∀ v, neg (neg v) = v)
    (hconsistent : ∀ v, ¬ (P v ∧ P (neg v))) (v : V) :
    forcedLabel neg P (neg v) = - forcedLabel neg P v := by
  classical
  by_cases hv : P v
  · have hn : ¬ P (neg v) := fun h => hconsistent v ⟨hv, h⟩
    simp [forcedLabel, hv, hn, hinvol]
  · by_cases hn : P (neg v)
    · simp [forcedLabel, hv, hn]
    · simp [forcedLabel, hv, hn, hinvol]

/-- Inclusion of consistent forced signed slots preserves every previously
nonzero direction coordinate, not merely its absolute support. -/
theorem forcedLabel_extension {V : Type*}
    (neg : V → V) (P Q : V → Prop)
    (hsub : ∀ v, P v → Q v)
    (hconsistent : ∀ v, ¬ (Q v ∧ Q (neg v))) (v : V)
    (hnonzero : forcedLabel neg P v ≠ 0) :
    forcedLabel neg Q v = forcedLabel neg P v := by
  classical
  by_cases hp : P v
  · have hq := hsub v hp
    simp [forcedLabel, hp, hq]
  · have hpn : P (neg v) := by
      by_contra h
      simp [forcedLabel, hp, h] at hnonzero
    have hqn := hsub (neg v) hpn
    have hnq : ¬ Q v := fun h => hconsistent v ⟨h, hqn⟩
    simp [forcedLabel, hp, hpn, hnq, hqn]

/-- Preserving old nonzero coordinates and adding a new one strictly increases
support rank. This is the finite-dimensional progress quantity for a plateau. -/
theorem support_rank_strict {I : Type*} [Fintype I]
    (d e : I → ℤ)
    (hkeep : ∀ i, d i ≠ 0 → e i = d i)
    (hnew : ∃ i, d i = 0 ∧ e i ≠ 0) :
    (Finset.univ.filter (fun i => d i ≠ 0)).card <
      (Finset.univ.filter (fun i => e i ≠ 0)).card := by
  classical
  have hsub : Finset.univ.filter (fun i => d i ≠ 0) ⊆
      Finset.univ.filter (fun i => e i ≠ 0) := by
    intro i hi
    have hd := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ i, by rw [hkeep i hd]; exact hd⟩
  obtain ⟨i, hdi, hei⟩ := hnew
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_subset_ne).mpr
  refine ⟨hsub, ?_⟩
  intro heq
  have hm : i ∈ Finset.univ.filter (fun j => e j ≠ 0) := by simp [hei]
  rw [← heq] at hm
  exact (Finset.mem_filter.mp hm).2 hdi

/-- Each strict inclusion contributes one unit to the cardinality increase. -/
theorem strict_chain_card_growth {I : Type*} [DecidableEq I]
    (A : ℕ → Finset I) (k : ℕ) :
    (∀ j, j < k → A j ⊂ A (j+1)) → (A 0).card + k ≤ (A k).card := by
  induction k with
  | zero => intro h; simp
  | succ k ih =>
    intro h
    have hp := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hs := Finset.card_lt_card (h k (Nat.lt_succ_self k))
    omega

/-- A nonempty initial support allows at most dimension minus one strict
same-residual support extensions. Expressed without truncated subtraction. -/
theorem positive_support_chain_length {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℕ → Finset I) (k : ℕ) (hstart : (A 0).Nonempty)
    (hstep : ∀ j, j < k → A j ⊂ A (j+1)) :
    k + 1 ≤ Fintype.card I := by
  have hg := strict_chain_card_growth A k hstep
  have hpos := Finset.one_le_card.mpr hstart
  have hb : (A k).card ≤ Fintype.card I := Finset.card_le_univ _
  omega

/-- Saturating the allocation/least-payoff inequality forces every positive-
mass option to attain the least payoff. This is the tangent-face interface. -/
theorem saturated_allocation_options_are_minimal {E O : Type*}
    [Fintype E] [Fintype O]
    (w g : E → ℝ) (a pay : E → O → ℝ)
    (ha : ∀ e o, 0 ≤ a e o)
    (hmass : ∀ e, ∑ o, a e o = w e)
    (hmin : ∀ e o, a e o ≠ 0 → g e ≤ pay e o)
    (heq : (∑ e, ∑ o, a e o * pay e o) = ∑ e, w e * g e)
    (e : E) (o : O) (hpos : 0 < a e o) :
    pay e o = g e := by
  have hn : ∀ e o, 0 ≤ a e o * (pay e o - g e) := by
    intro e o
    by_cases hz : a e o = 0
    · simp [hz]
    · exact mul_nonneg (ha e o) (sub_nonneg.mpr (hmin e o hz))
  have hs : (∑ e, ∑ o, a e o * (pay e o - g e)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass]
    linarith
  have hrow : (∑ o, a e o * (pay e o - g e)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => Finset.sum_nonneg (fun j hj => hn k j))).mp hs e (Finset.mem_univ e)
  have hterm : a e o * (pay e o - g e) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hn e j)).mp hrow o (Finset.mem_univ o)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos))

/-- A finite system with repeated normals is equivalent to its strongest
right-hand side per normal, assuming each retained bound is attained. -/
theorem compress_parallel_constraints {E K X : Type*}
    (key : E → K) (rhs : E → ℝ) (value : K → X → ℝ) (tight : K → ℝ)
    (hlower : ∀ e, tight (key e) ≤ rhs e)
    (hattain : ∀ k, ∃ e, key e = k ∧ rhs e = tight k) (x : X) :
    (∀ e, value (key e) x ≤ rhs e) ↔ ∀ k, value k x ≤ tight k := by
  constructor
  · intro h k
    obtain ⟨e, hkey, hrhs⟩ := hattain k
    simpa only [hkey, hrhs] using h e
  · intro h e
    exact (h (key e)).trans (hlower e)

/-- Any signed feasible unit labeling forbids a forced outside node or a
pair of opposite forced nodes. This handles paths through the unique zero slot. -/
theorem forced_closure_has_no_conflict {V : Type*}
    (edge : V → V → Prop) (seed : V → Prop) (neg : V → V)
    (zero : V) (label : V → ℝ)
    (hseed : ∀ v, seed v → label v = 1)
    (hmono : ∀ u v, edge u v → label u ≤ label v)
    (hbound : ∀ v, label v ≤ 1)
    (hzero : label zero = 0) (hneg : ∀ v, label (neg v) = -label v) :
    ¬ Reached edge seed zero ∧
      ∀ v, ¬ (Reached edge seed v ∧ Reached edge seed (neg v)) := by
  constructor
  · intro h
    have hu := reached_label_one edge seed label hseed hmono hbound zero h
    linarith
  · intro v h
    have hu := reached_label_one edge seed label hseed hmono hbound v h.1
    have hv := reached_label_one edge seed label hseed hmono hbound (neg v) h.2
    rw [hneg v] at hv
    linarith

/-- Uniform allocation inside an exact active-profile group reproduces the
allocated column mass. It does not require equal individual wealths. -/
theorem uniform_lift_column_mass {E : Type*} [Fintype E]
    (w : E → ℝ) (W A : ℝ) (hmass : (∑ e, w e) = W) (hW : W ≠ 0) :
    (∑ e, w e * (A / W)) = A := by
  rw [← Finset.sum_mul, hmass]
  field_simp

/-- When individual wealth and group wealth are strictly positive, uniform
lifting preserves exactly which group options have positive allocated mass. -/
theorem uniform_lift_positive_iff (w W A : ℝ) (hw : 0 < w) (hW : 0 < W) :
    0 < w * (A / W) ↔ 0 < A := by
  constructor
  · intro h
    by_contra hn
    have hA : A ≤ 0 := le_of_not_gt hn
    have hr : A / W ≤ 0 := div_nonpos_of_nonpos_of_nonneg hA hW.le
    have hp : w * (A / W) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le hr
    linarith
  · intro hA
    exact mul_pos hw (div_pos hA hW)

end LPBounds.MarketPlateau
