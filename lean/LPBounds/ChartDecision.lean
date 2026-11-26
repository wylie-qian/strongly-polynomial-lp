import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a normalized LP basis table we prove exact witness transfers under
    diagonal equivalence, one-sided transfers from entry bounds, and an
    exact three-slice test under a rank-one residual. The final family
    exhibits opposite sides on nearby inputs. -/

namespace LPBounds
noncomputable section
open scoped BigOperators

variable {I J : Type*}

/-- Exact row space, expressed in the supplied basis coordinates. -/
def chartRow [Fintype I] (A : Matrix I J ℝ) (v : J → ℝ) : Prop :=
  ∃ c : I → ℝ, ∀ j, v j = ∑ i, c i * A i j

/-- Orthogonal complement of the row space. -/
def chartNull [Fintype J] (A : Matrix I J ℝ) (w : J → ℝ) : Prop :=
  ∀ i, (∑ j, A i j * w j) = 0

/-- When both tables are normalized on the same pivot columns, the only
    eligible row factors for a column scaling are the pivot factors. -/
def chartMatches (A B : Matrix I J ℝ) (pivot : I → J) (d : J → ℝ) : Prop :=
  ∀ i j, d (pivot i) * B i j = A i j * d j

/-- The positive and zero coordinates can be prescribed independently.
    A singleton positive set tests one target. Complementary sets specify
    the exact support of a nonnegative witness. -/
def chartWitness (K : (J → ℝ) → Prop) (pos zero : Set J) : Prop :=
  ∃ v, K v ∧ (∀ j, 0 ≤ v j) ∧ (∀ j ∈ pos, 0 < v j) ∧ (∀ j ∈ zero, v j = 0)

theorem chartMatches_inverse {A B : Matrix I J ℝ} {pivot : I → J} {d : J → ℝ}
    (hd : ∀ j, 0 < d j) (h : chartMatches A B pivot d) :
    chartMatches B A pivot (fun j => (d j)⁻¹) := by
  intro i j
  have hi := (hd (pivot i)).ne'
  have hj := (hd j).ne'
  have eq := h i j
  field_simp
  linear_combination -eq

/-- Multiplying coordinates by their verified positive factors sends any
    original row combination into the short row space. -/
theorem chartRow_forward [Fintype I] {A B : Matrix I J ℝ} {pivot : I → J} {d : J → ℝ}
    (h : chartMatches A B pivot d) {v : J → ℝ} (hv : chartRow A v) :
    chartRow B (fun j => v j * d j) := by
  obtain ⟨c, hc⟩ := hv
  refine ⟨fun i => c i * d (pivot i), fun j => ?_⟩
  change v j * d j = ∑ i, (c i * d (pivot i)) * B i j
  rw [hc j, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_assoc] using congrArg (fun z => c i * z) (h i j).symm

/-- Reciprocal scaling sends a vector orthogonal to every original row
    to a vector orthogonal to every short row. -/
theorem chartNull_forward [Fintype J] {A B : Matrix I J ℝ} {pivot : I → J} {d : J → ℝ}
    (hd : ∀ j, 0 < d j) (h : chartMatches A B pivot d) {w : J → ℝ} (hw : chartNull A w) :
    chartNull B (fun j => w j * (d j)⁻¹) := by
  intro i
  have eq : d (pivot i) * (∑ j, B i j * (w j * (d j)⁻¹)) = 0 := by
    rw [Finset.mul_sum, ← hw i]
    apply Finset.sum_congr rfl
    intro j _
    calc
      d (pivot i) * (B i j * (w j * (d j)⁻¹)) =
          (d (pivot i) * B i j) * (w j * (d j)⁻¹) := by ring
      _ = _ := by rw [h i j]; field_simp [(hd j).ne']
  exact (mul_eq_zero.mp eq).resolve_left (hd (pivot i)).ne'

private theorem chartWitness_forward {K L : (J → ℝ) → Prop} {d : J → ℝ}
    (hd : ∀ j, 0 < d j) (transport : ∀ v, K v → L (fun j => v j * d j))
    {pos zero : Set J} (h : chartWitness K pos zero) : chartWitness L pos zero := by
  obtain ⟨v, hv, hn, hp, hz⟩ := h
  exact ⟨fun j => v j * d j, transport v hv, fun j => mul_nonneg (hn j) (hd j).le,
    fun j hj => mul_pos (hp j hj) (hd j), fun j hj => by
      change v j * d j = 0
      rw [hz j hj, zero_mul]⟩

/-- An accepted ratio test certifies both sides for every choice of
    required positive coordinates and coordinates fixed to zero. -/
theorem chartDecision_both [Fintype I] [Fintype J]
    {A B : Matrix I J ℝ} {pivot : I → J} {d : J → ℝ}
    (hd : ∀ j, 0 < d j) (h : chartMatches A B pivot d) (pos zero : Set J) :
    (chartWitness (chartRow A) pos zero ↔ chartWitness (chartRow B) pos zero) ∧
    (chartWitness (chartNull A) pos zero ↔ chartWitness (chartNull B) pos zero) := by
  have di : ∀ j, 0 < (d j)⁻¹ := fun j => inv_pos.mpr (hd j)
  have hi := chartMatches_inverse hd h
  refine ⟨⟨chartWitness_forward hd (fun _ => chartRow_forward h),
    chartWitness_forward di (fun _ => chartRow_forward hi)⟩,
    ⟨chartWitness_forward di (fun _ => chartNull_forward hd h), ?_⟩⟩
  apply chartWitness_forward hd
  intro w hw
  simpa only [inv_inv] using chartNull_forward di hi hw

/-- A failed multiplicative check on one rectangle excludes a full
    positive diagonal equivalence. No division on table entries is needed. -/
theorem chartRectangle_identity {A B : Matrix I J ℝ} {pivot : I → J} {d : J → ℝ}
    (hd : ∀ j, 0 < d j) (h : chartMatches A B pivot d) (i k : I) (j l : J) :
    B i j * B k l * A i l * A k j = A i j * A k l * B i l * B k j := by
  have rowFactors := mul_ne_zero (hd (pivot i)).ne' (hd (pivot k)).ne'
  apply mul_left_cancel₀ rowFactors
  calc
    (d (pivot i) * d (pivot k)) * (B i j * B k l * A i l * A k j) =
        (d (pivot i) * B i j) * (d (pivot k) * B k l) * A i l * A k j := by ring
    _ = A i j * A k l * ((A i l * d l) * (A k j * d j)) := by
      rw [h i j, h k l]; ring
    _ = _ := by rw [← h i l, ← h k j]; ring

theorem chartRow_dot_null [Fintype I] [Fintype J] {A : Matrix I J ℝ}
    {v w : J → ℝ} (hv : chartRow A v) (hw : chartNull A w) : (∑ j, v j * w j) = 0 := by
  obtain ⟨c, hc⟩ := hv
  calc
    _ = ∑ j, ∑ i, c i * (A i j * w j) := by simp only [hc, Finset.sum_mul, mul_assoc]
    _ = ∑ i, c i * ∑ j, A i j * w j := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = 0 := Finset.sum_eq_zero (fun i _ => by rw [hw i, mul_zero])

theorem chartSides_disjoint [Fintype I] [Fintype J] {A : Matrix I J ℝ} {pos zero : Set J}
    (hp : pos.Nonempty) : ¬(chartWitness (chartRow A) pos zero ∧
                             chartWitness (chartNull A) pos zero) := by
  rintro ⟨⟨v, hv, hn, hpos, _⟩, ⟨w, hw, hm, hpos', _⟩⟩
  obtain ⟨t, ht⟩ := hp
  have hle : v t * w t ≤ ∑ j, v j * w j := Finset.single_le_sum
    (fun j _ => mul_nonneg (hn j) (hm j)) (Finset.mem_univ t)
  rw [chartRow_dot_null hv hw] at hle
  exact (mul_pos (hpos t ht) (hpos' t ht)).not_ge hle

/-- Basis table with identity pivot block and nonpivot coefficient block A. -/
def chartStandard [DecidableEq I] (A : Matrix I J ℝ) : Matrix I (I ⊕ J) ℝ
  | i, .inl k => if i = k then 1 else 0
  | i, .inr j => A i j

/-- The coefficients of a row vector in a canonical table are its pivot entries. -/
theorem chartStandard_pivots [Fintype I] [DecidableEq I] (A : Matrix I J ℝ)
    (c : I → ℝ) (k : I) : (∑ i, c i * chartStandard A i (.inl k)) = c k := by
  simp [chartStandard, mul_ite]

/-- Increasing every nonpivot entry preserves primal feasibility by keeping
    the old coefficients. All pivot coordinates stay fixed. -/
theorem chartStandard_primal_grows [Fintype I] [DecidableEq I]
    {A B : Matrix I J ℝ} (hAB : ∀ i j, A i j ≤ B i j) {v : I ⊕ J → ℝ}
    (hv : chartRow (chartStandard A) v) (hn : ∀ j, 0 ≤ v j) :
    ∃ w, chartRow (chartStandard B) w ∧ (∀ j, v j ≤ w j) ∧
      ∀ i, w (.inl i) = v (.inl i) := by
  obtain ⟨c, hc⟩ := hv
  have piv (i : I) : v (.inl i) = c i := (hc (.inl i)).trans (chartStandard_pivots A c i)
  refine ⟨fun j => ∑ i, c i * chartStandard B i j, ⟨c, fun _ => rfl⟩, ?_, ?_⟩
  · intro j
    rcases j with i | j
    · exact ((piv i).trans (chartStandard_pivots B c i).symm).le
    · rw [hc (.inr j)]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hAB i j)
        (by simpa only [piv i] using hn (.inl i)))
  · intro i
    exact (chartStandard_pivots B c i).trans (piv i).symm

private theorem chartStandard_null_iff [Fintype I] [DecidableEq I] [Fintype J]
    {A : Matrix I J ℝ} {w : I ⊕ J → ℝ} :
    chartNull (chartStandard A) w ↔ ∀ i, w (.inl i) + ∑ j, A i j * w (.inr j) = 0 := by
  simp [chartNull, Fintype.sum_sum_type, chartStandard, ite_mul]

/-- In the complementary canonical table the nonpivots become pivots and
    the coefficient block becomes the negative transpose. -/
theorem chartStandard_complement [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (w : I ⊕ J → ℝ) :
    chartNull (chartStandard A) w ↔
    chartRow (chartStandard (fun j i => -A i j)) (fun u : J ⊕ I => w u.swap) := by
  rw [chartStandard_null_iff]
  constructor
  · intro hw
    refine ⟨fun j => w (.inr j), ?_⟩
    rintro (j | i)
    · exact (chartStandard_pivots (fun j i => -A i j) (fun j => w (.inr j)) j).symm
    · change w (.inl i) = ∑ j, w (.inr j) * (-A i j)
      simp only [mul_neg, Finset.sum_neg_distrib]
      simpa only [mul_comm] using (eq_neg_of_add_eq_zero_left (hw i))
  · rintro ⟨c, hc⟩ i
    have piv (j : J) : w (.inr j) = c j :=
      (hc (.inl j)).trans (chartStandard_pivots _ c j)
    have eq := hc (.inr i)
    change w (.inl i) = ∑ j, c j * (-A i j) at eq
    simp only [mul_neg, Finset.sum_neg_distrib] at eq
    simp only [piv, eq, mul_comm, neg_add_cancel]

/-- After the coordinate swap, the same target can be tested in the
    complementary row space using the identical nonnegativity test. -/
theorem chartStandard_dual_target [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (t : I ⊕ J) :
    chartWitness (chartNull (chartStandard A)) {t} ∅ ↔
    chartWitness (chartRow (chartStandard (fun j i => -A i j))) {t.swap} ∅ := by
  constructor
  · rintro ⟨w, hw, hn, hp, _⟩
    refine ⟨fun u => w u.swap, (chartStandard_complement A w).mp hw,
      fun u => hn u.swap, ?_, fun _ e => e.elim⟩
    rintro _ rfl
    simpa only [Sum.swap_swap] using hp t rfl
  · rintro ⟨v, hv, hn, hp, _⟩
    let w (u : I ⊕ J) := v u.swap
    have lift : chartRow (chartStandard (fun j i => -A i j)) (fun u : J ⊕ I => w u.swap) := by
      simpa only [w, Sum.swap_swap] using hv
    refine ⟨w, (chartStandard_complement A w).mpr lift, fun u => hn u.swap, ?_,
      fun _ e => e.elim⟩
    rintro _ rfl
    exact hp _ rfl

/-- The dual table inherits the same residual rank with swapped factors.
    No magnitude bound on the factors is needed. -/
theorem chartRankOne_complement {A H : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ}
    (h : ∀ i j, A i j = H i j + a i * b j) (j : J) (i : I) :
    -A i j = -H i j + (-b j) * a i := by rw [h]; ring

/-- On the dual side the direction of the entrywise comparison reverses.
    Keep the nonpivot coordinates and recompute the pivot coordinates. -/
theorem chartStandard_dual_grows [Fintype I] [DecidableEq I] [Fintype J]
    {A B : Matrix I J ℝ} (hAB : ∀ i j, A i j ≤ B i j) {w : I ⊕ J → ℝ}
    (hw : chartNull (chartStandard B) w) (hn : ∀ j, 0 ≤ w j) :
    ∃ v, chartNull (chartStandard A) v ∧ (∀ j, w j ≤ v j) ∧
      ∀ j, v (.inr j) = w (.inr j) := by
  have old := chartStandard_null_iff.mp hw
  let v : I ⊕ J → ℝ := Sum.elim (fun i => -(∑ j, A i j * w (.inr j))) (fun j => w (.inr j))
  refine ⟨v, chartStandard_null_iff.mpr (fun i => ?_), ?_, fun _ => rfl⟩
  · dsimp [v]
    ring
  · intro j
    rcases j with i | j
    · change w (.inl i) ≤ -(∑ j, A i j * w (.inr j))
      have le : ∑ j, A i j * w (.inr j) ≤ ∑ j, B i j * w (.inr j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (hn (.inr j)))
      linarith [old i]
    · exact le_rfl

private theorem chartWitness_of_growing {K L : (J → ℝ) → Prop} {pos : Set J}
    (transfer : ∀ v, K v → (∀ j, 0 ≤ v j) → ∃ w, L w ∧ ∀ j, v j ≤ w j)
    (hp : chartWitness K pos ∅) : chartWitness L pos ∅ := by
  obtain ⟨v, hv, hn, ht, _⟩ := hp
  obtain ⟨w, hw, hle⟩ := transfer v hv hn
  exact ⟨w, hw, fun j => (hn j).trans (hle j),
    fun j hj => (ht j hj).trans_le (hle j), fun _ h => h.elim⟩

/-- Cheap lower and upper short LPs can certify an actual target without
    constructing the hidden diagonal. True row/nonnegative certificates
    grow from the lower bound, and true orthogonal ones from the upper. -/
theorem chartInterval_certificate [Fintype I] [DecidableEq I] [Fintype J]
    {raw : Matrix I (I ⊕ J) ℝ} {lower actual upper : Matrix I J ℝ}
    (hlo : ∀ i j, lower i j ≤ actual i j) (hhi : ∀ i j, actual i j ≤ upper i j)
    (lift : ∃ d : I ⊕ J → ℝ, (∀ j, 0 < d j) ∧ chartMatches raw (chartStandard actual) Sum.inl d)
    (pos : Set (I ⊕ J)) :
    (chartWitness (chartRow (chartStandard lower)) pos ∅ → chartWitness (chartRow raw) pos ∅) ∧
    (chartWitness (chartNull (chartStandard upper)) pos ∅ → chartWitness (chartNull raw) pos ∅) := by
  obtain ⟨d, hd, eq⟩ := lift
  obtain ⟨primal, dual⟩ := chartDecision_both hd eq pos ∅
  constructor
  · intro h
    apply primal.mpr
    apply chartWitness_of_growing (K := chartRow (chartStandard lower)) _ h
    intro v hv hn
    obtain ⟨w, hw, le, _⟩ := chartStandard_primal_grows hlo hv hn
    exact ⟨w, hw, le⟩
  · intro h
    apply dual.mpr
    apply chartWitness_of_growing (K := chartNull (chartStandard upper)) _ h
    intro v hv hn
    obtain ⟨w, hw, le, _⟩ := chartStandard_dual_grows hhi hv hn
    exact ⟨w, hw, le⟩

/-- Row output for the standard table once the single large direction has
    fixed value s. Pivot entries are precisely the row coefficients. -/
def chartSection [Fintype I] (H : Matrix I J ℝ) (b : J → ℝ) (s : ℝ) (x : I → ℝ) :
    I ⊕ J → ℝ :=
  Sum.elim x (fun j => (∑ i, x i * H i j) + s * b j)

def chartPair [Fintype I] (a x : I → ℝ) : ℝ := ∑ i, x i * a i

/-- Every nonzero rank-one residual can be certified by one rectangular
    identity per entry, using any nonzero pivot. The proof recovers both
    factors directly from its pivot column and row. -/
theorem chartRankOne_pivot_test (E : Matrix I J ℝ) (p : I) (q : J) (hp : E p q ≠ 0) :
    (∀ i j, E p q * E i j = E i q * E p j) ↔
    ∃ a : I → ℝ, ∃ b : J → ℝ, ∀ i j, E i j = a i * b j := by
  constructor
  · intro h
    refine ⟨fun i => E i q / E p q, fun j => E p j, ?_⟩
    intro i j
    field_simp [hp]
    linear_combination h i j
  · rintro ⟨a, b, h⟩ i j
    simp only [h]
    ring

theorem chartRankOne_row [Fintype I] [DecidableEq I] {A H : Matrix I J ℝ}
    {a : I → ℝ} {b : J → ℝ} (h : ∀ i j, A i j = H i j + a i * b j)
    (x : I → ℝ) (j : I ⊕ J) : (∑ i, x i * chartStandard A i j) =
      chartSection H b (chartPair a x) x j := by
  rcases j with k | j
  · exact chartStandard_pivots A x k
  · change (∑ i, x i * A i j) = (∑ i, x i * H i j) + (∑ i, x i * a i) * b j
    simp only [h, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

private theorem chartPair_scale [Fintype I] (a x : I → ℝ) (k : ℝ) :
    chartPair a (fun i => k * x i) = k * chartPair a x := by
  simp [chartPair, Finset.mul_sum, mul_assoc]

private theorem chartScale_sign (z : ℝ) :
    ∃ k : ℝ, 0 < k ∧ (k * z = -1 ∨ k * z = 0 ∨ k * z = 1) := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · exact ⟨-z⁻¹, by simpa using inv_lt_zero.mpr hz, Or.inl (by field_simp [hz.ne])⟩
  · exact ⟨1, one_pos, Or.inr (Or.inl (by rw [hz, mul_zero]))⟩
  · exact ⟨z⁻¹, inv_pos.mpr hz, Or.inr (Or.inr (inv_mul_cancel₀ hz.ne'))⟩

/-- For a rank-one residual both factors may be arbitrary reals. Every
    witness lies, up to positive scaling, in one of three affine slices.
    The equivalence holds also for multiple positive and zero coordinates. -/
theorem chartRankOne_three_sections [Fintype I] [DecidableEq I] {A H : Matrix I J ℝ}
    {a : I → ℝ} {b : J → ℝ} (h : ∀ i j, A i j = H i j + a i * b j)
    (pos zero : Set (I ⊕ J)) :
    chartWitness (chartRow (chartStandard A)) pos zero ↔
      ∃ s x, (s = -1 ∨ s = 0 ∨ s = 1) ∧ chartPair a x = s ∧
        (∀ j, 0 ≤ chartSection H b s x j) ∧ (∀ j ∈ pos, 0 < chartSection H b s x j) ∧
        ∀ j ∈ zero, chartSection H b s x j = 0 := by
  constructor
  · rintro ⟨v, ⟨c, hc⟩, hn, hp, hz⟩
    obtain ⟨k, hk, sign⟩ := chartScale_sign (chartPair a c)
    let x : I → ℝ := fun i => k * c i
    have hs : chartPair a x = k * chartPair a c := chartPair_scale a c k
    have eq (j : I ⊕ J) : chartSection H b (k * chartPair a c) x j = k * v j := by
      rw [← hs, ← chartRankOne_row h, hc j, Finset.mul_sum]
      simp only [x, mul_assoc]
    exact ⟨k * chartPair a c, x, sign, hs, fun j => (eq j).symm ▸ mul_nonneg hk.le (hn j),
      fun j hj => (eq j).symm ▸ mul_pos hk (hp j hj),
      fun j hj => by rw [eq j, hz j hj, mul_zero]⟩
  · rintro ⟨s, x, _, rfl, hn, hp, hz⟩
    exact ⟨_, ⟨x, fun j => (chartRankOne_row h x j).symm⟩, hn, hp, hz⟩

/-- Attainable pairs (large-direction value, target-coordinate value)
    before enforcing the large-direction equality. -/
def chartSectionTrace [Fintype I] (H : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ)
    (s : ℝ) (t : I ⊕ J) : Set (ℝ × ℝ) :=
  {p | ∃ x, (∀ j, 0 ≤ chartSection H b s x j) ∧ chartPair a x = p.1 ∧
      chartSection H b s x t = p.2}

/-- The three traces test exactly whether the original target has a
    nonnegative row witness with strictly positive target coordinate. -/
theorem chartRankOne_target_iff [Fintype I] [DecidableEq I] {A H : Matrix I J ℝ}
    {a : I → ℝ} {b : J → ℝ} (h : ∀ i j, A i j = H i j + a i * b j)
    (t : I ⊕ J) :
    chartWitness (chartRow (chartStandard A)) {t} ∅ ↔
      ∃ s, (s = -1 ∨ s = 0 ∨ s = 1) ∧ ∃ z > 0, (s,z) ∈ chartSectionTrace H a b s t := by
  rw [chartRankOne_three_sections h]
  constructor
  · rintro ⟨s, x, hsign, hx, hn, hp, _⟩
    exact ⟨s, hsign, _, hp t rfl, x, hn, hx, rfl⟩
  · rintro ⟨s, hsign, z, hz, x, hn, hx, ht⟩
    refine ⟨s, x, hsign, hx, hn, ?_, fun _ e => e.elim⟩
    rintro _ rfl
    exact ht.symm ▸ hz

/-- Orthogonal target membership has exactly the same three-section test,
    applied to the negative transposed short base and the swapped factors. -/
theorem chartRankOne_dual_target_iff [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A H : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ} (h : ∀ i j, A i j = H i j + a i * b j)
    (t : I ⊕ J) : chartWitness (chartNull (chartStandard A)) {t} ∅ ↔
      ∃ s, (s = -1 ∨ s = 0 ∨ s = 1) ∧ ∃ z > 0,
        (s,z) ∈ chartSectionTrace (fun j i => -H i j) (fun j => -b j) a s t.swap := by
  rw [chartStandard_dual_target]
  exact chartRankOne_target_iff (chartRankOne_complement h) t.swap

private theorem chartPair_mix [Fintype I] (a x y : I → ℝ) (k : ℝ) :
    chartPair a (fun i => k * x i + (1-k) * y i) =
      k * chartPair a x + (1-k) * chartPair a y := by
  simp only [chartPair, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem chartSection_mix [Fintype I] (H : Matrix I J ℝ) (b : J → ℝ)
    (s k : ℝ) (x y : I → ℝ) (j : I ⊕ J) :
    chartSection H b s (fun i => k*x i+(1-k)*y i) j =
        k * chartSection H b s x j + (1-k) * chartSection H b s y j := by
  rcases j with i | j
  · rfl
  · change chartPair (fun i => H i j) _ + s * b j =
        k * (chartPair (fun i => H i j) x + s*b j) +
        (1-k) * (chartPair (fun i => H i j) y + s*b j)
    rw [chartPair_mix]
    ring

theorem chartSectionTrace_mix [Fintype I] {H : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ}
    {s : ℝ} {t : I ⊕ J} {p q : ℝ × ℝ}
    (hp : p ∈ chartSectionTrace H a b s t) (hq : q ∈ chartSectionTrace H a b s t)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) :
    (k*p.1+(1-k)*q.1, k*p.2+(1-k)*q.2) ∈ chartSectionTrace H a b s t := by
  obtain ⟨x, hx, px, tx⟩ := hp
  obtain ⟨y, hy, py, ty⟩ := hq
  refine ⟨fun i => k * x i + (1-k) * y i, fun j => ?_, ?_, ?_⟩
  · rw [chartSection_mix]
    exact add_nonneg (mul_nonneg hk (hx j)) (mul_nonneg (sub_nonneg.mpr hk') (hy j))
  · simp only [chartPair_mix, px, py]
  · simp only [chartSection_mix, tx, ty]

private theorem chartSectionTrace_between [Fintype I] {H : Matrix I J ℝ}
    {a : I → ℝ} {b : J → ℝ} {s : ℝ} {t : I ⊕ J} {p q : ℝ × ℝ}
    (hp : p ∈ chartSectionTrace H a b s t) (hq : q ∈ chartSectionTrace H a b s t)
    (pl : p.1 < s) (qr : s < q.1) (pz : 0 ≤ p.2) (qz : 0 ≤ q.2)
    (strict : 0 < p.2 ∨ 0 < q.2) :
    ∃ z > 0, (s, z) ∈ chartSectionTrace H a b s t := by
  let k := (q.1 - s) / (q.1-p.1)
  have den := sub_pos.mpr (pl.trans qr)
  have kp : 0 < k := div_pos (sub_pos.mpr qr) den
  have kl : k < 1 := by dsimp [k]; apply (div_lt_one den).mpr; linarith
  have eq : k*p.1+(1-k)*q.1 = s := by dsimp [k]; field_simp; ring
  refine ⟨_, ?_, eq ▸ chartSectionTrace_mix hp hq kp.le kl.le⟩
  rcases strict with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos kp h) (mul_nonneg (sub_nonneg.mpr kl.le) qz)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg kp.le pz) (mul_pos (sub_pos.mpr kl) h)

/-- At an interior value of the large-direction coordinate a strictly
    positive target anywhere in the section suffices. The positions
    on either side may have zero target coordinate. -/
theorem chartRankOne_strict_interior [Fintype I] {H : Matrix I J ℝ}
    {a : I → ℝ} {b : J → ℝ} {s : ℝ} {t : I ⊕ J} {p q r : ℝ × ℝ}
    (hp : p ∈ chartSectionTrace H a b s t) (hq : q ∈ chartSectionTrace H a b s t)
    (hr : r ∈ chartSectionTrace H a b s t) (pl : p.1 < s) (qr : s < q.1)
    (rt : 0 < r.2) : ∃ z > 0, (s, z) ∈ chartSectionTrace H a b s t := by
  have nn : ∀ u ∈ chartSectionTrace H a b s t, 0 ≤ u.2 := by
    rintro u ⟨x, hx, _, eq⟩
    rw [← eq]
    exact hx t
  rcases lt_trichotomy r.1 s with h | h | h
  · exact chartSectionTrace_between hr hq h qr rt.le (nn q hq) (Or.inl rt)
  · exact ⟨r.2, rt, by simpa only [← h, Prod.mk.eta] using hr⟩
  · exact chartSectionTrace_between hp hr pl h (nn p hp) rt.le (Or.inr rt)

/-- At a finite endpoint, an optimal dual solution exhibits the face by
    turning its positive-multiplier slacks into equalities. -/
theorem chartRankOne_endpoint_face {K : Type*} [Fintype K] (dual slack : K → ℝ)
    {endpoint value : ℝ} (hd : ∀ i, 0 ≤ dual i) (hs : ∀ i, 0 ≤ slack i)
    (gap : endpoint - value = ∑ i, dual i * slack i) :
    value = endpoint ↔ ∀ i, 0 < dual i → slack i = 0 := by
  constructor
  · intro eq i hi
    have hzero : (∑ j, dual j * slack j) = 0 := by linarith
    have hle := Finset.single_le_sum (fun j _ => mul_nonneg (hd j) (hs j)) (Finset.mem_univ i)
    rw [hzero] at hle
    exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (hd i) (hs i)))).resolve_left hi.ne'
  · intro eq
    have hzero : (∑ j, dual j * slack j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : 0 < dual i
      · rw [eq i h, mul_zero]
      · rw [le_antisymm (le_of_not_gt h) (hd i), zero_mul]
    linarith

/-- A dual vector for maximizing the large-direction objective gives its
    gap explicitly as a sum of nonnegative slacks of the short table.
    Applying this also to the negated objective covers lower endpoints. -/
theorem chartSection_dual_gap [Fintype I] [Fintype J]
    (H : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) (s : ℝ) (D : I ⊕ J → ℝ)
    (stationary : ∀ i, D (.inl i) + ∑ j, H i j * D (.inr j) = -a i) (x : I → ℝ) :
    s * (∑ j, b j * D (.inr j)) - chartPair a x =
      ∑ u, D u * chartSection H b s x u := by
  have expand : -(chartPair a x) =
      (∑ i, x i * D (.inl i)) + ∑ j, (∑ i, x i * H i j) * D (.inr j) := by
    calc
      _ = ∑ i, x i * (-a i) := by simp [chartPair]
      _ = ∑ i, (x i * D (.inl i) + ∑ j, (x i * H i j) * D (.inr j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← stationary i, mul_add, Finset.mul_sum]
        simp only [mul_assoc]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
  rw [sub_eq_add_neg, expand, Fintype.sum_sum_type]
  change _ = (∑ i, D (.inl i) * x i) +
    ∑ j, D (.inr j) * ((∑ i, x i * H i j) + s * b j)
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_comm, mul_assoc, add_comm, add_left_comm]

/-- The short section has an exact exposed-face description even if the
    optimal direction is attained only on a lower-dimensional face. -/
theorem chartSection_endpoint_constraints [Fintype I] [Fintype J]
    (H : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ) (s : ℝ) (D : I ⊕ J → ℝ)
    (stationary : ∀ i, D (.inl i) + ∑ j, H i j * D (.inr j) = -a i)
    (hd : ∀ u, 0 ≤ D u) (x : I → ℝ) (hx : ∀ u, 0 ≤ chartSection H b s x u) :
    chartPair a x = s * (∑ j, b j * D (.inr j)) ↔
      ∀ u, 0 < D u → chartSection H b s x u = 0 :=
  chartRankOne_endpoint_face D _ hd hx (chartSection_dual_gap H a b s D stationary x)

/-- The signed parameter is visible in the last two-column minor. -/
def chartCollision (c s e : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 0, c, -c; 0, 1, -s, s+e]

theorem chartCollision_minor (c s e : ℝ) :
    chartCollision c s e 0 2 * chartCollision c s e 1 3 -
    chartCollision c s e 0 3 * chartCollision c s e 1 2 = c * e := by
  simp [chartCollision]
  ring

theorem chartCollision_positive {c s e : ℝ} (hc : 0 < c) (hs : 0 < s) (he : 0 < e) :
    chartWitness (chartRow (chartCollision c s e)) Set.univ ∅ := by
  let v : Fin 4 → ℝ := ![2*s+e, 2*c, c*e, c*e]
  have hv : ∀ j, 0 < v j := by
    intro j
    fin_cases j <;> dsimp [v] <;> positivity
  refine ⟨v, ⟨![2*s+e, 2*c], ?_⟩, fun j => (hv j).le, fun j _ => hv j,
    fun _ h => h.elim⟩
  intro j
  fin_cases j <;> simp [chartCollision, v, Fin.sum_univ_two] <;> ring

theorem chartCollision_negative {c s e : ℝ} (hc : 0 < c) (hs : 0 < s) (he : 0 < e) :
    chartWitness (chartNull (chartCollision c s (-e))) Set.univ ∅ := by
  let w : Fin 4 → ℝ := ![c*e, s*e+e^2, 2*s, 2*s+e]
  have hw : ∀ j, 0 < w j := by
    intro j
    fin_cases j <;> dsimp [w] <;> positivity
  refine ⟨w, ?_, fun j => (hw j).le, fun j _ => hw j, fun _ h => h.elim⟩
  intro i
  fin_cases i <;> simp [chartCollision, w, Fin.sum_univ_four] <;> ring

end
end LPBounds
