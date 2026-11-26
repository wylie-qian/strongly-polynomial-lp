import LPBounds.BlockGluing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Compressing the magnitudes of independent alternating cycles

On a normalized cycle the ratio between the magnitudes of its two alternating
matchings is a positive chord magnitude or its reciprocal. Independent cycle
flips contribute multiplicatively to a determinant. The cancellation case
where the ratio is exactly one is included.
-/

namespace LPBounds

open scoped BigOperators
open SignType

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The three short representatives of a positive chord magnitude. -/
def cactusRatioRepresentative (q : K) : K :=
  if q < 1 then 1 / 2 else if q = 1 then 1 else 2

omit [IsStrictOrderedRing K] in
theorem cactusRatioRepresentative_values (q : K) :
    cactusRatioRepresentative q = 1 / 2 ∨ cactusRatioRepresentative q = 1 ∨
      cactusRatioRepresentative q = 2 := by
  unfold cactusRatioRepresentative
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem cactusRatioRepresentative_pos (q : K) : 0 < cactusRatioRepresentative q := by
  rcases cactusRatioRepresentative_values q with h | h | h <;> rw [h] <;> norm_num

theorem cactusRatioRepresentative_sub_one (q : K) :
    sign (cactusRatioRepresentative q - 1) = sign (q - 1) := by
  rcases lt_trichotomy q 1 with h | rfl | h
  · rw [sign_neg (sub_neg.mpr h), cactusRatioRepresentative, ite_eq_left h]
    apply sign_neg
    norm_num
  · simp [cactusRatioRepresentative]
  · rw [sign_pos (sub_pos.mpr h), cactusRatioRepresentative, ite_eq_right h.not_gt,
      ite_eq_right h.ne']
    apply sign_pos
    norm_num

theorem cactusRatioRepresentative_one_sub (q : K) :
    sign (1 - cactusRatioRepresentative q) = sign (1 - q) := by
  rw [← neg_sub (cactusRatioRepresentative q) 1, ← neg_sub q 1,
    Left.sign_neg, Left.sign_neg, cactusRatioRepresentative_sub_one]

/-- The same representative rule is valid when the reference matching uses
the chord rather than its alternating complement. -/
theorem cactusRatioRepresentative_inv {q : K} (hq : 0 < q) :
    cactusRatioRepresentative q⁻¹ = (cactusRatioRepresentative q)⁻¹ := by
  rcases lt_trichotomy q 1 with h | rfl | h
  · have hi : 1 < q⁻¹ := (one_lt_inv₀ hq).2 h
    simp [cactusRatioRepresentative, h, hi.not_gt, hi.ne']
  · simp [cactusRatioRepresentative]
  · have hi : q⁻¹ < 1 := (inv_lt_one₀ hq).2 h
    simp [cactusRatioRepresentative, h.not_gt, h.ne', hi, one_div]

/-- Signed relative weight of one cycle flip. The first bit records a sign
change of the Leibniz term, the second a reciprocal ratio. -/
def cactusFlipWeight (negative reciprocal : Bool) (q : K) : K :=
  let r := if reciprocal then q⁻¹ else q
  if negative then -r else r

private theorem cactus_direct_factor (negative : Bool) {q : K} (hq : 0 < q) :
    sign (1 + (if negative then -(cactusRatioRepresentative q) else cactusRatioRepresentative q)) =
      sign (1 + (if negative then -q else q)) := by
  cases negative
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sign_pos (add_pos zero_lt_one (cactusRatioRepresentative_pos q)),
      sign_pos (add_pos zero_lt_one hq)]
  · simpa [sub_eq_add_neg] using cactusRatioRepresentative_one_sub q

theorem cactus_flip_factor_sign (negative reciprocal : Bool) {q : K} (hq : 0 < q) :
    sign (1 + cactusFlipWeight negative reciprocal (cactusRatioRepresentative q)) =
      sign (1 + cactusFlipWeight negative reciprocal q) := by
  cases reciprocal
  · simpa [cactusFlipWeight] using cactus_direct_factor negative hq
  · simpa [cactusFlipWeight, cactusRatioRepresentative_inv hq] using
      cactus_direct_factor negative (inv_pos.mpr hq)

/-- Shortening an entry retains both its sign and its zero status. -/
def cactusShortEntry (x : K) : K :=
  if x < 0 then -cactusRatioRepresentative |x|
  else if 0 < x then cactusRatioRepresentative x else 0

omit [IsStrictOrderedRing K] in
theorem cactusShortEntry_values (x : K) :
    cactusShortEntry x ∈ ({0, 1/2, -(1/2), 1, -1, 2, -2} : Finset K) := by
  by_cases hn : x < 0
  · rcases cactusRatioRepresentative_values |x| with h | h | h <;>
      simp [cactusShortEntry, hn, h]
  · by_cases hp : 0 < x
    · rcases cactusRatioRepresentative_values x with h | h | h <;>
        simp [cactusShortEntry, hn, hp, h]
    · simp [cactusShortEntry, hn, hp]

theorem cactusShortEntry_sign (x : K) : sign (cactusShortEntry x) = sign x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [cactusShortEntry, ite_eq_left hn, sign_neg (neg_neg_of_pos (cactusRatioRepresentative_pos _)),
      sign_neg hn]
  · simp [cactusShortEntry]
  · rw [cactusShortEntry, ite_eq_right hp.not_gt, ite_eq_left hp,
      sign_pos (cactusRatioRepresentative_pos _), sign_pos hp]

theorem cactusShortEntry_abs {x : K} (hx : x ≠ 0) :
    |cactusShortEntry x| = cactusRatioRepresentative |x| := by
  rcases hx.lt_or_gt with hn | hp
  · rw [cactusShortEntry, ite_eq_left hn, abs_neg, abs_of_pos (cactusRatioRepresentative_pos |x|)]
  · rw [cactusShortEntry, ite_eq_right hp.not_gt, ite_eq_left hp, abs_of_pos hp,
      abs_of_pos (cactusRatioRepresentative_pos x)]

theorem cactusShortEntry_ne_zero {x : K} : cactusShortEntry x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · rintro h rfl
    simp [cactusShortEntry] at h
  · intro hx he
    exact hx (sign_eq_zero_iff.mp ((cactusShortEntry_sign x).symm.trans (sign_eq_zero_iff.mpr he)))

/-- Shorten the signed entries after the forest normalization. -/
def cactusShortMatrix {r c : Type*} (A : Matrix r c K) : Matrix r c K :=
  fun i j => cactusShortEntry (A i j)

private theorem cactus_one_add_of_abs {x y : K} (hs : sign y = sign x) (hx : x ≠ 0)
    (ha : |y| = cactusRatioRepresentative |x|) : sign (1 + y) = sign (1 + x) := by
  rcases hx.lt_or_gt with hn | hp
  · have hy : y < 0 := sign_eq_neg_one_iff.mp (hs.trans (sign_neg hn))
    have he : y = -cactusRatioRepresentative |x| := by rw [← ha, abs_of_neg hy, neg_neg]
    calc
      sign (1 + y) = sign (1 - cactusRatioRepresentative |x|) := by rw [he, sub_eq_add_neg]
      _ = sign (1 - |x|) := cactusRatioRepresentative_one_sub _
      _ = sign (1 + x) := by rw [abs_of_neg hn, sub_neg_eq_add]
  · have hy : 0 < y := sign_eq_one_iff.mp (hs.trans (sign_pos hp))
    rw [sign_pos (add_pos zero_lt_one hy), sign_pos (add_pos zero_lt_one hp)]

section Flips

variable {n : Type*} [DecidableEq n] [Fintype n]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cactus_subset_expansion {I : Type*} (cycles : Finset I) (w : I → K) :
    (∑ t ∈ cycles.powerset, ∏ i ∈ t, w i) = ∏ i ∈ cycles, (1 + w i) :=
  (Finset.prod_one_add cycles).symm

/-- The contribution of a permutation in the column-indexed Leibniz sum. -/
def cactusMatchingTerm (A : Matrix n n K) (σ : Equiv.Perm n) : K :=
  ((Equiv.Perm.sign σ : ℤ) : K) * ∏ j, A (σ j) j

/-- Relative signed weight of a permutation of the rows chosen by the
reference matching. Each column contributes its new-to-old entry ratio. -/
def cactusRelativeTerm (A : Matrix n n K) (M σ : Equiv.Perm n) : K :=
  ((Equiv.Perm.sign σ : ℤ) : K) * ∏ j, A (M (σ j)) j / A (M j) j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cactus_matching_term_relative (A : Matrix n n K) (M σ : Equiv.Perm n)
    (hM : ∀ j, A (M j) j ≠ 0) :
    cactusMatchingTerm A (M * σ) = cactusMatchingTerm A M * cactusRelativeTerm A M σ := by
  have he : (∏ j, A (M (σ j)) j) =
      (∏ j, A (M j) j) * ∏ j, A (M (σ j)) j / A (M j) j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [mul_comm, div_mul_cancel₀ _ (hM j)]
  simp only [cactusMatchingTerm, cactusRelativeTerm, Equiv.Perm.mul_apply, map_mul,
    Units.val_mul, Int.cast_mul]
  rw [he]
  ac_rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cactus_relative_term_of_disjoint (A : Matrix n n K) (M σ τ : Equiv.Perm n)
    (hM : ∀ j, A (M j) j ≠ 0) (hd : σ.Disjoint τ) :
    cactusRelativeTerm A M (σ * τ) = cactusRelativeTerm A M σ * cactusRelativeTerm A M τ := by
  have he : ∀ j, A (M ((σ * τ) j)) j / A (M j) j =
      (A (M (σ j)) j / A (M j) j) * (A (M (τ j)) j / A (M j) j) := by
    intro j
    rcases hd j with hs | ht
    · rw [hd.commute.eq, Equiv.Perm.mul_apply, hs, div_self (hM j), one_mul]
    · rw [Equiv.Perm.mul_apply, ht, div_self (hM j), mul_one]
  simp only [cactusRelativeTerm, map_mul, Units.val_mul, Int.cast_mul, he,
    Finset.prod_mul_distrib]
  ac_rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The subset weight law follows from the actual nonzero entries in the
reference matching and the disjoint-cycle decomposition of any permutation. -/
theorem cactus_matching_term_cycles (A : Matrix n n K) (M σ : Equiv.Perm n)
    (hM : ∀ j, A (M j) j ≠ 0) :
    cactusMatchingTerm A (M * σ) =
      cactusMatchingTerm A M * ∏ τ ∈ σ.cycleFactorsFinset, cactusRelativeTerm A M τ := by
  rw [cactus_matching_term_relative A M σ hM]
  apply congrArg (cactusMatchingTerm A M * ·)
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one => simp [cactusRelativeTerm, hM]
  | base_cycles σ hσ => simp [Equiv.Perm.cycleFactorsFinset_eq_singleton_self_iff.mpr hσ]
  | induction_disjoint σ τ hd _ hσ hτ =>
    rw [cactus_relative_term_of_disjoint A M σ τ hM hd, hσ, hτ, hd.cycleFactorsFinset_mul_eq_union,
      Finset.prod_union hd.disjoint_cycleFactorsFinset]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cactus_det_zero_without_matching (A : Matrix n n K)
    (h : ¬ ∃ σ : Equiv.Perm n, ∀ j, A (σ j) j ≠ 0) : A.det = 0 := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hσ : ¬ ∀ j, A (σ j) j ≠ 0 := fun hs => h ⟨σ, hs⟩
  push Not at hσ
  obtain ⟨j, hj⟩ := hσ
  rw [Finset.prod_eq_zero (f := fun k => A (σ k) k) (Finset.mem_univ j) hj, mul_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The actual determinant factors whenever the entry support is a cactus
and a nonzero reference matching exists. The ratio on each cycle is taken
directly from the input matrix. -/
theorem cactus_det_cycle_product (A : Matrix n n K) (E : n → n → Prop)
    (hnz : ∀ j i, E j i ↔ A i j ≠ 0) (hc : BipartiteCyclesEdgeDisjoint E)
    (M : Equiv.Perm n) (hM : ∀ j, E j (M j)) :
    A.det = cactusMatchingTerm A M *
      ∏ τ ∈ supportedMatchingCycles E M, (1 + cactusRelativeTerm A M τ) := by
  classical
  let valid := Finset.univ.filter (SupportedMatchingPerm E M)
  have hM' : ∀ j, A (M j) j ≠ 0 := fun j => (hnz _ _).mp (hM j)
  calc
    A.det = ∑ σ : Equiv.Perm n, cactusMatchingTerm A σ := Matrix.det_apply' A
    _ = ∑ σ, cactusMatchingTerm A (M * σ) :=
      (Equiv.sum_comp (Equiv.mulLeft M) (cactusMatchingTerm A)).symm
    _ = ∑ σ ∈ valid, cactusMatchingTerm A (M * σ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro σ _ hσ
      have hbad : ¬ ∀ j, A (M (σ j)) j ≠ 0 :=
        fun hs => hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (hnz _ _).mpr (hs j)⟩)
      push Not at hbad
      obtain ⟨j, hj⟩ := hbad
      unfold cactusMatchingTerm
      rw [Finset.prod_eq_zero (f := fun k => A ((M * σ) k) k) (Finset.mem_univ j) hj, mul_zero]
    _ = ∑ s ∈ (supportedMatchingCycles E M).powerset, cactusMatchingTerm A M *
          ∏ τ ∈ s, cactusRelativeTerm A M τ := by
      apply Finset.sum_bij (fun σ _ => σ.cycleFactorsFinset)
      · intro σ hσ
        exact Finset.mem_powerset.mpr ((supportedMatching_iff_cycleFactors_subset hM _).mp
          (Finset.mem_filter.mp hσ).2)
      · intro σ _ τ _ he
        exact Equiv.Perm.cycleFactorsFinset_injective he
      · intro s hs
        obtain ⟨σ, ⟨hsup, hfac⟩, _⟩ :=
          existsUnique_matching_for_cycleSubset hM hc s (Finset.mem_powerset.mp hs)
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsup⟩, hfac⟩
      · intro σ _
        exact cactus_matching_term_cycles A M σ hM'
    _ = _ := by rw [← Finset.mul_sum, cactus_subset_expansion]

private theorem cactus_short_matching_sign (A : Matrix n n K) (M : Equiv.Perm n) :
    sign (cactusMatchingTerm (cactusShortMatrix A) M) = sign (cactusMatchingTerm A M) := by
  simp only [cactusMatchingTerm, sign_mul]
  congr 1
  change signHom (∏ i, _) = signHom (∏ i, _)
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => cactusShortEntry_sign _

private theorem cactus_short_relative_sign (A : Matrix n n K) (M τ : Equiv.Perm n) :
    sign (cactusRelativeTerm (cactusShortMatrix A) M τ) = sign (cactusRelativeTerm A M τ) := by
  simp only [cactusRelativeTerm, sign_mul]
  congr 1
  change signHom (∏ i, _) = signHom (∏ i, _)
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (cactusShortEntry_sign _) (cactusShortEntry_sign _)

/-- All new-to-old entry ratios have magnitude one except possibly at one
column, and at that column at least one of the two entries has unit magnitude.
A normalized alternating cycle with at most one non-tree edge has this form. -/
def CactusOneChord (A : Matrix n n K) (M τ : Equiv.Perm n) : Prop :=
  ∃ j, (|A (M (τ j)) j| = 1 ∨ |A (M j) j| = 1) ∧
    ∀ i, i ≠ j → |A (M (τ i)) i| = |A (M i) i|

omit [IsStrictOrderedRing K] in
/-- A geometric alternation with at most one nonunit edge satisfies the
one-column algebraic condition used below. -/
theorem cactus_one_chord_of_flip (A : Matrix n n K) (M τ : Equiv.Perm n)
    (hmove : τ.support.Nonempty)
    (hbad : Set.Subsingleton {e : n × n | e ∈ matchingFlipEdges M τ ∧ |A e.2 e.1| ≠ 1}) :
    CactusOneChord A M τ := by
  classical
  let bad : Set (n × n) := {e | e ∈ matchingFlipEdges M τ ∧ |A e.2 e.1| ≠ 1}
  obtain ⟨j, hj, hrow⟩ : ∃ j ∈ τ.support, ∀ e ∈ bad, e.1 = j := by
    by_cases he : bad.Nonempty
    · obtain ⟨p, hp⟩ := he
      exact ⟨p.1, hp.1.1, fun e he => congrArg Prod.fst (hbad he hp)⟩
    · obtain ⟨j, hj⟩ := hmove
      exact ⟨j, hj, fun e h => (he ⟨e, h⟩).elim⟩
  refine ⟨j, ?_, ?_⟩
  · by_cases ha : |A (M (τ j)) j| = 1
    · exact Or.inl ha
    · right
      by_contra hb
      have he : (j, M (τ j)) = (j, M j) :=
        hbad ⟨⟨hj, Or.inr rfl⟩, ha⟩ ⟨⟨hj, Or.inl rfl⟩, hb⟩
      exact (Equiv.Perm.mem_support.mp hj) (M.injective (congrArg Prod.snd he))
  · intro i hij
    by_cases hi : i ∈ τ.support
    · have hu (k : n) (hk : (i, k) ∈ matchingFlipEdges M τ) : |A k i| = 1 := by
        by_contra h
        exact hij (hrow (i, k) ⟨hk, h⟩)
      rw [hu _ ⟨hi, Or.inr rfl⟩, hu _ ⟨hi, Or.inl rfl⟩]
    · rw [Equiv.Perm.notMem_support.mp hi]

private theorem cactus_relative_abs_at (A : Matrix n n K) (M τ : Equiv.Perm n) (j : n)
    (hM : ∀ i, A (M i) i ≠ 0) (h : ∀ i, i ≠ j → |A (M (τ i)) i| = |A (M i) i|) :
    |cactusRelativeTerm A M τ| = |A (M (τ j)) j| / |A (M j) j| := by
  have hs : |((Equiv.Perm.sign τ : ℤ) : K)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with he | he <;> simp [he]
  rw [cactusRelativeTerm, abs_mul, hs, one_mul, Finset.abs_prod,
    Finset.prod_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hij => ?_), abs_div]
  rw [abs_div, h i hij, div_self (abs_ne_zero.mpr (hM i))]

private theorem cactus_ratio_unit_endpoint {x y : K} (hy : 0 < y) (h : x = 1 ∨ y = 1) :
    cactusRatioRepresentative x / cactusRatioRepresentative y =
      cactusRatioRepresentative (x / y) := by
  have hone : cactusRatioRepresentative (1 : K) = 1 := by simp [cactusRatioRepresentative]
  rcases h with rfl | rfl
  · rw [hone, one_div, one_div, cactusRatioRepresentative_inv hy]
  · rw [hone, div_one, div_one]

theorem cactus_short_cycle_factor_sign (A : Matrix n n K) (M τ : Equiv.Perm n)
    (hM : ∀ i, A (M i) i ≠ 0) (hτ : ∀ i, A (M (τ i)) i ≠ 0)
    (hchord : CactusOneChord A M τ) :
    sign (1 + cactusRelativeTerm (cactusShortMatrix A) M τ) =
      sign (1 + cactusRelativeTerm A M τ) := by
  obtain ⟨j, hpivot, hrest⟩ := hchord
  have ha := cactus_relative_abs_at A M τ j hM hrest
  apply cactus_one_add_of_abs (cactus_short_relative_sign A M τ)
  · apply abs_pos.mp
    rw [ha]
    exact div_pos (abs_pos.mpr (hτ j)) (abs_pos.mpr (hM j))
  · have hM' : ∀ i, cactusShortMatrix A (M i) i ≠ 0 :=
      fun i => cactusShortEntry_ne_zero.mpr (hM i)
    have hrest' (i : n) (hi : i ≠ j) :
        |cactusShortMatrix A (M (τ i)) i| = |cactusShortMatrix A (M i) i| := by
      change |cactusShortEntry _| = |cactusShortEntry _|
      rw [cactusShortEntry_abs (hτ i), cactusShortEntry_abs (hM i), hrest i hi]
    rw [cactus_relative_abs_at (cactusShortMatrix A) M τ j hM' hrest', ha]
    change |cactusShortEntry _| / |cactusShortEntry _| = _
    rw [cactusShortEntry_abs (hτ j), cactusShortEntry_abs (hM j)]
    exact cactus_ratio_unit_endpoint (abs_pos.mpr (hM j)) hpivot

/-- The entrywise three-value compression preserves a square determinant,
including cancellation to zero and the absence of any supported matching. -/
theorem cactus_short_det_sign (A : Matrix n n K) (E : n → n → Prop)
    (hnz : ∀ j i, E j i ↔ A i j ≠ 0) (hc : BipartiteCyclesEdgeDisjoint E)
    (hchord : ∀ (M : Equiv.Perm n), (∀ j, E j (M j)) →
      ∀ τ ∈ supportedMatchingCycles E M, CactusOneChord A M τ) :
    sign (cactusShortMatrix A).det = sign A.det := by
  classical
  have hshort (j i : n) : E j i ↔ cactusShortMatrix A i j ≠ 0 :=
    (hnz j i).trans cactusShortEntry_ne_zero.symm
  by_cases h : ∃ M : Equiv.Perm n, ∀ j, E j (M j)
  · obtain ⟨M, hM⟩ := h
    rw [cactus_det_cycle_product (cactusShortMatrix A) E hshort hc M hM,
      cactus_det_cycle_product A E hnz hc M hM, sign_mul, sign_mul, cactus_short_matching_sign]
    congr 1
    change signHom (∏ i ∈ _, _) = signHom (∏ i ∈ _, _)
    rw [map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro τ hτ
    exact cactus_short_cycle_factor_sign A M τ (fun i => (hnz _ _).mp (hM i))
      (fun i => (hnz _ _).mp ((mem_supportedMatchingCycles.mp hτ).2 i)) (hchord M hM τ hτ)
  · rw [cactus_det_zero_without_matching A (fun ⟨M, hs⟩ => h ⟨M, fun j => (hnz _ _).mpr (hs j)⟩),
      cactus_det_zero_without_matching (cactusShortMatrix A)
        (fun ⟨M, hs⟩ => h ⟨M, fun j => (hshort _ _).mpr (hs j)⟩)]

end Flips

universe u v

/-- The result of normalizing a spanning forest of a cactus: in each simple
cycle at most one of the supported entries can have nonunit magnitude. -/
def CactusUnitCycles {r c : Type*} (A : Matrix r c K) : Prop :=
  ∀ C : Set (c × r), IsBipartiteCycleEdges (fun j i => A i j ≠ 0) C →
    Set.Subsingleton {e : c × r | e ∈ C ∧ |A e.2 e.1| ≠ 1}

omit [IsStrictOrderedRing K] in
/-- Forest entries have unit magnitude. Each remaining edge and its forest
path give a fundamental cycle whose other edges are in the forest. The
edge-cactus condition makes that cycle unique. -/
theorem cactus_unit_cycles_of_forest {r c : Type*} (A : Matrix r c K)
    (hc : BipartiteCyclesEdgeDisjoint (fun j i => A i j ≠ 0))
    (forest : Set (c × r)) (hunit : ∀ e ∈ forest, |A e.2 e.1| = 1)
    (hfund : ∀ e : c × r, A e.2 e.1 ≠ 0 → e ∉ forest →
      ∃ D, IsBipartiteCycleEdges (fun j i => A i j ≠ 0) D ∧ e ∈ D ∧
        ∀ f ∈ D, f ≠ e → f ∈ forest) :
    CactusUnitCycles A := by
  intro C hC e he f hf
  by_contra hef
  have hsup : ∀ a ∈ C, A a.2 a.1 ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := hC
    exact h
  obtain ⟨D, hD, hed, hother⟩ := hfund e (hsup _ he.1) (fun h => he.2 (hunit e h))
  have hcd : C = D := by
    by_contra hne
    exact Set.disjoint_left.mp (hc C hC D hD hne) he.1 hed
  exact hf.2 (hunit f (hother f (hcd ▸ hf.1) (Ne.symm hef)))

omit [IsStrictOrderedRing K] in
theorem cactus_unit_cycles_submatrix {r : Type v} {c n : Type u} (A : Matrix r c K)
    (hu : CactusUnitCycles A) (ρ : n ↪ r) (κ : n ↪ c) :
    CactusUnitCycles (A.submatrix ρ κ) := by
  intro C hC
  have h := hu _ (bipartiteCycleEdges_map (E := fun j i => A i j ≠ 0) κ ρ hC)
  intro x hx y hy
  apply κ.injective.prodMap ρ.injective
  exact h ⟨⟨x, hx.1, rfl⟩, hx.2⟩ ⟨⟨y, hy.1, rfl⟩, hy.2⟩

/-- All square minors of a normalized rectangular edge-cactus have the same
signs after shortening, including minors of size zero and singular minors. -/
theorem cactus_short_minor_sign {r : Type v} {c n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix r c K) (hc : BipartiteCyclesEdgeDisjoint (fun j i => A i j ≠ 0))
    (hu : CactusUnitCycles A) (ρ : n ↪ r) (κ : n ↪ c) :
    sign ((cactusShortMatrix A).submatrix ρ κ).det = sign (A.submatrix ρ κ).det := by
  change sign (cactusShortMatrix (A.submatrix ρ κ)).det = _
  apply cactus_short_det_sign (A.submatrix ρ κ) (fun j i => A (ρ i) (κ j) ≠ 0)
    (fun _ _ => Iff.rfl) (bipartiteCyclesEdgeDisjoint_submatrix hc κ ρ)
  intro M hM τ hτ
  exact cactus_one_chord_of_flip _ M τ (mem_supportedMatchingCycles.mp hτ).1.nonempty_support
    (cactus_unit_cycles_submatrix A hu ρ κ _ (supportedCycle_flipEdges hM hτ))

/-- Positive row and column scalings used to make forest entries unit. -/
def cactusDiagonalScale {r c : Type*} (A : Matrix r c K) (d : r → K) (e : c → K) : Matrix r c K :=
  fun i j => d i * (e j * A i j)

theorem cactus_scaled_minor_sign {r c n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix r c K) (d : r → K) (e : c → K) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (ρ : n ↪ r) (κ : n ↪ c) :
    sign ((cactusDiagonalScale A d e).submatrix ρ κ).det = sign (A.submatrix ρ κ).det := by
  let T : Matrix n n K := Matrix.of (fun i j => e (κ j) * (A.submatrix ρ κ) i j)
  change sign (Matrix.of (fun i j => d (ρ i) * T i j)).det = _
  rw [Matrix.det_mul_column, sign_mul,
    sign_pos (Finset.prod_pos (fun i _ => hd (ρ i))), one_mul]
  change sign (Matrix.of (fun i j => e (κ j) * (A.submatrix ρ κ) i j)).det = _
  rw [Matrix.det_mul_row, sign_mul,
    sign_pos (Finset.prod_pos (fun j _ => he (κ j))), one_mul]

end LPBounds
