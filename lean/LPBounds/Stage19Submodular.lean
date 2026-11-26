import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
# Verified bases for a generic submodular directional certificate

The ground set is the finite interval `range n`. An arbitrary permutation
of that interval models the decreasing-coordinate order of a greedy
oracle call. The greedy modular lower bound is proved from submodularity,
not assumed. Its convex combinations and the sum of their negative
coordinates give independently checkable lower certificates.

The projected-subgradient regret estimate is not asserted here as an
implemented runtime theorem. The final certificate-or-descent lemma states
its numerical gap premise explicitly.
-/

namespace LPBounds

open scoped BigOperators
noncomputable section

def stage19Submodular (f : Finset ℕ → ℝ) : Prop :=
  ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t

def stage19Greedy (f : Finset ℕ → ℝ) (i : ℕ) : ℝ :=
  f (Finset.range (i + 1)) - f (Finset.range i)

/-- A base is a modular lower bound that has the same total value. -/
def stage19Base (n : ℕ) (f : Finset ℕ → ℝ) (g : ℕ → ℝ) : Prop :=
  (∑ i ∈ Finset.range n, g i) = f (Finset.range n) ∧
    ∀ s, s ⊆ Finset.range n → (∑ i ∈ s, g i) ≤ f s

/-- The greedy-chain differences telescope exactly. -/
theorem stage19_greedy_total (f : Finset ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, stage19Greedy f i = f (Finset.range n) - f ∅ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, stage19Greedy]
      ring

/-- Diminishing returns along the greedy chain prove the modular bound
for every subset, including subsets splitting any old history class. -/
theorem stage19_greedy_lower (f : Finset ℕ → ℝ) (hsub : stage19Submodular f)
    (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
    ∑ i ∈ s, stage19Greedy f i ≤ f s - f ∅ := by
  induction n generalizing s with
  | zero =>
      have hzero : s = ∅ := by simpa using hs
      simp [hzero]
  | succ n ih =>
      by_cases hn : n ∈ s
      · have he : s.erase n ⊆ Finset.range n := by
          intro i hi
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
          have hir := Finset.mem_range.mp (hs hmem)
          exact Finset.mem_range.mpr (by omega)
        have hu : s ∪ Finset.range n = Finset.range (n + 1) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_range]
          constructor
          · rintro (hi | hi)
            · exact Finset.mem_range.mp (hs hi)
            · omega
          · intro hi
            by_cases hin : i = n
            · subst i
              exact Or.inl hn
            · exact Or.inr (by omega)
        have hi : s ∩ Finset.range n = s.erase n := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_erase]
          constructor
          · rintro ⟨his, hin⟩
            exact ⟨by omega, his⟩
          · rintro ⟨hne, his⟩
            have hir := Finset.mem_range.mp (hs his)
            exact ⟨his, by omega⟩
        have hstep := hsub s (Finset.range n)
        rw [hu, hi] at hstep
        have hprev := ih (s.erase n) he
        rw [← Finset.sum_erase_add _ _ hn, stage19Greedy]
        linarith
      · apply ih s
        intro i hi
        have hir := Finset.mem_range.mp (hs hi)
        have hne : i ≠ n := by intro h; subst i; exact hn hi
        exact Finset.mem_range.mpr (by omega)

/-- The actual greedy differences are valid base vectors. -/
theorem stage19_greedy_base (f : Finset ℕ → ℝ) (hsub : stage19Submodular f)
    (hzero : f ∅ = 0) (n : ℕ) : stage19Base n f (stage19Greedy f) := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [stage19_greedy_total, hzero, sub_zero]
  · simpa [hzero] using stage19_greedy_lower f hsub n s hs

/-- Relabeling by a permutation preserves submodularity. -/
theorem stage19_submodular_relabel (f : Finset ℕ → ℝ) (hsub : stage19Submodular f)
    (order : Equiv.Perm ℕ) : stage19Submodular (fun s => f (s.image order)) := by
  intro s t
  simpa only [Finset.image_union, Finset.image_inter _ _ order.injective] using
    hsub (s.image order) (t.image order)

/-- A base obtained after any permutation of the finite ground set gives
a base in the original coordinate labels after undoing that permutation. -/
theorem stage19_base_relabel (n : ℕ) (f : Finset ℕ → ℝ) (g : ℕ → ℝ)
    (order : Equiv.Perm ℕ) (horder : (Finset.range n).image order = Finset.range n)
    (hbase : stage19Base n (fun s => f (s.image order)) g) :
    stage19Base n f (fun i => g (order.symm i)) := by
  have hinverse : (Finset.range n).image order.symm = Finset.range n := by
    calc
      _ = ((Finset.range n).image order).image order.symm := by rw [horder]
      _ = _ := by simp [Finset.image_image]
  have hsum (s : Finset ℕ) :
      ∑ i ∈ s.image order.symm, g i = ∑ i ∈ s, g (order.symm i) := by
    apply Finset.sum_image
    intro i _ j _ hij
    exact order.symm.injective hij
  refine ⟨?_, ?_⟩
  · rw [← hsum, hinverse, hbase.1]
    exact congrArg f horder
  · intro s hs
    have hsi : s.image order.symm ⊆ Finset.range n := by
      rw [← hinverse]
      exact Finset.image_subset_image hs
    have h := hbase.2 (s.image order.symm) hsi
    rw [hsum] at h
    simpa [Finset.image_image] using h

/-- This packages the actual greedy oracle for an arbitrary sorted order. -/
theorem stage19_ordered_greedy_base (n : ℕ) (f : Finset ℕ → ℝ)
    (hsub : stage19Submodular f) (hzero : f ∅ = 0)
    (order : Equiv.Perm ℕ) (horder : (Finset.range n).image order = Finset.range n) :
    stage19Base n f
      (fun i => stage19Greedy (fun s => f (s.image order)) (order.symm i)) := by
  apply stage19_base_relabel n f _ order horder
  apply stage19_greedy_base _ (stage19_submodular_relabel f hsub order)
  simpa using hzero

/-- Positive mass is bounded by the value of the set of positive
coordinates. This uses the base inequality on that actual set. -/
theorem stage19_base_positive_mass (n : ℕ) (f : Finset ℕ → ℝ) (g : ℕ → ℝ)
    (hbase : stage19Base n f g)
    (hupper : ∀ s, s ⊆ Finset.range n → f s ≤ 1) :
    ∑ i ∈ Finset.range n, max (g i) 0 ≤ 1 := by
  classical
  let positive := (Finset.range n).filter (fun i => 0 < g i)
  have heq : (∑ i ∈ Finset.range n, max (g i) 0) = ∑ i ∈ positive, g i := by
    rw [show positive = (Finset.range n).filter (fun i => 0 < g i) from rfl,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 < g i
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (le_of_not_gt h)]
  rw [heq]
  exact (hbase.2 positive (Finset.filter_subset ..)).trans
    (hupper positive (Finset.filter_subset ..))

/-- Total zero and positive mass at most one give a dimension-free
L1 bound for every valid greedy base. -/
theorem stage19_base_l1 (n : ℕ) (f : Finset ℕ → ℝ) (g : ℕ → ℝ)
    (hbase : stage19Base n f g) (htotal : f (Finset.range n) = 0)
    (hupper : ∀ s, s ⊆ Finset.range n → f s ≤ 1) :
    ∑ i ∈ Finset.range n, |g i| ≤ 2 := by
  have hp := stage19_base_positive_mass n f g hbase hupper
  have heq : (∑ i ∈ Finset.range n, |g i|) =
      2 * (∑ i ∈ Finset.range n, max (g i) 0) - ∑ i ∈ Finset.range n, g i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ g i
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_nonpos (le_of_not_ge h), max_eq_right (le_of_not_ge h)]
      ring
  rw [heq, hbase.1, htotal]
  linarith

/-- The norm bound used in the projected-subgradient analysis is proved
from the concrete base certificate and the normalized set-value range. -/
theorem stage19_base_norm_sq (n : ℕ) (f : Finset ℕ → ℝ) (g : ℕ → ℝ)
    (hbase : stage19Base n f g) (htotal : f (Finset.range n) = 0)
    (hupper : ∀ s, s ⊆ Finset.range n → f s ≤ 1) :
    ∑ i ∈ Finset.range n, (g i) ^ 2 ≤ 4 := by
  have hmass := stage19_base_l1 n f g hbase htotal hupper
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range n, |g i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range n)
    (f := fun i => |g i|) (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at hsq
  nlinarith

/-- A convex combination of verified bases is itself a verified base.
The weights may represent an average of any number of oracle calls. -/
theorem stage19_base_convex {T : Type*} [Fintype T]
    (n : ℕ) (f : Finset ℕ → ℝ) (g : T → ℕ → ℝ) (weight : T → ℝ)
    (hw : ∀ t, 0 ≤ weight t) (hsum : ∑ t, weight t = 1)
    (hb : ∀ t, stage19Base n f (g t)) :
    stage19Base n f (fun i => ∑ t, weight t * g t i) := by
  have exchange (s : Finset ℕ) :
      (∑ i ∈ s, ∑ t, weight t * g t i) = ∑ t, weight t * ∑ i ∈ s, g t i := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · rw [exchange]
    simp only [(hb _).1, ← Finset.sum_mul, hsum, one_mul]
  · intro s hs
    rw [exchange]
    calc
      _ ≤ ∑ t, weight t * f s :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ((hb t).2 s hs) (hw t)
      _ = f s := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The sum of negative coordinates is below every subset sum. -/
theorem stage19_negative_part_lower (n : ℕ) (g : ℕ → ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range n) :
    (∑ i ∈ Finset.range n, min (0 : ℝ) (g i)) ≤ ∑ i ∈ s, g i := by
  classical
  have hfilter : (Finset.range n).filter (fun i => i ∈ s) = s := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, if i ∈ s then g i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact min_le_right _ _
      · exact min_le_left _ _
    _ = _ := by rw [← Finset.sum_filter, hfilter]

/-- The modular certificate covers every direction, regardless of whether
it preserves or splits the current historical coordinate classes. -/
theorem stage19_base_certificate (n : ℕ) (f : Finset ℕ → ℝ) (g : ℕ → ℝ)
    (hbase : stage19Base n f g) (threshold : ℝ)
    (hcert : threshold ≤ ∑ i ∈ Finset.range n, min (0 : ℝ) (g i)) :
    ∀ s, s ⊆ Finset.range n → threshold ≤ f s := by
  intro s hs
  exact (hcert.trans (stage19_negative_part_lower n g s hs)).trans (hbase.2 s hs)

/-- An explicit verified primal-dual gap yields either a uniform `-1/2`
directional certificate or the already evaluated set with value below
`-3/8`. Producing the gap is the separate regret argument. -/
theorem stage19_certificate_or_descent (n : ℕ) (f : Finset ℕ → ℝ) (g : ℕ → ℝ)
    (hbase : stage19Base n f g) (best : Finset ℕ)
    (hgap : f best - (∑ i ∈ Finset.range n, min (0 : ℝ) (g i)) ≤ 1 / 8) :
    (∀ s, s ⊆ Finset.range n → -(1 / 2 : ℝ) ≤ f s) ∨ f best < -(3 / 8 : ℝ) := by
  by_cases hcert : -(1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range n, min (0 : ℝ) (g i)
  · exact Or.inl (stage19_base_certificate n f g hbase _ hcert)
  · right
    push Not at hcert
    linarith

end
end LPBounds
