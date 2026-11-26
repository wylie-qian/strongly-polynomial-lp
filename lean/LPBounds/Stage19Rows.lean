import LPBounds.ChartDecision
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Exact certificates from cached rows and dyadic row normalization

The two-row test concerns original, exact rows. A rounded short row is not
silently accepted as an original-space certificate. Dyadic normalization
is proved under explicit exact-magnitude and exponent-width assumptions;
the calibration engine still has to establish those assumptions and the
absence of truncation on the actual requests.
-/

namespace LPBounds

open scoped BigOperators
noncomputable section

variable {I J : Type*}

def stage19TwoBase (u : I → ℝ) (target : I) (i : I) : ℝ := u i / u target

def stage19TwoDirection (u v : I → ℝ) (target : I) (i : I) : ℝ :=
  v i - v target * stage19TwoBase u target i

/-- The normalized base has target one and the remaining direction has
target zero, including linearly dependent pairs. -/
theorem stage19_two_target (u v : I → ℝ) (target : I) (hu : u target ≠ 0) :
    stage19TwoBase u target target = 1 ∧
      stage19TwoDirection u v target target = 0 := by
  simp [stage19TwoBase, stage19TwoDirection, hu]

/-- Every two-row combination whose target is one has the advertised
single-parameter form. No independence hypothesis is needed. -/
theorem stage19_two_normal_form (u v : I → ℝ) (target : I) (hu : u target ≠ 0)
    (a b : ℝ) (ht : a * u target + b * v target = 1) (i : I) :
    a * u i + b * v i =
      stage19TwoBase u target i + b * stage19TwoDirection u v target i := by
  have ha : a * u target = 1 - b * v target := by linarith
  simp only [stage19TwoDirection, stage19TwoBase]
  calc
    _ = (a * u target) * (u i / u target) + b * v i := by field_simp
    _ = _ := by rw [ha]; ring

/-- Conversely every value of the scalar parameter is an explicit
original-row combination with target one. -/
theorem stage19_two_parameter (u v : I → ℝ) (target : I) (hu : u target ≠ 0)
    (q : ℝ) :
    let a := (1 - q * v target) / u target
    a * u target + q * v target = 1 ∧
      ∀ i, a * u i + q * v i =
        stage19TwoBase u target i + q * stage19TwoDirection u v target i := by
  dsimp only
  have ht : ((1 - q * v target) / u target) * u target + q * v target = 1 := by
    field_simp
    ring
  exact ⟨ht, stage19_two_normal_form u v target hu _ q ht⟩

/-- One coordinate gives an upper bound, a lower bound, or an exact
zero-direction feasibility check. -/
theorem stage19_affine_nonnegative (a b q : ℝ) :
    0 ≤ a + q * b ↔
      (b = 0 → 0 ≤ a) ∧
      (0 < b → -a / b ≤ q) ∧
      (b < 0 → q ≤ -a / b) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro hb
      simpa [hb] using h
    · intro hb
      exact (div_le_iff₀ hb).2 (by linarith)
    · intro hb
      exact (le_div_iff_of_neg hb).2 (by linarith)
  · rintro ⟨hz, hp, hn⟩
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have h := (le_div_iff_of_neg hb).1 (hn hb)
      linarith
    · simpa [hb] using hz hb
    · have h := (div_le_iff₀ hb).1 (hp hb)
      linarith

/-- In a finite collection of affine inequalities, checking all zero
directions and comparing the greatest lower bound with the least upper
bound is complete. Empty upper or lower families are covered explicitly. -/
theorem stage19_interval_feasible [Fintype I] (a b : I → ℝ) :
    (∃ q : ℝ, ∀ i, 0 ≤ a i + q * b i) ↔
      (∀ i, b i = 0 → 0 ≤ a i) ∧
      (∀ i j, 0 < b i → b j < 0 → -a i / b i ≤ -a j / b j) := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨fun i hi => (stage19_affine_nonnegative _ _ _).1 (hq i) |>.1 hi, ?_⟩
    intro i j hi hj
    exact ((stage19_affine_nonnegative _ _ _).1 (hq i)).2.1 hi |>.trans
      (((stage19_affine_nonnegative _ _ _).1 (hq j)).2.2 hj)
  · rintro ⟨hz, hcross⟩
    let lower := Finset.univ.filter (fun i => 0 < b i)
    let upper := Finset.univ.filter (fun i => b i < 0)
    by_cases hl : lower.Nonempty
    · obtain ⟨i, hi, hmax⟩ := lower.exists_max_image (fun j => -a j / b j) hl
      have hip : 0 < b i := (Finset.mem_filter.mp hi).2
      refine ⟨-a i / b i, fun j => (stage19_affine_nonnegative _ _ _).2 ?_⟩
      refine ⟨hz j, ?_, fun hj => hcross i j hip hj⟩
      intro hj
      exact hmax j (by simp [lower, hj])
    · by_cases hu : upper.Nonempty
      · obtain ⟨i, hi, hmin⟩ := upper.exists_min_image (fun j => -a j / b j) hu
        refine ⟨-a i / b i, fun j => (stage19_affine_nonnegative _ _ _).2 ?_⟩
        refine ⟨hz j, ?_, ?_⟩
        · intro hj
          exact False.elim (hl ⟨j, by simp [lower, hj]⟩)
        · intro hj
          exact hmin j (by simp [upper, hj])
      · refine ⟨0, fun j => (stage19_affine_nonnegative _ _ _).2 ?_⟩
        exact ⟨hz j, fun hj => False.elim (hl ⟨j, by simp [lower, hj]⟩),
          fun hj => False.elim (hu ⟨j, by simp [upper, hj]⟩)⟩

/-- The exact interval criterion decides whether the span of the two
cached original rows has a nonnegative vector with target one. -/
theorem stage19_two_row_interval [Fintype I] (u v : I → ℝ) (target : I)
    (hu : u target ≠ 0) :
    (∃ a b : ℝ, a * u target + b * v target = 1 ∧
      ∀ i, 0 ≤ a * u i + b * v i) ↔
    (∀ i, stage19TwoDirection u v target i = 0 →
      0 ≤ stage19TwoBase u target i) ∧
    (∀ i j, 0 < stage19TwoDirection u v target i →
      stage19TwoDirection u v target j < 0 →
      -stage19TwoBase u target i / stage19TwoDirection u v target i ≤
        -stage19TwoBase u target j / stage19TwoDirection u v target j) := by
  rw [← stage19_interval_feasible]
  constructor
  · rintro ⟨a, b, ht, hn⟩
    exact ⟨b, fun i => by rw [← stage19_two_normal_form u v target hu a b ht i]; exact hn i⟩
  · rintro ⟨q, hq⟩
    obtain ⟨ht, hform⟩ := stage19_two_parameter u v target hu q
    exact ⟨(1 - q * v target) / u target, q, ht, fun i => by rw [hform i]; exact hq i⟩

/-- If both target entries vanish, no combination can be a target witness. -/
theorem stage19_two_zero_target (u v : I → ℝ) (target : I)
    (hu : u target = 0) (hv : v target = 0) (a b : ℝ) :
    a * u target + b * v target = 0 := by simp [hu, hv]

/-- Exact row maxima and a width bound locate every nonzero normalized
entry between the truncation threshold and the chosen margin. -/
theorem stage19_rowmax_exponents (ell maximum margin width cutoff : ℤ)
    (hupper : ell ≤ maximum) (hlower : maximum - width ≤ ell)
    (hcut : margin + width ≤ cutoff) :
    -cutoff ≤ ell - maximum - margin ∧ ell - maximum - margin ≤ -margin := by
  omega

theorem stage19_rowmax_dyadic (ell maximum margin width cutoff : ℤ)
    (hupper : ell ≤ maximum) (hlower : maximum - width ≤ ell)
    (hcut : margin + width ≤ cutoff) :
    (2 : ℝ) ^ (-cutoff) ≤ (2 : ℝ) ^ (ell - maximum - margin) ∧
      (2 : ℝ) ^ (ell - maximum - margin) ≤ (2 : ℝ) ^ (-margin) := by
  obtain ⟨lo, hi⟩ := stage19_rowmax_exponents ell maximum margin width cutoff hupper hlower hcut
  exact ⟨zpow_le_zpow_right₀ (by norm_num) lo, zpow_le_zpow_right₀ (by norm_num) hi⟩

/-- The exponent bound is about the exact original entry, under the
explicit equality of its magnitude with the supplied dyadic demand. -/
theorem stage19_rowmax_exact_magnitude (x : ℝ) (ell maximum margin : ℤ)
    (hx : |x| = (2 : ℝ) ^ ell) :
    |x * (2 : ℝ) ^ (-maximum - margin)| = (2 : ℝ) ^ (ell - maximum - margin) := by
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _), hx,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

/-- Margin four gives a tail of magnitude at most 1/16 while retaining
every nonzero entry whenever the row width fits the declared cutoff. -/
theorem stage19_rowmax_margin_four (x : ℝ) (ell maximum width cutoff : ℤ)
    (hx : |x| = (2 : ℝ) ^ ell) (hupper : ell ≤ maximum)
    (hlower : maximum - width ≤ ell) (hcut : 4 + width ≤ cutoff) :
    (2 : ℝ) ^ (-cutoff) ≤ |x * (2 : ℝ) ^ (-maximum - 4)| ∧
      |x * (2 : ℝ) ^ (-maximum - 4)| ≤ 1 / 16 := by
  rw [stage19_rowmax_exact_magnitude x ell maximum 4 hx]
  have h := stage19_rowmax_dyadic ell maximum 4 width cutoff hupper hlower hcut
  norm_num at h ⊢
  exact h

def stage19BasicChart [DecidableEq I] (G : I → J → ℝ) : Matrix I (I ⊕ J) ℝ :=
  fun i col => match col with
    | Sum.inl k => if i = k then 1 else 0
    | Sum.inr j => G i j

def stage19RowmaxScale (maximum : I → ℤ) (margin : ℤ) : I ⊕ J → ℝ
  | Sum.inl i => (2 : ℝ) ^ (maximum i + margin)
  | Sum.inr _ => 1

/-- The claimed normalized table is an actual positive diagonal transform
of `[I | G]`; it is not merely a table with matching signs. -/
theorem stage19_rowmax_chart [DecidableEq I] (G : I → J → ℝ)
    (maximum : I → ℤ) (margin : ℤ) :
    (∀ j, 0 < stage19RowmaxScale (J := J) maximum margin j) ∧
    chartMatches (stage19BasicChart G)
      (stage19BasicChart (fun i j => G i j * (2 : ℝ) ^ (-maximum i - margin)))
      Sum.inl (stage19RowmaxScale maximum margin) := by
  constructor
  · intro j
    cases j <;> simp only [stage19RowmaxScale]
    · positivity
    · norm_num
  · intro i j
    cases j with
    | inl k =>
        simp only [stage19BasicChart, stage19RowmaxScale]
        split_ifs with h
        · subst k
          ring
        · ring
    | inr j =>
        simp only [stage19BasicChart, stage19RowmaxScale, mul_one]
        calc
          _ = G i j * ((2 : ℝ) ^ (maximum i + margin) * 2 ^ (-maximum i - margin)) := by ring
          _ = _ := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp

/-- Once the actual short table equals this exact normalized table, both
nonnegative row-space and orthogonal certificates transfer in both directions. -/
theorem stage19_rowmax_witness_transfer [Fintype I] [Fintype J] [DecidableEq I]
    (G : I → J → ℝ) (maximum : I → ℤ) (margin : ℤ) (pos zero : Set (I ⊕ J)) :
    let A := stage19BasicChart G
    let B := stage19BasicChart (fun i j => G i j * (2 : ℝ) ^ (-maximum i - margin))
    (chartWitness (chartRow A) pos zero ↔ chartWitness (chartRow B) pos zero) ∧
      (chartWitness (chartNull A) pos zero ↔ chartWitness (chartNull B) pos zero) := by
  obtain ⟨hp, hm⟩ := stage19_rowmax_chart G maximum margin
  exact chartDecision_both hp hm pos zero

end
end LPBounds
