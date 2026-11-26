import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Determinant certificates for calibration at a fixed price. The cutoff
only controls a slot relative to the selected maximum of its cofactor row.
The prefix bound allows the compression oracle to restart on the next call.
-/

namespace LPBounds

open scoped BigOperators

/-- If the old column is more than a unit below the proxy row maximum, the
true log improvement is at least `1-3e`, including the truncated branch. -/
theorem stablePivot_top_gain {w trueLog cutoff e : ℝ}
    (he : 0 ≤ e) (hE : 1 ≤ cutoff) (hw : w < -1)
    (near : -cutoff ≤ w → |trueLog - w| ≤ 3 * e)
    (far : w < -cutoff → trueLog ≤ -cutoff + 2 * e) :
    1 - 3 * e ≤ -trueLog := by
  by_cases h : -cutoff ≤ w
  · linarith [(abs_le.mp (near h)).2]
  · linarith [far (lt_of_not_ge h)]

/-- Determinant expansion with a different bound in each column. -/
theorem stablePivot_det_column_bounds {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (bound : Fin r → ℝ) (hb : ∀ i j, |A i j| ≤ bound j) :
    |A.det| ≤ (r.factorial : ℝ) * ∏ j, bound j := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  change abv A.det ≤ _
  calc
    _ = abv (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, A (σ i) i) :=
      congrArg abv (Matrix.det_apply A)
    _ ≤ ∑ σ : Equiv.Perm (Fin r), abv (Equiv.Perm.sign σ • ∏ i, A (σ i) i) :=
      abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin r), ∏ i, abv (A (σ i) i) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ i, bound i := by
      apply Finset.sum_le_sum
      intro σ _
      exact Finset.prod_le_prod₀ (fun i _ => abv.nonneg _) (fun i _ => hb (σ i) i)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- In a Cramer numerator only the right-hand-side column has the factor
`u`. Bounds for the coefficient matrix do not acquire that factor. -/
theorem stablePivot_det_one_rhs {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (t : Fin r) (a u : ℝ)
    (hb : ∀ i j, |A i j| ≤ a * (if j = t then u else 1)) :
    |A.det| ≤ (r.factorial : ℝ) * (a ^ r * u) := by
  have h := stablePivot_det_column_bounds A (fun j => a * (if j = t then u else 1)) hb
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' t (fun _ => u)] at h
  simpa using h

/-- Any selected square submatrix of a greedy-normalized basis with entries
bounded by two has log volume at most `r * log₂(2r)`. -/
theorem stablePivot_relative_log_cap {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : 0 < |A.det|)
    (hb : ∀ i j, |A i j| ≤ 2) :
    Real.logb 2 |A.det| ≤ (r : ℝ) * Real.logb 2 (2 * r) := by
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast r.factorial_le_pow
  have hdet : |A.det| ≤ (2 * (r : ℝ)) ^ r := by
    calc
      _ ≤ (r.factorial : ℝ) * (2 : ℝ) ^ r := by
        simpa using stablePivot_det_column_bounds A (fun _ => 2) hb
      _ ≤ (r : ℝ) ^ r * (2 : ℝ) ^ r := by gcongr
      _ = _ := by rw [mul_pow, mul_comm]
  simpa [Real.logb_pow] using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hA hdet

/-- For each finite prefix only the common lift for that prefix is needed.
The final log volume is in the greedy normalization, so the initial one is
zero. This gives the explicit O(r log r) accepted-swap bound. -/
theorem stablePivot_accepted_prefix {r k : ℕ} (e : ℝ)
    (he : 0 < 1 - 3 * e) (logVol : ℕ → ℝ) (h0 : logVol 0 = 0)
    (step : ∀ j < k, 1 - 3 * e ≤ logVol (j + 1) - logVol j)
    (A : Matrix (Fin r) (Fin r) ℝ) (hA : 0 < |A.det|)
    (hb : ∀ i j, |A i j| ≤ 2) (hk : logVol k = Real.logb 2 |A.det|) :
    (k : ℝ) ≤ ((r : ℝ) * Real.logb 2 (2 * r)) / (1 - 3 * e) := by
  have accumulated : ∀ j ≤ k, (j : ℝ) * (1 - 3 * e) ≤ logVol j := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      intro hj
      have prev := ih (Nat.le_trans (Nat.le_succ j) hj)
      have next := step j hj
      push_cast
      linarith
  apply (le_div_iff₀ he).2
  exact (accumulated k (Nat.le_refl _)).trans (hk ▸ stablePivot_relative_log_cap A hA hb)

/-- In a chart whose two distinguished columns are exact negatives, a
nonnegative true vector has zero at both of them. -/
theorem stablePivot_opposed_slots_zero {ι : Type*} [Fintype ι] (a x : ι → ℝ)
    (ht : 0 ≤ ∑ j, x j * a j) (hu : 0 ≤ ∑ j, x j * (-a j)) :
    (∑ j, x j * a j) = 0 ∧ (∑ j, x j * (-a j)) = 0 := by
  simp only [mul_neg, Finset.sum_neg_distrib] at hu ⊢
  constructor <;> linarith

/-- With n=2m pivot rows a sign-preserving perturbation of size 1/(4n)
in two columns is enough for the all-ones coefficient vector to reach
the label threshold in both columns. -/
theorem stablePivot_rounding_overlap (m : ℕ) (hm : 0 < m) :
    ∃ a : Fin m × Bool → ℝ, ∃ δ : ℝ,
      δ = 1 / (8 * (m : ℝ)) ∧
      (∀ j, (0 < a j ↔ 0 < a j + δ) ∧ (0 < -a j ↔ 0 < -a j + δ)) ∧
      (∑ j, (a j + δ)) = 1/4 ∧ (∑ j, (-a j + δ)) = 1/4 ∧
      (∀ j, |(a j + δ) - a j| = δ ∧ |(-a j + δ) - (-a j)| = δ) := by
  let a : Fin m × Bool → ℝ := fun j => if j.2 then 1/2 else -(1/2)
  let δ : ℝ := 1 / (8 * (m : ℝ))
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδsmall : δ ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))).2
    linarith
  have hsum : (∑ j, a j) = 0 := by simp [a, Fintype.sum_prod_type]
  have htotal : (↑(Fintype.card (Fin m × Bool)) : ℝ) * δ = 1 / 4 := by
    simp [δ, Fintype.card_prod]
    field_simp
    norm_num
  refine ⟨a, δ, rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases b <;> dsimp [a] <;> constructor <;> constructor <;> intro h <;> linarith
  · simpa [Finset.sum_add_distrib, hsum, nsmul_eq_mul] using htotal
  · simpa [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum, nsmul_eq_mul] using htotal
  · intro j
    simp [abs_of_pos hδpos]

end LPBounds
