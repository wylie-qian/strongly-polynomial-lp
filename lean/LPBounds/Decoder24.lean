import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace LPBounds

open scoped BigOperators

/-- The triangular coordinate bound after dividing out the Gram–Schmidt ratio. -/
theorem decoder24_normalized_envelope (D : ℝ) (y : ℕ → ℝ)
    (step : ∀ k, y k ≤ D + (∑ i ∈ Finset.range k, y i) / 2) :
    ∀ k, y k ≤ D * (3 / 2 : ℝ)^k := by
  have sum_bound (k : ℕ) : D + (∑ i ∈ Finset.range k, y i) / 2 ≤ D * (3 / 2 : ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := step k
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  intro k
  exact (step k).trans (sum_bound k)

/-- Reverse the basis order and weight each coordinate by its orthogonal length. -/
theorem decoder24_projection_envelope (D : ℝ) (x : ℕ → ℝ) (hD : 0 ≤ D)
    (step : ∀ k, x k ≤ D + (∑ i ∈ Finset.range k, (3 / 2 : ℝ)^(k-i) * x i) / 2) :
    ∀ k, x k ≤ D * (9 / 4 : ℝ)^k := by
  let a : ℝ := 3 / 2
  let y (i : ℕ) : ℝ := x i / a^i
  have ha : 0 < a := by norm_num [a]
  have ha1 : 1 ≤ a := by norm_num [a]
  have hpow (k : ℕ) : 0 < a^k := pow_pos ha k
  have hy (k : ℕ) : y k ≤ D + (∑ i ∈ Finset.range k, y i) / 2 := by
    have eq_sum : (∑ i ∈ Finset.range k, a^(k-i) * x i) = a^k * (∑ i ∈ Finset.range k, y i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt (Finset.mem_range.mp hi)
      have hk : a^k = a^(k-i) * a^i := by rw [← pow_add, Nat.sub_add_cancel hik]
      simp only [y]
      rw [hk]
      field_simp [ne_of_gt (hpow i)]
    have hs := step k
    change x k ≤ D + (∑ i ∈ Finset.range k, a^(k-i) * x i) / 2 at hs
    rw [eq_sum] at hs
    have hDk : D ≤ D * a^k := by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ ha1) hD
    change x k / a^k ≤ _
    apply (div_le_iff₀ (hpow k)).2
    nlinarith
  intro k
  have hk := decoder24_normalized_envelope D y hy k
  change x k / a^k ≤ D * a^k at hk
  have hg := (div_le_iff₀ (hpow k)).1 hk
  calc
    x k ≤ D * a^k * a^k := hg
    _ = D * (a*a)^k := by rw [mul_pow]; ring
    _ = D * (9 / 4 : ℝ)^k := by norm_num [a]

/-- Realize the tie rule with mathematical floor, including negative inputs. -/
theorem decoder24_nearest_coordinate (x : ℝ) (k : ℤ) :
    |x - (⌊x + 1/2⌋ : ℤ)| ≤ |x - k| := by
  let n : ℤ := ⌊x + 1/2⌋
  change |x - (n : ℝ)| ≤ |x - (k : ℝ)|
  have lo : (n : ℝ) ≤ x + 1/2 := Int.floor_le _
  have hi : x + 1/2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hhalf : |x - (n : ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_trichotomy k n with hk | rfl | hk
  · have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
    exact hhalf.trans ((le_abs_self (x - (k : ℝ))).trans' (by linarith))
  · exact le_rfl
  · have hk' : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show n + 1 ≤ k by omega)
    exact hhalf.trans ((neg_le_abs (x - (k : ℝ))).trans' (by linarith))

/-- Sum of the factors that occur after weighing by the full basis lengths. -/
theorem decoder24_length_sum (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 / 3 : ℝ)^(j+1)) ≤ 2 := by
  have hsum : (∑ j ∈ Finset.range m, (2 / 3 : ℝ)^(j+1)) = 2 - 2*(2 / 3 : ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hsum]
  have hpos : 0 ≤ (2 / 3 : ℝ)^m := by positivity
  linarith

/-- The original rejection bound pays for independent rounding on a close signed sum. -/
theorem decoder24_signed_sum_fits (m : ℕ) :
    3 * Real.sqrt ((m : ℝ)+9) * (9 / 4 : ℝ)^m < (256*((m : ℝ)+1)) * 4^m := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hs : Real.sqrt ((m : ℝ)+9) ≤ (m : ℝ)+3 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, by nlinarith⟩
  have hp : (9 / 4 : ℝ)^m ≤ 4^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (3 * ((m : ℝ)+3)) * 4^m := by
      exact mul_le_mul (by linarith) hp (by positivity) (by positivity)
    _ < _ := mul_lt_mul_of_pos_right (by linarith) (by positivity)

/-- Center a residue for the odd modulus so both endpoints stay admissible. -/
def decoder24_center (V n : ℤ) : ℤ :=
  let r := n % (2*V+1)
  if r ≤ V then r else r-(2*V+1)

theorem decoder24_center_range (V n : ℤ) (hV : 0 ≤ V) :
    -V ≤ decoder24_center V n ∧ decoder24_center V n ≤ V := by
  have hp : 0 < 2*V+1 := by omega
  have h0 := Int.emod_nonneg n (ne_of_gt hp)
  have ht := Int.emod_lt_of_pos n hp
  unfold decoder24_center
  dsimp only
  split <;> omega

/-- On a bounded graph-lattice coefficient, reducing and centering loses no information. -/
theorem decoder24_center_identity (V n : ℤ)
    (hlo : -V ≤ n) (hhi : n ≤ V) : decoder24_center V n = n := by
  by_cases hn : 0 ≤ n
  · have e : n % (2*V+1) = n := Int.emod_eq_of_lt hn (by omega)
    simp [decoder24_center, e, hhi]
  · have hlt : n + (2*V+1) < 2*V+1 := by omega
    have hge : 0 ≤ n + (2*V+1) := by omega
    have e : n % (2*V+1) = n + (2*V+1) := by
      calc
        _ = (n+(2*V+1)) % (2*V+1) := by rw [Int.add_emod]; simp
        _ = _ := Int.emod_eq_of_lt hge hlt
    have hgt : ¬ n + (2*V+1) ≤ V := by omega
    simp [decoder24_center, e, hgt]

end LPBounds
