import LPBounds.PooledMarket24
import LPBounds.Decoder24
import Mathlib.Tactic

namespace Stage27Audit

/-- Equal residues identify the actual integer value of any two short lifts. -/
theorem exactOfShortKernel {n : ℕ} (a : (Fin n → ℤ) →+ ℤ) (P W t : ℤ)
    (kernel : ∀ v : Fin n → ℤ, (∀ i, |v i| ≤ W + W) → P ∣ a v → a v = 0)
    (x y : Fin n → ℤ) (hx : ∀ i, |x i| ≤ W) (hy : ∀ i, |y i| ≤ W)
    (residue : P ∣ a x - t) (truth : a y = t) : a x = t := by
  have short : ∀ i, |(x-y) i| ≤ W + W := by
    intro i
    change |x i - y i| ≤ W + W
    calc
      _ ≤ |x i| + |y i| := abs_sub _ _
      _ ≤ _ := add_le_add (hx i) (hy i)
  have hdiv : P ∣ a (x-y) := by simpa only [map_sub, truth] using residue
  have heq := kernel (x-y) short hdiv
  simpa only [map_sub, truth, sub_eq_zero] using heq

/-- Uniform errors at either end of the shifted CDFs add with their masses. -/
theorem mixtureError {ι : Type*} (s : Finset ι) (approx actual mass : ι → ℝ) (e : ℝ)
    (h : ∀ i ∈ s, |approx i - actual i| ≤ e * mass i) :
    |(∑ i ∈ s, approx i) - ∑ i ∈ s, actual i| ≤ e * ∑ i ∈ s, mass i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

/-- Charging gain discrepancies to the common bands and the deleted capital
preserves the real cash inequality, for ties as well as strict feedback. -/
theorem cashAfterCuts (M P Q gain s eta : ℝ) (hqp : Q ≤ P) (hpm : P ≤ M)
    (he : 0 ≤ eta) (hc : eta * (1+s) ≤ 1)
    (hg : gain ≤ s*M+(P-Q)) : Q + eta*(gain-s*Q) ≤ M := by
  have h : gain-s*Q ≤ (1+s)*(M-Q) := by nlinarith only [hg, hpm]
  have hb := mul_le_mul_of_nonneg_left h he
  have hgap := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (hqp.trans hpm))
  linarith only [hb, (by simpa only [mul_assoc, one_mul] using hgap :
    eta * ((1+s)*(M-Q)) ≤ M-Q)]

private def credit7 (q : ℚ) := q / 30.507768977
private def credit6 : ℚ := 1 / 30.820124789
private def credit5 : ℚ := 1 / 32.774559933
private def credit4 : ℚ := 1 / 38.440100459

theorem mixedSchedule :
    let q : ℚ := 29.517903778
    let t : ℚ := 44.517903778
    1 < credit7 q + credit6 ∧ 5+q = 34.517903778 ∧
    8+8*q/237 ≤ 9 ∧ (7+7/7 : ℚ) ≤ 8 ∧
    2+(4+q)+9 = t ∧ 2+(5+q)+8 = t ∧
    (89/4 : ℚ) ≤ t ∧ (81/4 : ℚ) < 23 ∧ t+1 < 45.794700018 := by
  norm_num [credit7, credit6]

theorem marketBitSchedule :
    let q : ℚ := 27.793422541
    let e : ℚ := 0.000001
    let t : ℚ := 44.793423541
    1 < credit7 q + credit6 + credit5 + credit4 ∧ 7+q = 34.793422541 ∧
    q/223 ≤ 1/8 ∧ (3/3000000 : ℚ) = e ∧
    2+(4+q)+(11+e) = t ∧ 2+(5+q)+(10+e) = t ∧
    2+(6+q)+(9+e) = t ∧ 2+(7+q)+(8+e) = t ∧
    2+(7+q)+8 ≤ t ∧ (89/4 : ℚ) ≤ t ∧ t+1 < 45.794700018 := by
  norm_num [credit7, credit6, credit5, credit4]

#print axioms exactOfShortKernel
#print axioms mixtureError
#print axioms cashAfterCuts
#print axioms mixedSchedule
#print axioms marketBitSchedule

end Stage27Audit
