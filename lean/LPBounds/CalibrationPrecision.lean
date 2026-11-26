import LPBounds.VisibilityMass

/-! Precision of the paired-slot LP label test after a true basis is
normalized to the identity on its chosen columns. The existence of the
common lift and the method that selects these columns are separate inputs. -/

namespace LPBounds
noncomputable section
open scoped BigOperators

variable {I J : Type*}

/-- The common scale is the true entry of the slot maximizing the proxy.
If a prospective denominator's proxy is at least one half on this scale,
its true magnitude is at least 3/8 and every true quotient is at most 3. -/
theorem calibration_proxy_denominator {a b A B e : ℝ}
    (he : 8 * e ≤ 1 / 8) (ha : 0 ≤ a) (hau : a ≤ 1) (hb : 1 / 2 ≤ b)
    (hA : |A - a| ≤ 8 * e) (hB : |B - b| ≤ 8 * e) :
    3 / 8 ≤ B ∧ |A / B| ≤ 3 := by
  obtain ⟨hAl, hAu⟩ := abs_le.mp hA
  obtain ⟨hBl, _⟩ := abs_le.mp hB
  have hlow : 3 / 8 ≤ B := by linarith
  have hpos : 0 < B := by linarith
  refine ⟨hlow, ?_⟩
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  apply abs_le.mpr
  constructor <;> linarith

/-- Absolute errors in two quantities on a common scale propagate through
their quotient. The signed numerator is allowed to vanish. -/
theorem calibration_ratio_error {a b x y d : ℝ} (hd : d ≤ 1 / 8)
    (hb : 3 / 8 ≤ b) (hr : |a / b| ≤ 3)
    (hx : |x - a| ≤ d) (hy : |y - b| ≤ d) : |x / y - a / b| ≤ 16 * d := by
  have db : 0 ≤ d := (abs_nonneg _).trans hx
  have pb : 0 < b := by linarith
  have yl : 1 / 4 ≤ y := by linarith [(abs_le.mp hy).1]
  have py : 0 < y := by linarith
  have res : |x - a / b * y| ≤ 4 * d := calc
    _ = |(x - a) + (a / b) * (b - y)| := by congr 1; field_simp; ring
    _ ≤ |x - a| + |a / b| * |b - y| := by
      simpa only [abs_mul] using abs_add_le (x - a) (a / b * (b - y))
    _ ≤ d + 3 * d := add_le_add hx (mul_le_mul hr (by rwa [abs_sub_comm]) (abs_nonneg _) (by norm_num))
    _ = _ := by ring
  rw [show x / y - a / b = (x - a / b * y) / y by field_simp, abs_div,
    abs_of_pos py, div_le_iff₀ py]
  nlinarith [mul_le_mul_of_nonneg_right yl db]

/-- With eight extra precision bits, 8e in the lift and e in a rational
approximation allow 144e after division, still within the entry budget. -/
theorem calibration_ratio_budget {η e a b x y : ℝ} (hη : η ≤ 1) (he : 256 * e ≤ η)
    (hb : 3 / 8 ≤ b) (hr : |a / b| ≤ 3) (hx : |x - a| ≤ 9 * e)
    (hy : |y - b| ≤ 9 * e) : |x / y - a / b| ≤ η := by
  have ep : 0 ≤ e := by linarith [(abs_nonneg (x - a))]
  have h := calibration_ratio_error (show 9 * e ≤ 1 / 8 by linarith) hb hr hx hy
  linarith

/-- Combination of the rows of a basis at a single coordinate. -/
def calibrationCombination [Fintype J] (B : J → I → ℝ) (c : J → ℝ) (i : I) : ℝ :=
  ∑ j, c j * B j i

/-- Identity pivot columns are exactly the expansion coefficients,
so every sup-normalized true vector has coefficients in the unit box. -/
theorem calibration_identity_coeffs [Fintype J] [DecidableEq J]
    (B : J → I → ℝ) (pivot : J → I) (c : J → ℝ)
    (hB : ∀ j k, B j (pivot k) = if j = k then 1 else 0)
    (hunit : ∀ i, |calibrationCombination B c i| ≤ 1) :
    ∀ k, |c k| ≤ 1 := by
  intro k
  simpa [calibrationCombination, hB, mul_ite] using hunit (pivot k)

/-- Using the same bounded coefficients in the approximate and true
bases loses at most one entry-error budget per row. -/
theorem calibration_combination_error [Fintype J] (B T : J → I → ℝ) (c : J → ℝ)
    (η : ℝ) (hc : ∀ j, |c j| ≤ 1) (hentry : ∀ j i, |B j i - T j i| ≤ η) (i : I) :
    |calibrationCombination B c i - calibrationCombination T c i| ≤ (Fintype.card J : ℝ) * η := by
  simp only [calibrationCombination, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ j, |c j * (B j i - T j i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, η := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      simpa using mul_le_mul (hc j) (hentry j i) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ = _ := by simp

/-- Polynomial precision in N yields all numerical margins for the original
1/4 positive test and 1/3 visible witness. -/
theorem calibration_label_margins {N η : ℝ} (hN : 1 ≤ N) (hη : 0 ≤ η)
    (hu : η ≤ 1 / (4000000 * N ^ 3)) :
    let ε := 1 / (1000 * N)
    let δ := 2 * N * η
    0 ≤ ε ∧ ε ≤ 1 / 8 ∧ 0 ≤ δ ∧ δ ≤ ε ^ 2 / 2 ∧ δ ≤ ε ∧ δ ≤ 1 / 12 ∧
    5 * N * δ + 2 * N * ε < (1 / 4 : ℝ) ^ 2 / 16 := by
  have pN : 0 < N := by linarith
  let ε : ℝ := 1 / (1000 * N)
  let δ := 2 * N * η
  have pe : 0 < ε := by dsimp [ε]; positivity
  have pd : 0 ≤ δ := by dsimp [δ]; positivity
  have ub : ε ≤ 1 / 1000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have ne : N * ε = 1 / 1000 := by dsimp [ε]; field_simp
  have db : δ ≤ ε ^ 2 / 2 := calc
    _ ≤ 2 * N * (1 / (4000000 * N ^ 3)) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by dsimp [ε]; field_simp; ring
  have de : δ ≤ ε := by nlinarith [mul_nonneg pe.le (show 0 ≤ 1 - ε by linarith)]
  have nd : N * δ ≤ 1 / 2000000 := calc
    _ ≤ N * (2 * N * (1 / (4000000 * N ^ 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) pN.le
    _ = 1 / (2000000 * N) := by field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨pe.le, by linarith, pd, db, de, by linarith, by nlinarith only [nd, ne]⟩

/-- A true nonnegative unit-box witness visible at 1/3 gives an approximate
witness inside the feasibility box that passes the 1/4 label test. -/
theorem calibration_visible_witness (x X : I → ℝ) (t : I) {ε δ : ℝ}
    (htrue : ∀ i, 0 ≤ X i ∧ X i ≤ 1) (herror : ∀ i, |x i - X i| ≤ δ)
    (he : δ ≤ ε) (hd : δ ≤ 1 / 12) (ht : 1 / 3 ≤ X t) :
    (∀ i, -ε ≤ x i ∧ x i ≤ 2) ∧ 1 / 4 ≤ x t := by
  constructor
  · intro i
    obtain ⟨hl, hu⟩ := htrue i
    obtain ⟨hal, hau⟩ := abs_le.mp (herror i)
    constructor <;> linarith
  · linarith [(abs_le.mp (herror t)).1]

private theorem paired_product_error {x y X Y ε δ : ℝ} (he : ε ≤ 1) (hd : δ ≤ 1)
    (hx : -ε ≤ x ∧ x ≤ 2) (hy : -ε ≤ y ∧ y ≤ 2)
    (hX : |x - X| ≤ δ) (hY : |y - Y| ≤ δ) : x * y - X * Y ≤ 5 * δ := by
  have ax : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have ay : |Y| ≤ 3 := by
    apply abs_le.mpr
    obtain ⟨hl, hu⟩ := abs_le.mp hY
    constructor <;> linarith [hy.1, hy.2]
  calc
    _ = (x - X) * Y + x * (y - Y) := by ring
    _ ≤ |(x - X) * Y| + |x * (y - Y)| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ δ * 3 + 2 * δ := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul hX ay (abs_nonneg _) (by linarith [abs_nonneg (x - X)]))
        (mul_le_mul ax hY (abs_nonneg _) (by norm_num))
    _ = _ := by ring

/-- Orthogonality of the true paired coordinates bounds Q on the entire
approximating box, with error 5δ per pair. -/
theorem calibration_box_quadratic [Fintype I] (x y X Y : I → ℝ) {ε δ : ℝ}
    (he : ε ≤ 1) (hd : δ ≤ 1) (hx : ∀ i, -ε ≤ x i ∧ x i ≤ 2)
    (hy : ∀ i, -ε ≤ y i ∧ y i ≤ 2) (hX : ∀ i, |x i - X i| ≤ δ)
    (hY : ∀ i, |y i - Y i| ≤ δ) (horth : ∑ i, X i * Y i = 0) :
    ∑ i, x i * y i ≤ 5 * (Fintype.card I : ℝ) * δ := by
  have es : (∑ i, (x i * y i - X i * Y i)) ≤ ∑ _i : I, 5 * δ :=
    Finset.sum_le_sum fun i _ => paired_product_error he hd (hx i) (hy i) (hX i) (hY i)
  rw [Finset.sum_sub_distrib, horth, sub_zero] at es
  simpa [mul_left_comm, mul_assoc] using es

/-- A single midpoint in the feasibility box rules out two opposite
threshold witnesses. The bounds assume that the candidate midpoint is
compared with its actual vector in the common true scaled space. -/
theorem calibration_label_excludes [Fintype I] [DecidableEq I] (a b A B : I → ℝ) (t : I)
    (N η : ℝ) (hN : 1 ≤ N) (hI : (Fintype.card I : ℝ) ≤ N) (hη : 0 ≤ η)
    (hu : η ≤ 1 / (4000000 * N ^ 3))
    (ha : ∀ i, -(1 / (1000 * N)) ≤ a i ∧ a i ≤ 2)
    (hb : ∀ i, -(1 / (1000 * N)) ≤ b i ∧ b i ≤ 2)
    (hA : ∀ i, |a i - A i| ≤ 2 * N * η) (hB : ∀ i, |b i - B i| ≤ 2 * N * η)
    (horth : ∑ i, A i * B i = 0)
    (hta : (1 / 4 - 1 / (1000 * N)) / 2 ≤ a t)
    (htb : (1 / 4 - 1 / (1000 * N)) / 2 ≤ b t) : False := by
  obtain ⟨ep, eu, dp, _, _, du, gap⟩ := calibration_label_margins hN hη hu
  have hQ := calibration_box_quadratic a b A B (by linarith : 1 / (1000 * N) ≤ 1)
    (by linarith : 2 * N * η ≤ 1) ha hb hA hB horth
  have hbudget : 5 * (Fintype.card I : ℝ) * (2 * N * η) +
      2 * (Fintype.card I : ℝ) * (1 / (1000 * N)) < (1 / 4 : ℝ) ^ 2 / 16 := by
    have h₁ := mul_le_mul_of_nonneg_right hI dp
    have h₂ := mul_le_mul_of_nonneg_right hI ep
    nlinarith only [h₁, h₂, gap]
  exact visibility_midpoint_exclusion a b t (1 / 4) (1 / (1000 * N)) _ (by norm_num)
    ep (by linarith) ha hb hta htb hQ hbudget

private theorem combination_midpoint [Fintype J] (B : J → I → ℝ) (c d : J → ℝ) (i : I) :
    calibrationCombination B (fun j => (c j + d j) / 2) i =
      (calibrationCombination B c i + calibrationCombination B d i) / 2 := by
  simp only [calibrationCombination, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Two feasible coefficient vectors of the approximate basis cannot pass
opposite 1/4 tests at the same coordinate. Orthogonality is required only
of the true basis. All midpoint bounds and the true comparison vector
are constructed from these explicit rows. -/
theorem calibration_label_unique [Fintype I] [DecidableEq I] [Fintype J]
    (Bp Bm Tp Tm : J → I → ℝ) (c d : J → ℝ) (t : I) (N η : ℝ)
    (hN : 1 ≤ N) (hI : (Fintype.card I : ℝ) ≤ N) (hJ : (Fintype.card J : ℝ) ≤ 2 * N)
    (hη : 0 ≤ η) (hu : η ≤ 1 / (4000000 * N ^ 3))
    (hep : ∀ j i, |Bp j i - Tp j i| ≤ η) (hem : ∀ j i, |Bm j i - Tm j i| ≤ η)
    (horth : ∀ z, ∑ i, calibrationCombination Tp z i * calibrationCombination Tm z i = 0)
    (hc : ∀ j, |c j| ≤ 1) (hd : ∀ j, |d j| ≤ 1)
    (hcb : ∀ i, (-(1 / (1000 * N)) ≤ calibrationCombination Bp c i ∧
      calibrationCombination Bp c i ≤ 2) ∧ (-(1 / (1000 * N)) ≤ calibrationCombination Bm c i ∧
      calibrationCombination Bm c i ≤ 2))
    (hdb : ∀ i, (-(1 / (1000 * N)) ≤ calibrationCombination Bp d i ∧
      calibrationCombination Bp d i ≤ 2) ∧ (-(1 / (1000 * N)) ≤ calibrationCombination Bm d i ∧
      calibrationCombination Bm d i ≤ 2))
    (hpt : 1 / 4 ≤ calibrationCombination Bp c t) (hmt : 1 / 4 ≤ calibrationCombination Bm d t) :
    False := by
  let z := fun j => (c j + d j) / 2
  have hz : ∀ j, |z j| ≤ 1 := by
    intro j
    obtain ⟨cl, cu⟩ := abs_le.mp (hc j)
    obtain ⟨dl, du⟩ := abs_le.mp (hd j)
    dsimp only [z]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have err (B T : J → I → ℝ) (h : ∀ j i, |B j i - T j i| ≤ η) (i : I) :
      |calibrationCombination B z i - calibrationCombination T z i| ≤ 2 * N * η :=
    (calibration_combination_error B T z η hz h i).trans (mul_le_mul_of_nonneg_right hJ hη)
  have midbox (B : J → I → ℝ)
      (first : ∀ i, -(1 / (1000 * N)) ≤ calibrationCombination B c i ∧ calibrationCombination B c i ≤ 2)
      (second : ∀ i, -(1 / (1000 * N)) ≤ calibrationCombination B d i ∧ calibrationCombination B d i ≤ 2)
      (i : I) : -(1 / (1000 * N)) ≤ calibrationCombination B z i ∧ calibrationCombination B z i ≤ 2 := by
    rw [show calibrationCombination B z i = _ from combination_midpoint B c d i]
    obtain ⟨xl, xu⟩ := first i
    obtain ⟨yl, yu⟩ := second i
    exact ⟨by linarith, by linarith⟩
  apply calibration_label_excludes (calibrationCombination Bp z) (calibrationCombination Bm z)
    (calibrationCombination Tp z) (calibrationCombination Tm z) t N η hN hI hη hu
    (midbox Bp (fun i => (hcb i).1) (fun i => (hdb i).1))
    (midbox Bm (fun i => (hcb i).2) (fun i => (hdb i).2))
    (err Bp Tp hep) (err Bm Tm hem) (horth z)
  · rw [show calibrationCombination Bp z t = _ from combination_midpoint Bp c d t]
    linarith [(hdb t).1.1]
  · rw [show calibrationCombination Bm z t = _ from combination_midpoint Bm c d t]
    linarith [(hcb t).2.1]

end
end LPBounds
