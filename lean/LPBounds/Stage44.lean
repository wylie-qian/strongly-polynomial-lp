import Mathlib.Tactic

/-! Stage 44. Reweighting the single inside draw, bounds on the
conditional miss, and the two full cost clocks. -/
namespace LPBounds

/-- Redistribution within the count-one bin leaves its total unchanged. -/
theorem bias44_mass (c L x : ℝ) (hx : x < 1) :
    (1-x)*(c-L*x/(1-x)) + x*(c+L) = c := by
  have h : 0 < 1-x := sub_pos.mpr hx
  field_simp
  ring

theorem bias44_density (c L x a : ℝ) (hl : 0 ≤ L) (hx : 0 ≤ x)
    (ha : a < 1) (hxa : x ≤ a) :
    c-L*a/(1-a) ≤ c-L*x/(1-x) ∧ c-L*x/(1-x) ≤ c+L := by
  have dx : 0 < 1-x := by linarith
  have da : 0 < 1-a := by linarith
  constructor
  · apply sub_le_sub_left
    rw [div_le_div_iff₀ dx da]
    nlinarith [mul_le_mul_of_nonneg_left hxa hl]
  · have h : 0 ≤ L*x/(1-x) := by positivity
    linarith

/-- The test has conditional mass r on failures and mass y in the
entire old band. The formula also holds if its excluded part is empty. -/
theorem bias44_hit (c L x r y : ℝ) (hx : x < 1) :
    (c-L*x/(1-x))*((1-x)*r) + (c+L)*(y-(1-x)*r) =
      c*y + L*(y-r) := by
  have h : 0 < 1-x := sub_pos.mpr hx
  field_simp
  ring

theorem bias44_radial (x a r y : ℝ) (hxa : x ≤ a)
    (ha : a < 1) (hr : 0 ≤ r) (hy : (1-x)*r ≤ y) :
    r ≤ y/(1-a) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-a)]
  nlinarith [mul_le_mul_of_nonneg_right hxa hr]

/-- The minimum of a product of two oppositely monotone affine
functions is bounded from below by their smaller endpoint product. -/
theorem bias44_min (a b c d w : ℝ) (hab : a ≤ b) (hdc : d ≤ c)
    (hw : 0 ≤ w) (hu : w ≤ 1) :
    min (a*c) (b*d) ≤ ((1-w)*a+w*b)*((1-w)*c+w*d) := by
  have hp := mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hu))
    (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hdc))
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left (a*c) (b*d)) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (min_le_right (a*c) (b*d)) hw]

/-- Interior maximum in Bernstein coordinates by completing the square. -/
theorem bias44_vertex (a b c w : ℝ) (ha : a < b) (hc : c < b) :
    (1-w)^2*a + 2*w*(1-w)*b + w^2*c ≤ a+(b-a)^2/(2*b-a-c) := by
  have h : 0 < 2*b-a-c := by linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ h]
  nlinarith [sq_nonneg ((2*b-a-c)*w-(b-a))]

theorem bias44_endpoints (a b c w : ℝ) (hb : b ≤ max a c)
    (hw : 0 ≤ w) (hu : w ≤ 1) :
    (1-w)^2*a + 2*w*(1-w)*b + w^2*c ≤ max a c := by
  have h : 0 ≤ 1-w := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left a c) (sq_nonneg (1-w)),
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*w*(1-w)),
    mul_le_mul_of_nonneg_left (le_max_right a c) (sq_nonneg w)]

/-- Adding a further independent affine miss factor preserves the
radial hit inequality. This can be iterated for all seven factors. -/
theorem bias44_product (m f x w : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1)
    (hm : m ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) (hx : x ≤ 1-w+w*m) :
    x*(1-w+w*f) ≤ 1-w+w*(m*f) := by
  have h : 0 ≤ 1-w+w*f := by nlinarith
  have hp := mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hu))
    (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hf'))
  nlinarith [mul_le_mul_of_nonneg_right hx h]

theorem bias44_credit :
    (1 : ℚ) < (27786039188 / 10^9) / (28720096607 / 10^9) +
      1 / (30747677812 / 10^9) := by norm_num

theorem bias44_clocks :
    let q : ℚ := 27786039188 / 10^9
    let slack : ℚ := 1 / 10^6
    let total := fun c : ℚ => max (89/4) (max (6+q+c+slack) (6+q+1+(c-1)+slack))
    6+q+1 = 34786039188/10^9 ∧
    total 7 = 40786040188/10^9 ∧ total 8 = 41786040188/10^9 ∧
    total 7 < 41 ∧ total 8 < 42 := by
  norm_num [max_def]

end LPBounds
