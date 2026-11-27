import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Realized child returns attenuate a probe's sensitivity to deeper payrolls. -/

namespace LPBounds
noncomputable section

/-- The log slope of a sum of parked and returned wealth is bounded by the
    largest possible fraction of that sum coming from the child. -/
theorem cash22_child_slope {a lo c U x y : ℝ} (hl : 0 < lo) (ha : lo ≤ a)
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ U) (hyu : y ≤ U) :
    |Real.log (a+c*x) - Real.log (a+c*y)| ≤
      c*U/(lo+c*U) * |Real.log x - Real.log y| := by
  have hap : 0 < a := hl.trans_le ha
  have hu : 0 < U := hx.trans_le hxu
  let f := fun z : ℝ => Real.log (a + c*Real.exp z)
  have hd (z : ℝ) : HasDerivAt f (c*Real.exp z / (a+c*Real.exp z)) z := by
    exact (((Real.hasDerivAt_exp z).const_mul c).const_add a).log (by positivity)
  have hb (z : ℝ) (hz : z ∈ Set.Iic (Real.log U)) :
      ‖deriv f z‖ ≤ c*U/(lo+c*U) := by
    rw [(hd z).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have he : Real.exp z ≤ U := (Real.le_log_iff_exp_le hu).mp hz
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hl.le) hc.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hu.le) hc.le]
  have h := (convex_Iic (Real.log U)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hd z).differentiableAt) hb (Real.log_le_log hy hyu) (Real.log_le_log hx hxu)
  simpa [f, Real.norm_eq_abs, Real.exp_log hx, Real.exp_log hy] using h

/-- Allow both experts' parked payrolls and their realized child gains to differ. -/
theorem cash22_probe_slope {a b lo c U x y : ℝ} (hl : 0 < lo)
    (ha : lo ≤ a) (hb : lo ≤ b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hxu : x ≤ U) (hyu : y ≤ U) :
    |Real.log (a+c*x) - Real.log (b+c*y)| ≤ |Real.log a - Real.log b| +
      c*U/(lo+c*U) * |Real.log x - Real.log y| := by
  have ha' := hl.trans_le ha
  have hb' := hl.trans_le hb
  have hcash := cash22_child_slope (a := c*x) (lo := c*x) (c := 1) (U := max a b)
    (mul_pos hc hx) le_rfl one_pos ha' hb' (le_max_left _ _) (le_max_right _ _)
  have hm : 0 < max a b := ha'.trans_le (le_max_left _ _)
  have hcoef : max a b / (c*x+max a b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [mul_pos hc hx])
  simp only [one_mul, add_comm (c*x) a, add_comm (c*x) b] at hcash
  have hpark : |Real.log (a+c*x) - Real.log (b+c*x)| ≤ |Real.log a - Real.log b| :=
    hcash.trans ((mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans_eq (one_mul _))
  calc
    _ ≤ |Real.log (a+c*x) - Real.log (b+c*x)| + |Real.log (b+c*x) - Real.log (b+c*y)| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add hpark (cash22_child_slope hl hb hc hx hy hxu hyu)

/-- A fixed real trace has sequential probes and funded children. The two
    payroll entries represent a pair of expert demand records. -/
inductive CashTrace22 where
  | unit
  | seq (left right : CashTrace22)
  | probe (a b lo c U : ℝ) (child : CashTrace22)

namespace CashTrace22

def wealth : CashTrace22 → Bool → ℝ
  | .unit, _ => 1
  | .seq l r, side => l.wealth side * r.wealth side
  | .probe a b _ c _ child, side => (if side then a else b) + c * child.wealth side

def valid : CashTrace22 → Prop
  | .unit => True
  | .seq l r => l.valid ∧ r.valid
  | .probe a b lo c U child => 0 < lo ∧ lo ≤ a ∧ lo ≤ b ∧ 0 < c ∧ child.valid ∧
      child.wealth true ≤ U ∧ child.wealth false ≤ U

def budget : CashTrace22 → ℝ
  | .unit => 0
  | .seq l r => l.budget + r.budget
  | .probe a b lo c U child => |Real.log a - Real.log b| + c*U/(lo+c*U) * child.budget

end CashTrace22

/-- Finite-tree sensitivity. Each lower payroll is multiplied by all its
    ancestral child shares, and sequential probes add their log budgets. -/
theorem cash22_realized_tree (t : CashTrace22) (h : t.valid) :
    0 < t.wealth true ∧ 0 < t.wealth false ∧
    |Real.log (t.wealth true) - Real.log (t.wealth false)| ≤ t.budget := by
  induction t with
  | unit => simp [CashTrace22.wealth, CashTrace22.budget]
  | seq l r ihl ihr =>
    obtain ⟨hl, hr⟩ := h
    obtain ⟨hl₁, hl₂, hlb⟩ := ihl hl
    obtain ⟨hr₁, hr₂, hrb⟩ := ihr hr
    refine ⟨mul_pos hl₁ hr₁, mul_pos hl₂ hr₂, ?_⟩
    simp only [CashTrace22.wealth, CashTrace22.budget, Real.log_mul hl₁.ne' hr₁.ne',
      Real.log_mul hl₂.ne' hr₂.ne']
    rw [show Real.log (l.wealth true) + Real.log (r.wealth true) -
      (Real.log (l.wealth false) + Real.log (r.wealth false)) =
      (Real.log (l.wealth true) - Real.log (l.wealth false)) +
      (Real.log (r.wealth true) - Real.log (r.wealth false)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hlb hrb)
  | probe a b lo c U child ih =>
    obtain ⟨hl, ha, hb, hc, hv, hx, hy⟩ := h
    obtain ⟨hp, hq, hbudget⟩ := ih hv
    have hu := hp.trans_le hx
    simp only [CashTrace22.wealth, ite_true, ite_false, Bool.false_eq_true, CashTrace22.budget]
    refine ⟨add_pos (hl.trans_le ha) (mul_pos hc hp), add_pos (hl.trans_le hb) (mul_pos hc hq), ?_⟩
    exact (cash22_probe_slope hl ha hb hc hp hq hx hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbudget (by positivity)))

/-- The one-slot hit criterion is incompatible with positive median growth. -/
theorem cash22_one_slot (δ z : ℝ) (hz : 1 < z) (hδ : 1/2 ≤ δ) :
    z ≤ 1+(z*z-1)*δ := by
  have hz₂ : 0 ≤ z*z-1 := by nlinarith [sq_nonneg (z-1)]
  nlinarith only [sq_nonneg (z-1), mul_nonneg hz₂ (sub_nonneg.mpr hδ)]

/-- For two independent slots, a hit probability exceeding one half forces
    the leaf growth factor below 11/10 for every possible boost. -/
theorem cash22_two_slots (δ z : ℝ) (hz : 1 < z) (hh : 1/2 < 1-(1-δ)^2) :
    10*z < 11*(1+(z*z-1)*δ) := by
  have hδ : (73:ℝ)/250 < δ := by
    by_contra! h
    have hs : (177:ℝ)/250 ≤ 1-δ := by linarith
    have := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 177/250) hs
    nlinarith
  have hz₂ : 0 ≤ z*z-1 := by nlinarith [sq_nonneg (z-1)]
  nlinarith only [sq_nonneg (803*z-1250), mul_nonneg hz₂ (sub_nonneg.mpr hδ.le)]

end
end LPBounds
