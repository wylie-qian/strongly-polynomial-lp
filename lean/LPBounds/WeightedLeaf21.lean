import Mathlib.Tactic

/-! Exact threshold selection for a leaf whose levels have different boosts.
The list is in increasing order of the prices of one coordinate. A comparison
of rational products implements the comparison of total logarithmic weights. -/

namespace LPBounds

def weightedLeaf21Cross (total acc : ℚ) : List ℚ → ℕ
  | [] => 0
  | w :: ws =>
      if total ≤ (acc * w)^2 then 0
      else (weightedLeaf21Cross total (acc * w) ws) + 1

/-- At the selected price the inclusive prefix and inclusive suffix of
levels each have at least half the logarithmic weight. -/
theorem weightedLeaf21_crossing (ws : List ℚ) (p total : ℚ)
    (hp : 0 < p) (hw : ∀ w ∈ ws, 0 < w)
    (hstart : p^2 < total) (hfinal : total ≤ (p * ws.prod)^2) :
    let k := weightedLeaf21Cross total p ws
    k < ws.length ∧ (p * (ws.take k).prod)^2 < total ∧
      total ≤ (p * (ws.take (k+1)).prod)^2 := by
  induction ws generalizing p with
  | nil => simp at hfinal; linarith
  | cons w ws ih =>
    by_cases h : total ≤ (p * w)^2
    · simpa [weightedLeaf21Cross, h] using And.intro (Nat.zero_lt_succ ws.length)
        (And.intro hstart h)
    · have hpos : 0 < w := hw w (by simp)
      have htail := ih (p*w) (mul_pos hp hpos)
        (fun v hv => hw v (by simp [hv])) (lt_of_not_ge h)
        (by simpa [List.prod_cons, mul_assoc] using hfinal)
      obtain ⟨hidx, hlo, hhi⟩ := htail
      refine ⟨?_, ?_, ?_⟩
      · simpa [weightedLeaf21Cross, h] using hidx
      · simpa [weightedLeaf21Cross, h, List.take_succ_cons, mul_assoc] using hlo
      · simpa [weightedLeaf21Cross, h, List.take_succ_cons, mul_assoc] using hhi

/-- The levels from the first crossing onwards also carry half the weight;
the crossing level may be counted on either side, including at ties. -/
theorem weightedLeaf21_suffix (ws : List ℚ) (k : ℕ)
    (hp : 0 < (ws.take k).prod)
    (hlo : ((ws.take k).prod)^2 ≤ ws.prod) :
    ws.prod ≤ ((ws.drop k).prod)^2 := by
  have hsplit : (ws.take k).prod * (ws.drop k).prod = ws.prod := by
    rw [← List.prod_append, List.take_append_drop]
  have hs : (ws.take k).prod ≤ (ws.drop k).prod := by
    rw [← hsplit, pow_two] at hlo
    exact le_of_mul_le_mul_left hlo hp
  rw [← hsplit, pow_two]
  exact mul_le_mul_of_nonneg_right hs (hp.le.trans hs)

/-- A violating side multiplying by all the boosts in a half-weight
segment must exceed the allowed final mass, after the normalizers. The
squared comparison avoids taking any square root at runtime. -/
theorem weightedLeaf21_mass (initial gain norm total : ℚ)
    (hg : 0 ≤ gain) (hi : 0 < initial) (hn : 0 < norm)
    (hside : total ≤ gain^2) (hdepth : norm^2 < initial^2 * total) :
    1 < initial * gain / norm := by
  apply (lt_div_iff₀ hn).2
  have hm := mul_le_mul_of_nonneg_left hside (sq_nonneg initial)
  rw [one_mul]
  by_contra! h
  have hs := mul_self_le_mul_self (mul_nonneg hi.le hg) h
  nlinarith

/-- Passing the rational quota test pays for the leaf growth along the
actual integer depths. The two input bounds are respectively the
certified tree rate and the rule used to choose each depth. -/
theorem weightedLeaf21_depth {I : Type*} (levels : Finset I)
    (phi branch cap quota : I → ℝ) (depth : I → ℕ) (base : ℝ)
    (hb : 1 < base) (hp : ∀ i ∈ levels, 0 < phi i)
    (hc : ∀ i ∈ levels, 0 < cap i)
    (hr : ∀ i ∈ levels, Real.log (branch i) ≤ cap i * Real.log (phi i))
    (hd : ∀ i ∈ levels, (quota i - 4) * Real.log base ≤
      (depth i : ℝ) * Real.log (branch i))
    (hcredit : 1 < ∑ i ∈ levels, (quota i - 4) / cap i) :
    base < ∏ i ∈ levels, (phi i)^(depth i) := by
  have hi (i : I) (mem : i ∈ levels) :
      ((quota i-4)/cap i)*Real.log base ≤ (depth i : ℝ)*Real.log (phi i) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (hc i mem)).2
    calc
      _ ≤ (depth i : ℝ)*Real.log (branch i) := hd i mem
      _ ≤ (depth i : ℝ)*(cap i*Real.log (phi i)) :=
        mul_le_mul_of_nonneg_left (hr i mem) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hprod : 0 < ∏ i ∈ levels, (phi i)^(depth i) :=
    Finset.prod_pos (fun i h => pow_pos (hp i h) _)
  apply (Real.log_lt_log_iff (by linarith) hprod).1
  rw [Real.log_prod (fun i h => pow_ne_zero _ (hp i h).ne')]
  simp only [Real.log_pow]
  calc
    _ = 1 * Real.log base := by ring
    _ < (∑ i ∈ levels, (quota i-4)/cap i) * Real.log base :=
      mul_lt_mul_of_pos_right hcredit (Real.log_pos hb)
    _ = _ := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum hi

end LPBounds
