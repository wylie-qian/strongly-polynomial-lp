import LPBounds.JointSurvivors
import LPBounds.CalibrationPrecision
import LPBounds.StablePivot
import Mathlib.Tactic.NormNum

namespace LPBounds

private theorem agrees_of_strict_loser {ι : Type*} (r : SurvivorMenu ι)
    (a : ι → ℤ) (good : Set ι) (loser winner : ι) (hw : winner ∈ r.slots)
    (h : r.bid loser + a loser < r.bid winner + a winner)
    (rest : ∀ i ∈ r.slots, i ≠ loser → i ∈ good) : survivorAgrees r a good := by
  intro i hi hpeak
  apply rest i hi
  intro eq
  subst i
  have le := Finset.le_sup' (fun j => r.bid j + a j) hw
  change r.bid winner + a winner ≤ survivorPeak r a at le
  omega

/-- Opposite rows with the same hidden price difference can jointly
    survive one reply at every missed difference. Private slots receive
    their own side's sign, so the reply is common to all such row pairs. -/
theorem survivor_matching_difference {ι : Type*} (r s : SurvivorMenu ι)
    (t v : ι) (priv : Set ι) (p : ι → ℤ) (d : ℤ)
    (hrt : t ∈ r.slots) (hrv : v ∈ r.slots)
    (hst : t ∈ s.slots) (hsv : v ∈ s.slots)
    (hr : r.bid v - r.bid t = d) (hs : s.bid v - s.bid t = -d)
    (ar : ∀ i ∈ r.slots, i ≠ t → i ≠ v → i ∈ priv)
    (as_ : ∀ i ∈ s.slots, i ≠ t → i ≠ v → i ∉ priv)
    (miss : p v - p t ≠ d) :
    let good : Set ι := { i | (i ≠ t ∧ i ≠ v ∧ i ∈ priv) ∨
      (p v - p t < d ∧ i = v) ∨ (d < p v - p t ∧ i = t) }
    survivorAgrees r (-p) good ∧ survivorAgrees s p goodᶜ := by
  dsimp only
  rcases lt_or_gt_of_ne miss with left | right
  · constructor
    · apply agrees_of_strict_loser r (-p) _ t v hrv
      · simp only [Pi.neg_apply]; omega
      · intro i hi ht
        by_cases hv : i = v
        · exact Or.inr (Or.inl ⟨left, hv⟩)
        · exact Or.inl ⟨ht, hv, ar i hi ht hv⟩
    · apply agrees_of_strict_loser s p _ v t hst
      · omega
      · intro i hi hv h
        rcases h with ⟨ht, _, hp⟩ | ⟨_, he⟩ | ⟨contra, _⟩
        · exact as_ i hi ht hv hp
        · exact hv he
        · omega
  · constructor
    · apply agrees_of_strict_loser r (-p) _ v t hrt
      · simp only [Pi.neg_apply]; omega
      · intro i hi hv
        by_cases ht : i = t
        · exact Or.inr (Or.inr ⟨right, ht⟩)
        · exact Or.inl ⟨ht, hv, ar i hi ht hv⟩
    · apply agrees_of_strict_loser s p _ t v hsv
      · omega
      · intro i hi ht h
        rcases h with ⟨_, hv, hp⟩ | ⟨contra, _⟩ | ⟨_, he⟩
        · exact as_ i hi ht hv hp
        · omega
        · exact ht he

/-- An empirical single-anchor balance with uniform error at most 1/8 on
    each surviving fraction still certifies a strict contraction. -/
theorem survivor_empirical_product {x y xSample ySample : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsl : x ≤ xSample + 1/8)
    (hsr : y ≤ ySample + 1/8) (hbal : xSample + ySample ≤ 1) :
    x * y ≤ 25/64 := by
  have hsum : x + y ≤ 5/4 := by linarith
  nlinarith [sq_nonneg (x - y), mul_nonneg (sub_nonneg.mpr hsum)
      (show 0 ≤ 5/4 + (x+y) by linarith)]

/-- The joint sample uses whole opposing pairs. Uniform error in this one
    event suffices for all targets together. -/
theorem jointSurvivor_empirical_cut {actual sample : ℚ}
    (hs : sample ≤ 1/2) (herr : actual ≤ sample + 1/8) :
    actual ≤ 5/8 := by linarith

/-- The shared-restart ledger once powers of logarithms are suppressed.
    The four separate cost bounds are hypotheses about an implementation. -/
theorem survivor_cost_ledger {n q setup w price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq * n^9) (hs : setup ≤ cs * n^28)
    (hw : price ≤ cw * n^w) (hc : calibration ≤ cc * n^23) :
    setup + q * (price + calibration) ≤
      (cs + cq * cw + cq * cc) * n^(max 32 (9 + w)) := by
  have h28 : n^28 ≤ n^(max 32 (9+w)) :=
    Nat.pow_le_pow_right hn (le_trans (by decide : 28 ≤ 32) (le_max_left ..))
  have h32 : n^32 ≤ n^(max 32 (9+w)) := Nat.pow_le_pow_right hn (le_max_left ..)
  have h9w : n^(9+w) ≤ n^(max 32 (9+w)) := Nat.pow_le_pow_right hn (le_max_right ..)
  calc
    _ ≤ cs * n^28 + (cq * n^9) * (cw * n^w + cc * n^23) :=
      Nat.add_le_add hs (Nat.mul_le_mul hq (Nat.add_le_add hw hc))
    _ = cs * n^28 + (cq*cw) * n^(9+w) + (cq*cc) * n^32 := by
      rw [pow_add]
      ring
    _ ≤ cs * n^(max 32 (9+w)) + (cq*cw) * n^(max 32 (9+w)) +
          (cq*cc) * n^(max 32 (9+w)) := by gcongr
    _ = _ := by ring

end LPBounds
