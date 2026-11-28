import LPBounds.FundedCharge24
import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

namespace Stage33Audit

private def floorAt (lo a x U w : ℤ) (allowed : Bool) : ℤ :=
  max lo (if allowed then min a (U + x - w) else a)

private def topAt (hi b : ℤ) (allowed : Bool) : ℤ :=
  if allowed then hi else min hi b

private def valid (lo hi a b x y U L w p : ℤ) (s t : Bool) : Prop :=
  lo ≤ p ∧ p ≤ hi ∧ L+y ≤ p ∧ p ≤ U+x ∧
    (a ≤ p ∨ (s = true ∧ U+x-w ≤ p)) ∧
    (p ≤ b ∨ (t = true ∧ p ≤ L+y+w))

/-- For fixed bounds on the two anchor displacements, a coordinate window
has a solution exactly when its least admissible price fits the upper bounds. -/
theorem coordinateElimination (lo hi a b x y U L w : ℤ) (s t : Bool) (hw : 0 ≤ w) :
    (∃ p, valid lo hi a b x y U L w p s t) ↔
      floorAt lo a x U w s ≤ min (topAt hi b t) (U+x) ∧
      L+y ≤ min (topAt hi b t) (U+x) ∧
      (t = true → floorAt lo a x U w s ≤ max b (L+y+w)) := by
  constructor
  · rintro ⟨p, hp⟩
    cases s <;> cases t <;> simp_all [valid, floorAt, topAt] <;> omega
  · intro h
    refine ⟨max (floorAt lo a x U w s) (L+y), ?_⟩
    cases s <;> cases t <;> simp_all [valid, floorAt, topAt] <;> omega

/-- All coordinate upper windows impose only one scalar limit on the second
shift. Both minima are attained on a nonempty finite coordinate set. -/
theorem lowerShiftFormula {ι : Type*} (cap x y : ι → ℤ) (c d U L : ℤ)
    (hc : ∀ i, c ≤ cap i-y i) (hd : ∀ i, d ≤ x i-y i)
    (ic id : ι) (ec : c = cap ic-y ic) (ed : d = x id-y id) :
    (∀ i, L+y i ≤ min (cap i) (U+x i)) ↔ L ≤ min c (U+d) := by
  constructor
  · intro h
    have h1 := (le_min_iff.mp (h ic)).1
    have h2 := (le_min_iff.mp (h id)).2
    omega
  · intro h i
    have hi := hc i
    have hj := hd i
    omega

/-- Any feasible lower shift can be increased to the largest permissible
one, even if different coordinates were certified by different votes. -/
theorem replaceLowerShift {ι : Type*}
    (lo hi a b x y : ι → ℤ) (s t : ι → Bool) (U L Lmax w : ℤ) (hw : 0 ≤ w)
    (hle : L ≤ Lmax)
    (hmax : ∀ i, Lmax+y i ≤ min (topAt (hi i) (b i) (t i)) (U+x i))
    (h : ∀ i, ∃ p, valid (lo i) (hi i) (a i) (b i) (x i) (y i) U L w p (s i) (t i)) :
    ∀ i, ∃ p, valid (lo i) (hi i) (a i) (b i) (x i) (y i) U Lmax w p (s i) (t i) := by
  intro i
  apply (coordinateElimination _ _ _ _ _ _ _ _ _ _ _ hw).mpr
  obtain ⟨hf, _, ht⟩ := (coordinateElimination _ _ _ _ _ _ _ _ _ _ _ hw).mp (h i)
  refine ⟨hf, hmax i, fun hpos => ?_⟩
  exact (ht hpos).trans (max_le_max_left _ (by omega))

/-- The ordinary vote and the calibrated gap each certify that a settled
child pays for this coordinate. Their union gives the lesser threshold. -/
theorem gapOrVote (a hp hx hs g M Mchild : ℤ)
    (hgap : a-hx ≤ M-g) (hcorrect : Mchild = M-1) (hslot : a-hs ≤ Mchild)
    (hprice : min hs (hx+1-g) ≤ hp) : a-hp ≤ Mchild := by omega

/-- An order-statistic conflict persists for every pair in the Cartesian
product of the two upper tails, including ties. -/
theorem conflictProduct {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (pos neg : ι → ℤ) (a b : ℤ) (s : ℕ)
    (ha : ∀ i ∈ A, a ≤ pos i) (hb : ∀ j ∈ B, b ≤ neg j)
    (hbad : 0 < a+b) (hA : s ≤ A.card) (hB : s ≤ B.card) :
    s^2 ≤ ((A ×ˢ B).filter (fun k => 0 < pos k.1 + neg k.2)).card := by
  have he : (A ×ˢ B).filter (fun k => 0 < pos k.1 + neg k.2) = A ×ˢ B := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    linarith [ha p.1 h1, hb p.2 h2]
  rw [he, Finset.card_product, pow_two]
  exact Nat.mul_le_mul hA hB

/-- A multiplicative path budget can count an entire block even when an
individual layer or a path has many full nodes. -/
theorem leafProductBound {ι : Type*} (leaves : Finset ι) (W : ι → ℝ) (cap : ℝ)
    (hc : 0 < cap) (hW : ∀ i ∈ leaves, 0 < W i ∧ W i ≤ cap)
    (hk : ∑ i ∈ leaves, 1 / W i = 1) : (leaves.card : ℝ) ≤ cap := by
  have hsum : ∑ _i ∈ leaves, 1/cap ≤ ∑ i ∈ leaves, 1/W i :=
    Finset.sum_le_sum (fun i hi => one_div_le_one_div_of_le (hW i hi).1 (hW i hi).2)
  rw [hk, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [← div_eq_mul_one_div, div_le_iff₀ hc, one_mul] at hsum
  exact hsum

/-- Uniform child choice preserves mass at an internal node. Iteration yields
the sum of reciprocal products used to count the leaves. -/
theorem splitChildMass (cash : ℝ) (t : ℕ) (ht : 0 < t) :
    ∑ _i : Fin t, cash/(t:ℝ) = cash := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  field_simp

/-- A uniform leaf has expected log path product at least log of the leaf
count: apply log x ≤ x−1 to x = L/W, and sum using child mass conservation. -/
theorem leafAverageLog {ι : Type*} (leaves : Finset ι) (W : ι → ℝ)
    (hn : 0 < leaves.card) (hw : ∀ i ∈ leaves, 0 < W i)
    (hk : ∑ i ∈ leaves, (1:ℝ) / W i = 1) :
    (leaves.card : ℝ)*Real.log (leaves.card : ℝ) ≤ ∑ i ∈ leaves, Real.log (W i) := by
  let n : ℝ := leaves.card
  have hp : 0 < n := by change (0 : ℝ) < (leaves.card : ℝ); exact_mod_cast hn
  have hsum : ∑ i ∈ leaves, (Real.log n - Real.log (W i)) ≤
      ∑ i ∈ leaves, (n*(1/W i)-1) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.log_div hp.ne' (hw i hi).ne', ← div_eq_mul_one_div]
    exact Real.log_le_sub_one_of_pos (div_pos hp (hw i hi))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hk,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  dsimp [n] at hsum
  linarith

/-- Fast incidences are counted with their descendant leaf multiplicity. -/
theorem leafDiscount (L D H logm logr : ℝ) (h : logm ≤ logr) (hn : 4*(L*D) ≤ 7*H) :
    H*logm + (L*D-H)*logr ≤ L*D*(3*logr+4*logm)/7 := by
  have he := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h)
  nlinarith

/-- A restricted hypothesis sees every wrong-labelled retained coordinate
strictly below some correct retained coordinate by the required margin. -/
theorem restrictedVisibility {ι : Type*} (T : Finset ι) (v : ι → ℤ)
    (good : ι → Prop) (w : ℤ)
    (h : ∀ i ∈ T, ¬ good i → ∃ j ∈ T, good j ∧ v i+w < v j) :
    ∀ i ∈ T, (∀ j ∈ T, v j ≤ v i+w) → good i := by
  intro i hi hb
  by_contra hn
  obtain ⟨j,hj,_,hgt⟩ := h i hi hn
  exact (not_lt_of_ge (hb j hj)) hgt

/-- A positive coordinate maximizing a nonempty restricted set must receive
its side. It can then witness every wrong label in the same restricted set. -/
theorem restrictWitnessNecessary {ι : Type*} (T : Finset ι) (v : ι → ℤ)
    (good : ι → Prop) (w : ℤ) (hw : 0 ≤ w)
    (h : ∀ i ∈ T, (∀ j ∈ T, v j ≤ v i+w) → good i)
    (j : ι) (hj : j ∈ T) (hm : ∀ t ∈ T, v t ≤ v j) :
    good j ∧ ∀ i ∈ T, ¬ good i → v i+w < v j := by
  constructor
  · exact h j hj (fun t ht => by linarith [hm t ht])
  · intro i hi hbad
    by_contra! hle
    exact hbad (h i hi (fun t ht => (hm t ht).trans hle))

/-- Greedy rounding of a fractional witness cover removes at least a
1/tau share of the rows: sum the incidence inequalities in either order. -/
theorem fractionalCoverStep {ι κ : Type*} (T : Finset ι) (R : Finset κ)
    (weight : ι → ℝ) (covers : κ → ι → ℝ) (τ best : ℝ)
    (hpos : ∀ i ∈ T, 0 ≤ weight i) (ht : ∑ i ∈ T, weight i = τ)
    (hr : ∀ j ∈ R, 1 ≤ ∑ i ∈ T, weight i * covers j i)
    (hb : ∀ i ∈ T, ∑ j ∈ R, covers j i ≤ best) : (R.card : ℝ) ≤ τ*best := by
  calc
    (R.card : ℝ) = ∑ _j ∈ R, (1:ℝ) := by simp
    _ ≤ ∑ j ∈ R, ∑ i ∈ T, weight i * covers j i := Finset.sum_le_sum hr
    _ = ∑ i ∈ T, weight i * ∑ j ∈ R, covers j i := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ T, weight i * best :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hb i hi) (hpos i hi))
    _ = τ*best := by rw [← Finset.sum_mul, ht]

/-- A raw positive product strictly below one on a closed cycle excludes
every putative positive witness that the same product would preserve. -/
theorem productCycleExclusion (x k : ℝ) (hp : 0 < x) (hk : k < 1) : ¬ (x ≤ k*x) := by
  have h := mul_lt_mul_of_pos_right hk hp
  linarith

/-- The sign-fixed price outside the live set puts its residual below every
remaining residual with positive demand in the prescribed live price box. -/
theorem parkedResidual (R B old live p : ℤ) (ho : old ≤ R) (hp : p ≤ B) (hl : 1 ≤ live) :
    old-(R+B+2) < live-p := by omega

theorem fourSeventhsClock :
    let a : ℚ := 28.08094
    let b : ℚ := 29.49065
    let q : ℚ := 28.080940001
    let p : ℚ := 27.128741931
    let f : ℚ := 1/10^6
    q/a > 1 ∧ p/a+1/b > 1 ∧ 6+q+7+f = 41.080941001 ∧
      6+p+8+f = 41.128742931 ∧ 6+p+1+7+f = 41.128742931 := by norm_num

theorem deadlineNumbers :
    (26239-19680 : ℕ)^2 = 43020481 ∧ (10712-8035 : ℕ)^2 = 7166329 ∧
    (81/4 : ℚ) < 23 ∧ (89/4 : ℚ) < 41.080941001 := by norm_num

theorem unchangedGeneralClocks :
    let a : ℚ := 29.17301
    let b : ℚ := 30.74808
    let q : ℚ := 29.173010001
    let p : ℚ := 28.224234988
    let fee : ℚ := 1/10^6
    q/a > 1 ∧ p/a+1/b > 1 ∧ 4+q = 33.173010001 ∧ 4+p+1 = 33.224234988 ∧
    max (89/4) (6+q+7+fee) = 42.173011001 ∧
    max (89/4) (max (6+p+8+fee) (6+p+1+7+fee)) = 42.224235988 := by norm_num

theorem shortWitnessClocks :
    let a : ℚ := 29.17301
    let b : ℚ := 30.74808
    let f : ℚ := 1/10^6
    28.006089601/a > 24/25 ∧ 27.057314588/a+1/b > 24/25 ∧
    13+28.006089601+f = 41.006090601 ∧ 14+27.057314588+f = 41.057315588 ∧
    14.586505001/a > 1/2 ∧ 13.637729988/a+1/b > 1/2 ∧
    13+14.586505001+f = 27.586506001 ∧ 14+13.637729988+f = 27.637730988 := by norm_num

#print axioms coordinateElimination
#print axioms lowerShiftFormula
#print axioms replaceLowerShift
#print axioms gapOrVote
#print axioms conflictProduct
#print axioms leafProductBound
#print axioms splitChildMass
#print axioms leafAverageLog
#print axioms leafDiscount
#print axioms restrictedVisibility
#print axioms restrictWitnessNecessary
#print axioms fractionalCoverStep
#print axioms productCycleExclusion
#print axioms parkedResidual
#print axioms fourSeventhsClock
#print axioms deadlineNumbers
#print axioms unchangedGeneralClocks
#print axioms shortWitnessClocks

end Stage33Audit
