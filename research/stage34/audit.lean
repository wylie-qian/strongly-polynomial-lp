import LPBounds.FundedCharge24
import Mathlib.Tactic

namespace Stage34Audit

/-- At a near maximum of a signed envelope, a member attaining the value also
sees a near maximum. The statement uses no positivity of the residuals. -/
theorem envelopeNearTop (familyTop unionTop value window : ℤ)
    (hsub : familyTop ≤ unionTop) (hnear : unionTop ≤ value + window) :
    familyTop ≤ value + window := le_trans hsub hnear

/-- Pointwise attainment lets a family of varying supports share the label
guarantee. All inequalities are for the same actual price and epoch. -/
theorem envelopeLabel {I J : Type*} (slot : I) (owner : I → J)
    (top : J → ℤ) (envTop : ℤ) (value : J → I → ℤ) (env : I → ℤ)
    (label : I → Bool) (w : ℤ)
    (hattain : value (owner slot) slot = env slot)
    (hsub : top (owner slot) ≤ envTop)
    (hlabel : top (owner slot) ≤ value (owner slot) slot + w → label slot = true)
    (hnear : envTop ≤ env slot + w) : label slot = true := by
  apply hlabel
  rw [hattain]
  exact envelopeNearTop _ _ _ _ hsub hnear

/-- A successful positive and negative envelope identifies all target signs. -/
theorem signedSupport {I : Type*} (positive : I → Prop) (p : I → ℤ)
    (hpos : ∀ i, positive i → 1 ≤ p i)
    (hneg : ∀ i, ¬positive i → 1 ≤ -p i) :
    ∀ i, positive i ↔ 0 < p i := by
  intro i
  constructor
  · exact fun h => hpos i h
  · intro hi
    by_contra h
    have hh := hneg i h
    omega

/-- Every inversion forces a failure at one signed endpoint. -/
theorem inversionForcesFailure (pos neg a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : pos ≤ neg) : pos < a ∨ -neg < b := by omega

/-- Removing the endpoints edited by a price threshold covers every inversion. -/
theorem editsCover (p q t : ℤ) (x y : Prop)
    (hpos : ¬x → t < p) (hneg : ¬y → q ≤ t) (hbad : p ≤ q) : x ∨ y := by
  by_cases h : x
  · exact Or.inl h
  · right
    by_contra hh
    have hp := hpos h
    have hq := hneg hh
    omega

/-- A cover of the inversions yields an integer cut. Insert a lower sentinel
to include the case that no negative coordinate remains. -/
theorem coverGivesThreshold (P M : Finset ℤ) (base : ℤ)
    (hbase : ∀ p ∈ P, base < p) (hsep : ∀ p ∈ P, ∀ m ∈ M, m < p) :
    ∃ t : ℤ, (∀ p ∈ P, t < p) ∧ (∀ m ∈ M, m ≤ t) := by
  let U := insert base M
  have hne : U.Nonempty := ⟨base, Finset.mem_insert_self _ _⟩
  refine ⟨U.max' hne, ?_, ?_⟩
  · intro p hp
    have hmem : U.max' hne ∈ insert base M := Finset.max'_mem U hne
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]
      exact hbase p hp
    · exact hsep p hp _ h
  · intro m hm
    exact Finset.le_max' U m (Finset.mem_insert_of_mem hm)

/-- One can select a different failed endpoint for every disjoint inversion.
The two classes of endpoints are kept disjoint even when the index types agree. -/
theorem disjointFailedEndpoints {K P M : Type*} [DecidableEq (P ⊕ M)]
    (edges : Finset K) (l : K → P) (r : K → M)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (p : P → ℤ) (m : M → ℤ) (bad : Finset (P ⊕ M))
    (he : ∀ k ∈ edges, p (l k) ≤ m (r k))
    (hpos : ∀ i, p i ≤ 0 → Sum.inl i ∈ bad)
    (hneg : ∀ i, 0 ≤ m i → Sum.inr i ∈ bad) : edges.card ≤ bad.card := by
  classical
  let pick : K → P ⊕ M := fun k => if p (l k) ≤ 0 then Sum.inl (l k) else Sum.inr (r k)
  have hi : Function.Injective pick := by
    intro a b hab
    by_cases ha : p (l a) ≤ 0 <;> by_cases hb : p (l b) ≤ 0
    · exact hl (by simpa [pick, ha, hb] using hab)
    · simp [pick, ha, hb] at hab
    · simp [pick, ha, hb] at hab
    · exact hr (by simpa [pick, ha, hb] using hab)
  have hs : edges.image pick ⊆ bad := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    by_cases h : p (l k) ≤ 0
    · simpa [pick, h] using hpos (l k) h
    · have h' := he k hk
      simpa [pick, h] using hneg (r k) (by omega)
  calc
    edges.card = (edges.image pick).card := (Finset.card_image_of_injective _ hi).symm
    _ ≤ bad.card := Finset.card_le_card hs

-- Each pair counts the true positive and negative slots at one price. The
-- head is the lowest tier, added after all of the higher tiers in the tail.
private def negatives : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, n) :: xs => negatives xs + n

private def pairs : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, n) :: xs => pairs xs + min a (negatives xs + n - pairs xs)

private def cutCost : List (ℕ × ℕ) → ℕ → Prop
  | [], c => c = 0
  | (a, n) :: xs, c => c = negatives xs + n ∨ ∃ d, cutCost xs d ∧ c = d + a

/-- Greedily pair each new positive with an unused negative of at least its
price, including the negatives in the same tier. -/
theorem matchingInventory (tiers : List (ℕ × ℕ)) : pairs tiers ≤ negatives tiers := by
  induction tiers with
  | nil => rfl
  | cons tier xs ih =>
    obtain ⟨a,n⟩ := tier
    simp only [pairs, negatives]
    omega

/-- The maximum number realized by the greedy disjoint pairing equals the
minimum flips to any threshold between whole price tiers, including the ends. -/
theorem matchingEqualsBestCut (tiers : List (ℕ × ℕ)) :
    cutCost tiers (pairs tiers) ∧ ∀ c, cutCost tiers c → pairs tiers ≤ c := by
  induction tiers with
  | nil => simp [pairs, cutCost]
  | cons tier xs ih =>
    obtain ⟨a,n⟩ := tier
    obtain ⟨attained, lower⟩ := ih
    have room := matchingInventory xs
    have cost : pairs ((a,n)::xs) = min (pairs xs+a) (negatives xs+n) := by
      simp only [pairs]
      omega
    constructor
    · rw [cost]
      by_cases h : pairs xs+a ≤ negatives xs+n
      · rw [min_eq_left h]
        exact Or.inr ⟨pairs xs, attained, rfl⟩
      · rw [min_eq_right (by omega)]
        exact Or.inl rfl
    · intro c hc
      rw [cost]
      rcases hc with h | ⟨d, hd, h⟩
      · omega
      · have h' := lower d hd
        omega

/-- If every actual rejected root receives one unit of weight, sum by witness.
Both the selected witness family and its weights are fixed over the prefix. -/
theorem fractionalRejections {I J : Type*} (R : Finset I) (H : Finset J)
    (w : J → ℚ) (hit : I → J → ℚ) (K : ℚ)
    (hw : ∀ j ∈ H, 0 ≤ w j)
    (hr : ∀ i ∈ R, 1 ≤ ∑ j ∈ H, w j * hit i j)
    (hj : ∀ j ∈ H, ∑ i ∈ R, hit i j ≤ K) :
    (R.card : ℚ) ≤ (∑ j ∈ H, w j) * K := by
  calc
    (R.card : ℚ) = ∑ _i ∈ R, (1 : ℚ) := by simp
    _ ≤ ∑ i ∈ R, ∑ j ∈ H, w j * hit i j := Finset.sum_le_sum hr
    _ = ∑ j ∈ H, ∑ i ∈ R, w j * hit i j := Finset.sum_comm
    _ = ∑ j ∈ H, w j * (∑ i ∈ R, hit i j) := by simp only [Finset.mul_sum]
    _ ≤ ∑ j ∈ H, w j * K :=
      Finset.sum_le_sum (fun j h => mul_le_mul_of_nonneg_left (hj j h) (hw j h))
    _ = _ := (Finset.sum_mul H w K).symm

/-- When one of two signed witnesses pays every rejection their individual
budgets add, irrespective of which target led to rejecting the root. -/
theorem twoWitnessBudget (r p n k : ℕ)
    (h : r ≤ p+n) (hp : p ≤ k) (hn : n ≤ k) : r ≤ 2*k := by omega

/-- The largest pair obeying a box and difference limits dominates all
feasible choices of the two block maxima. -/
theorem pairMaxima (u v l r x y : ℤ)
    (hlr : l ≤ r) (hx : x ≤ u) (hy : y ≤ v)
    (hlo : l ≤ y-x) (hhi : y-x ≤ r) :
    x ≤ min u (v-l) ∧ y ≤ min v (u+r) ∧
    l ≤ min v (u+r) - min u (v-l) ∧ min v (u+r) - min u (v-l) ≤ r := by
  omega

/-- Once the within-block gap fails, all wrong labels reduce to the worst
attained difference of the two price shifts. -/
theorem blockGap {I : Type*} (s : I → ℤ) (k : I) (b gap own other : ℤ)
    (hs : ∀ i, s i ≤ s k) :
    (∀ i, b+gap ≤ own ∨ b+gap+s i ≤ other) ↔
    (b+gap ≤ own ∨ b+gap+s k ≤ other) := by
  constructor
  · exact fun h => h k
  · intro h i
    rcases h with h | h
    · exact Or.inl h
    · right
      have hh := hs i
      omega

/-- Root cash is conserved under a nonnegative mixture of two checked price
contracts; this is the linear step in the two-growth-class test. -/
theorem twoEndpointFunding (a b x y u v : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ u) (hy : y ≤ v) : a*x + b*y ≤ a*u + b*v :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- A strict contraction on the maximal remaining nonnegative normalized
entry forces that entry to vanish. -/
theorem contractedMaximum (x rho : ℚ) (hx : 0 ≤ x) (hr : rho < 1)
    (h : x ≤ rho*x) : x = 0 := by
  by_contra hpos
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hpos)
  have hh := mul_lt_mul_of_pos_right hr hp
  linarith

/-- Rational ledgers for the two shortened-tree clocks and their gains.
The premise on the rejected-root witness weight is external to these identities. -/
theorem rejectionClocks :
    (41.006090601 : ℚ) + 1/10 = 41.106090601 ∧
    (41.057315588 : ℚ) + 1/10 = 41.157315588 ∧
    (42.173011001 : ℚ) - 41.106090601 > 1 ∧
    (42.224235988 : ℚ) - 41.157315588 > 1 := by norm_num

theorem priceAndRestarts : (81/4 : ℚ) < 23 ∧ (81/4 : ℚ) + 2 = 89/4 ∧
    (6 : ℕ) = 4+2 := by norm_num

end Stage34Audit

#print axioms Stage34Audit.envelopeNearTop
#print axioms Stage34Audit.envelopeLabel
#print axioms Stage34Audit.signedSupport
#print axioms Stage34Audit.inversionForcesFailure
#print axioms Stage34Audit.editsCover
#print axioms Stage34Audit.coverGivesThreshold
#print axioms Stage34Audit.disjointFailedEndpoints
#print axioms Stage34Audit.matchingInventory
#print axioms Stage34Audit.matchingEqualsBestCut
#print axioms Stage34Audit.fractionalRejections
#print axioms Stage34Audit.twoWitnessBudget
#print axioms Stage34Audit.pairMaxima
#print axioms Stage34Audit.blockGap
#print axioms Stage34Audit.twoEndpointFunding
#print axioms Stage34Audit.contractedMaximum
#print axioms Stage34Audit.rejectionClocks
#print axioms Stage34Audit.priceAndRestarts
