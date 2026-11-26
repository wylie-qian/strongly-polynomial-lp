import LPBounds.OneSignMarket

/-! A signed expert may use either orientation of a price, including both
orientations within one menu. Two independent copies of every price yield a
lift-submodular objective. Averaging with its signed reflection recovers an
original price without increasing the objective. -/

namespace LPBounds
noncomputable section

variable {C O E : Type*}

/-- A slot refers to an optional signed price. The two orientations are
positive (`true`) and negative (`false`). Each expert also has an outside
option, independent of any unpriced menu slots. -/
structure SignedSlotMarket (C O E : Type*) where
  experts : Finset E
  slots : E → Finset O
  bid : E → O → ℝ
  coord : E → O → Option (C × Bool)
  weight : E → ℝ
  weight_nonneg : ∀ e ∈ experts, 0 ≤ weight e

/-- The two orientations of the same actual price. -/
def signedPriceEmbed (y : C → ℝ) (s : C × Bool) : ℝ :=
  if s.2 then y s.1 else -y s.1

def marketReflect (w : C × Bool → ℝ) (s : C × Bool) : ℝ :=
  -w (s.1, !s.2)

/-- Read the actual price from the two lifted copies. -/
def marketPriceOf (w : C × Bool → ℝ) (i : C) : ℝ :=
  (w (i, true) - w (i, false)) / 2

def marketProject (w : C × Bool → ℝ) : C × Bool → ℝ :=
  signedPriceEmbed (marketPriceOf w)

theorem marketProject_eq_midpoint (w : C × Bool → ℝ) (s : C × Bool) :
    marketProject w s = (w s + marketReflect w s) / 2 := by
  rcases s with ⟨i, h⟩
  cases h <;> simp [marketProject, signedPriceEmbed, marketPriceOf, marketReflect] <;> ring

theorem marketReflect_embed (y : C → ℝ) :
    marketReflect (signedPriceEmbed y) = signedPriceEmbed y := by
  funext s
  rcases s with ⟨i, h⟩
  cases h <;> simp [marketReflect, signedPriceEmbed]

theorem marketPriceOf_embed (y : C → ℝ) : marketPriceOf (signedPriceEmbed y) = y := by
  funext i
  simp [marketPriceOf, signedPriceEmbed]

/-- A single nonnegative orientation on the doubled price set. -/
def SignedSlotMarket.cover (M : SignedSlotMarket C O E) (w : C × Bool → ℝ) : ℝ :=
  oneSignMarket M.experts M.slots M.bid M.coord (fun _ => 1) M.weight w

/-- Evaluating the signed menu subtracts its requested signed price from its bid. -/
def SignedSlotMarket.pricePotential (M : SignedSlotMarket C O E) (y : C → ℝ) : ℝ :=
  M.cover (signedPriceEmbed y)

theorem SignedSlotMarket.pricePotential_eq (M : SignedSlotMarket C O E) (y : C → ℝ) :
    M.pricePotential y = ∑ e ∈ M.experts, M.weight e *
      (Finset.insertNone (M.slots e)).sup' Finset.insertNone_nonempty
        (fun a => a.elim 0 (fun o => M.bid e o -
          (M.coord e o).elim 0 (fun s => if s.2 then y s.1 else -y s.1))) := by
  simp only [SignedSlotMarket.pricePotential, SignedSlotMarket.cover, oneSignMarket,
    oneSignExpert, one_mul]
  rfl

/-- Symmetrized objective of the two independent copies. -/
def SignedSlotMarket.lift (M : SignedSlotMarket C O E) (w : C × Bool → ℝ) : ℝ :=
  (M.cover w + M.cover (marketReflect w)) / 2

private def reflectLift (p : Option (C × Bool) → ℝ) (a : Option (C × Bool)) : ℝ :=
  -p (a.map (fun s => (s.1, !s.2)))

private theorem center_reflect (p : Option (C × Bool) → ℝ) :
    centerPrices (reflectLift p) = marketReflect (centerPrices p) := by
  funext s
  simp [centerPrices, reflectLift, marketReflect]
  ring

private theorem reflectLift_inf (p q : Option (C × Bool) → ℝ) :
    reflectLift (p ⊓ q) = reflectLift p ⊔ reflectLift q := by
  funext a
  change -min _ _ = max _ _
  exact (show Antitone (fun x : ℝ => -x) from fun _ _ h => neg_le_neg h).map_min

private theorem reflectLift_sup (p q : Option (C × Bool) → ℝ) :
    reflectLift (p ⊔ q) = reflectLift p ⊓ reflectLift q := by
  funext a
  change -max _ _ = min _ _
  exact (show Antitone (fun x : ℝ => -x) from fun _ _ h => neg_le_neg h).map_max

/-- Global submodularity after including the translation coordinate, for
arbitrary mixtures of signs within each original expert. -/
theorem SignedSlotMarket.lift_submodular (M : SignedSlotMarket C O E)
    (p q : Option (C × Bool) → ℝ) :
    M.lift (centerPrices (p ⊓ q)) + M.lift (centerPrices (p ⊔ q)) ≤
      M.lift (centerPrices p) + M.lift (centerPrices q) := by
  have h (a b : Option (C × Bool) → ℝ) :
      M.cover (centerPrices (a ⊓ b)) + M.cover (centerPrices (a ⊔ b)) ≤
        M.cover (centerPrices a) + M.cover (centerPrices b) :=
    oneSignMarket_lift_submodular M.experts M.slots M.bid M.coord (fun _ => 1)
      M.weight M.weight_nonneg a b
  have hr := h (reflectLift p) (reflectLift q)
  rw [← reflectLift_sup, ← reflectLift_inf] at hr
  simp only [center_reflect] at hr
  simp only [SignedSlotMarket.lift]
  linarith only [h p q, hr]

private theorem midpoint_expert (slots : Finset O) (bid : O → ℝ)
    (coord : O → Option C) (x y : C → ℝ) :
    oneSignExpert slots bid coord 1 (fun i => (x i + y i) / 2) +
      oneSignExpert slots bid coord 1 (fun i => (x i + y i) / 2) ≤
    oneSignExpert slots bid coord 1 x + oneSignExpert slots bid coord 1 y := by
  let score (z : C → ℝ) (a : Option O) :=
    a.elim 0 (fun o => bid o - 1 * (coord o).elim 0 z)
  have major (z : C → ℝ) (a : Option O) (ha : a ∈ Finset.insertNone slots) :
      score z a ≤ oneSignExpert slots bid coord 1 z := Finset.le_sup' _ ha
  have bound : oneSignExpert slots bid coord 1 (fun i => (x i + y i) / 2) ≤
      (oneSignExpert slots bid coord 1 x + oneSignExpert slots bid coord 1 y) / 2 := by
    apply Finset.sup'_le
    intro a ha
    change score _ a ≤ _
    have hs : score (fun i => (x i + y i) / 2) a = (score x a + score y a) / 2 := by
      cases a with
      | none => simp [score]
      | some o =>
        cases hc : coord o <;> simp [score, hc]
        ring
    rw [hs]
    linarith only [major x a ha, major y a ha]
  linarith only [bound]

theorem SignedSlotMarket.lift_embed (M : SignedSlotMarket C O E) (y : C → ℝ) :
    M.lift (signedPriceEmbed y) = M.pricePotential y := by
  rw [SignedSlotMarket.lift, marketReflect_embed, SignedSlotMarket.pricePotential]
  ring

theorem SignedSlotMarket.lift_project (M : SignedSlotMarket C O E) (w : C × Bool → ℝ) :
    M.lift (marketProject w) = M.pricePotential (marketPriceOf w) :=
  M.lift_embed _

/-- The midpoint is admissible even when the optimum of the doubled market
is attained away from the signed embedding. -/
theorem SignedSlotMarket.lift_project_le (M : SignedSlotMarket C O E) (w : C × Bool → ℝ) :
    M.lift (marketProject w) ≤ M.lift w := by
  have hm : M.cover (marketProject w) + M.cover (marketProject w) ≤
      M.cover w + M.cover (marketReflect w) := by
    simp only [SignedSlotMarket.cover, oneSignMarket, ← Finset.sum_add_distrib, ← mul_add]
    apply Finset.sum_le_sum
    intro e he
    apply mul_le_mul_of_nonneg_left _ (M.weight_nonneg e he)
    rw [show marketProject w = (fun i => (w i + marketReflect w i) / 2) from
      funext (marketProject_eq_midpoint w)]
    exact midpoint_expert _ _ _ _ _
  rw [SignedSlotMarket.lift_project, SignedSlotMarket.pricePotential]
  change M.cover (marketProject w) ≤ (M.cover w + M.cover (marketReflect w)) / 2
  linarith only [hm]

/-- A real original minimizer embeds as a global minimizer over all doubled
prices, and optimality of an embedded price implies original optimality. -/
theorem SignedSlotMarket.embed_minimizes_iff (M : SignedSlotMarket C O E) (y : C → ℝ) :
    (∀ w, M.lift (signedPriceEmbed y) ≤ M.lift w) ↔
    (∀ x, M.pricePotential y ≤ M.pricePotential x) := by
  constructor
  · intro h x
    simpa only [M.lift_embed] using h (signedPriceEmbed x)
  · intro h w
    rw [M.lift_embed]
    exact (h (marketPriceOf w)).trans ((M.lift_project w) ▸ M.lift_project_le w)

/-- Every real lifted minimizer yields an actual globally minimizing price
with the same attained objective. -/
theorem SignedSlotMarket.priceOf_minimizer (M : SignedSlotMarket C O E) (w : C × Bool → ℝ)
    (h : ∀ z, M.lift w ≤ M.lift z) :
    M.pricePotential (marketPriceOf w) = M.lift w ∧
      ∀ y, M.pricePotential (marketPriceOf w) ≤ M.pricePotential y := by
  have heq : M.lift (marketProject w) = M.lift w :=
    le_antisymm (M.lift_project_le w) (h (marketProject w))
  rw [M.lift_project] at heq
  refine ⟨heq, ?_⟩
  intro y
  rw [heq, ← M.lift_embed]
  exact h _

/-- A doubled grid point of spacing `step` always projects to the original
half-grid. This is a statement about the coordinates of the projection. -/
theorem marketPriceOf_grid (step : ℝ) (z : C × Bool → ℤ) (i : C) :
    marketPriceOf (fun s => step * (z s : ℝ)) i =
      (step / 2) * ((z (i, true) - z (i, false) : ℤ) : ℝ) := by
  simp [marketPriceOf, Int.cast_sub]
  ring

end
end LPBounds
