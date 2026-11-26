import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sign expert takes the best of a finite menu and an outside option.
All slots of one expert have the same price coefficient. Different experts may
have coefficients of either sign. We prove submodularity of the lifted market
potential on the entire real price lattice. -/

namespace LPBounds
noncomputable section

variable {C O E : Type*}

/-- `none` is the extra price coordinate in the lift. -/
def centerPrices (p : Option C → ℝ) (i : C) : ℝ := p (some i) - p none

/-- The independent outside option earns zero. A menu slot may itself carry
no price coordinate, in which case it earns its fixed bid. -/
def oneSignExpert (slots : Finset O) (bid : O → ℝ) (coord : O → Option C)
    (h : ℝ) (y : C → ℝ) : ℝ :=
  (Finset.insertNone slots).sup' Finset.insertNone_nonempty
    (fun a => a.elim 0 (fun o => bid o - h * (coord o).elim 0 y))

theorem oneSignExpert_nonneg (s : Finset O) (bid : O → ℝ) (coord : O → Option C)
    (h : ℝ) (y : C → ℝ) : 0 ≤ oneSignExpert s bid coord h y :=
  Finset.le_sup' (fun a : Option O => a.elim 0 (fun o => bid o - h * (coord o).elim 0 y))
    Finset.none_mem_insertNone

theorem option_le_oneSignExpert (s : Finset O) (bid : O → ℝ) (coord : O → Option C)
    (h : ℝ) (y : C → ℝ) (o : O) (ho : o ∈ s) :
    bid o - h * (coord o).elim 0 y ≤ oneSignExpert s bid coord h y :=
  Finset.le_sup' (fun a : Option O => a.elim 0 (fun i => bid i - h * (coord i).elim 0 y))
    (Finset.some_mem_insertNone.mpr ho)

theorem oneSignExpert_le (s : Finset O) (bid : O → ℝ) (coord : O → Option C)
    (h : ℝ) (y : C → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hslot : ∀ o ∈ s, bid o - h * (coord o).elim 0 y ≤ t) : oneSignExpert s bid coord h y ≤ t := by
  apply Finset.sup'_le
  rintro (_ | o) ho
  · exact ht
  · exact hslot o (Finset.some_mem_insertNone.mp ho)

theorem oneSignExpert_attains (s : Finset O) (bid : O → ℝ) (coord : O → Option C)
    (h : ℝ) (y : C → ℝ) : oneSignExpert s bid coord h y = 0 ∨
      ∃ o ∈ s, oneSignExpert s bid coord h y = bid o - h * (coord o).elim 0 y := by
  obtain ⟨a, ha, hv⟩ := Finset.exists_mem_eq_sup' (Finset.insertNone_nonempty (s := s))
    (fun a : Option O => a.elim 0 (fun o => bid o - h * (coord o).elim 0 y))
  cases a with
  | none => exact Or.inl hv
  | some o => exact Or.inr ⟨o, Finset.some_mem_insertNone.mp ha, hv⟩

/-- A finite sum of expert indirect utilities. -/
def oneSignMarket (experts : Finset E) (slots : E → Finset O)
    (bid : E → O → ℝ) (coord : E → O → Option C) (h weight : E → ℝ) (y : C → ℝ) : ℝ :=
  ∑ e ∈ experts, weight e * oneSignExpert (slots e) (bid e) (coord e) (h e) y

private theorem max_submodular (s : Finset O) (hs : s.Nonempty) (u v : O → ℝ) :
    s.sup' hs (u ⊓ v) + s.sup' hs (u ⊔ v) ≤ s.sup' hs u + s.sup' hs v := by
  have hmin : s.sup' hs (u ⊓ v) ≤ min (s.sup' hs u) (s.sup' hs v) :=
    le_min (Finset.sup'_mono_fun fun i _ => min_le_left (u i) (v i))
      (Finset.sup'_mono_fun fun i _ => min_le_right (u i) (v i))
  have hmax : s.sup' hs (u ⊔ v) ≤ max (s.sup' hs u) (s.sup' hs v) := by
    apply Finset.sup'_le
    intro i hi
    exact max_le_max (Finset.le_sup' u hi) (Finset.le_sup' v hi)
  simpa only [min_add_max] using add_le_add hmin hmax

private def slotScore (bid : O → ℝ) (coord : O → Option C) (h : ℝ)
    (p : Option C → ℝ) (a : Option O) : ℝ := a.elim 0 bid - h * p (a.bind coord)

private theorem expert_lift_eq (s : Finset O) (bid : O → ℝ) (coord : O → Option C)
    (h : ℝ) (p : Option C → ℝ) :
    oneSignExpert s bid coord h (centerPrices p) =
      (Finset.insertNone s).sup' Finset.insertNone_nonempty (slotScore bid coord h p) + h * p none := by
  let addOutside := fun r : ℝ => r + h * p none
  have hadd (a b : ℝ) : addOutside (a ⊔ b) = addOutside a ⊔ addOutside b :=
    (monotone_id.add_const (h * p none)).map_max
  change _ = addOutside _
  rw [Finset.apply_sup'_eq_sup'_comp _ addOutside hadd]
  apply Finset.sup'_congr Finset.insertNone_nonempty rfl
  intro a _
  cases a with
  | none => simp [addOutside, slotScore]
  | some o =>
    cases hc : coord o <;> simp [addOutside, slotScore, hc, centerPrices]
    ring

/-- Submodularity of the lift of one expert, for every real slope. -/
theorem oneSignExpert_lift_submodular (s : Finset O) (bid : O → ℝ) (coord : O → Option C)
    (h : ℝ) (p q : Option C → ℝ) :
    oneSignExpert s bid coord h (centerPrices (p ⊓ q)) +
      oneSignExpert s bid coord h (centerPrices (p ⊔ q)) ≤
    oneSignExpert s bid coord h (centerPrices p) + oneSignExpert s bid coord h (centerPrices q) := by
  simp only [expert_lift_eq]
  let score := slotScore bid coord h
  have hr : (Finset.insertNone s).sup' Finset.insertNone_nonempty (score (p ⊓ q)) +
      (Finset.insertNone s).sup' Finset.insertNone_nonempty (score (p ⊔ q)) ≤
      (Finset.insertNone s).sup' Finset.insertNone_nonempty (score p) +
      (Finset.insertNone s).sup' Finset.insertNone_nonempty (score q) := by
    have hm := max_submodular (Finset.insertNone s) Finset.insertNone_nonempty (score p) (score q)
    rcases le_total 0 h with hp | hn
    · have ha (a : Option O) : Antitone (fun r : ℝ => a.elim 0 bid - h * r) :=
        fun _ _ hab => sub_le_sub_left (mul_le_mul_of_nonneg_left hab hp) _
      have h₁ : score (p ⊓ q) = score p ⊔ score q := funext fun a => (ha a).map_min
      have h₂ : score (p ⊔ q) = score p ⊓ score q := funext fun a => (ha a).map_max
      rwa [h₁, h₂, add_comm]
    · have ha (a : Option O) : Monotone (fun r : ℝ => a.elim 0 bid - h * r) :=
        fun _ _ hab => sub_le_sub_left (mul_le_mul_of_nonpos_left hab hn) _
      have h₁ : score (p ⊓ q) = score p ⊓ score q := funext fun a => (ha a).map_min
      have h₂ : score (p ⊔ q) = score p ⊔ score q := funext fun a => (ha a).map_max
      rwa [h₁, h₂]
  have hout : h * ((p ⊓ q) none) + h * ((p ⊔ q) none) = h * p none + h * q none := by
    change h * min (p none) (q none) + h * max (p none) (q none) = _
    rw [← mul_add, min_add_max, mul_add]
  change _ + _ + (_ + _) ≤ _ + _ + (_ + _)
  dsimp only [score] at hr
  linarith only [hr, hout]

/-- The global lift-submodularity criterion for a finite market. Each expert
has its own slope, and each weight in the sum is nonnegative. -/
theorem oneSignMarket_lift_submodular (experts : Finset E) (slots : E → Finset O)
    (bid : E → O → ℝ) (coord : E → O → Option C) (h weight : E → ℝ)
    (hw : ∀ e ∈ experts, 0 ≤ weight e) (p q : Option C → ℝ) :
    oneSignMarket experts slots bid coord h weight (centerPrices (p ⊓ q)) +
      oneSignMarket experts slots bid coord h weight (centerPrices (p ⊔ q)) ≤
    oneSignMarket experts slots bid coord h weight (centerPrices p) +
      oneSignMarket experts slots bid coord h weight (centerPrices q) := by
  simp only [oneSignMarket, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left
    (oneSignExpert_lift_submodular (slots e) (bid e) (coord e) (h e) p q) (hw e he)

end
end LPBounds
