import Mathlib.Algebra.Order.Archimedean.Real.Basic
import LPBounds.OneSignMarket
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common-threshold integer rounding for a finite market with a single
direction of price dependence per expert and integer bids. -/

namespace LPBounds

noncomputable section

/-- The common threshold belongs to (0,1]. At threshold one the result is
the coordinatewise floor. -/
def marketRound (t x : ℝ) : ℤ :=
  ⌊x⌋ + if t ≤ Int.fract x then 1 else 0

private theorem round_floor (t x : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    marketRound t x = ⌊x + 1 - t⌋ := by
  unfold marketRound
  have hf := Int.floor_add_fract x
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  split_ifs with h
  · symm
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  · symm
    simp only [add_zero]
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith

private theorem round_mono (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    Monotone (marketRound t) := by
  intro x y h
  rw [round_floor t x ht ht', round_floor t y ht ht']
  exact Int.floor_mono (by linarith)

private theorem round_add_int (t x : ℝ) (b : ℤ) (ht : 0 < t) (ht' : t ≤ 1) :
    marketRound t (x + b) = marketRound t x + b := by
  rw [round_floor t _ ht ht', round_floor t x ht ht']
  rw [show x + (b:ℝ) + 1 - t = (x+1-t)+b by ring, Int.floor_add_intCast]

private theorem round_zero (t : ℝ) (ht : 0 < t) : marketRound t 0 = 0 := by
  simp [marketRound, not_le.mpr ht]

@[simp] theorem marketRound_one (x : ℝ) : marketRound 1 x = ⌊x⌋ := by
  simp [marketRound, not_le.mpr (Int.fract_lt_one x)]

/-- Weighted sum over the consecutive intervals from a through the sorted
breakpoints to 1, with evaluation at the right endpoint of each interval. -/
private def mesh (a : ℝ) (ls : List ℝ) (f : ℝ → ℝ) : ℝ :=
  match ls with
  | [] => (1-a)*f 1
  | b :: bs => (b-a)*f b + mesh b bs f

private theorem mesh_const (a : ℝ) (ls : List ℝ) (v : ℝ) :
    mesh a ls (fun _ => v) = (1-a)*v := by
  induction ls generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [mesh, ih]; ring

private theorem mesh_add (a : ℝ) (ls : List ℝ) (f g : ℝ → ℝ) :
    mesh a ls (fun t => f t + g t) = mesh a ls f + mesh a ls g := by
  induction ls generalizing a with
  | nil => simp only [mesh]; ring
  | cons b bs ih => simp only [mesh, ih]; ring

private theorem mesh_scale (a : ℝ) (ls : List ℝ) (v : ℝ) (f : ℝ → ℝ) :
    mesh a ls (fun t => v*f t) = v*mesh a ls f := by
  induction ls generalizing a with
  | nil => simp only [mesh]; ring
  | cons b bs ih => simp only [mesh, ih]; ring

private theorem mesh_sum {E : Type*} (a : ℝ) (ls : List ℝ) (s : Finset E) (f : E → ℝ → ℝ) :
    mesh a ls (fun t => ∑ e ∈ s, f e t) = ∑ e ∈ s, mesh a ls (f e) := by
  induction ls generalizing a with
  | nil => simp only [mesh, Finset.mul_sum]
  | cons b bs ih =>
    simp only [mesh, ih, Finset.mul_sum, Finset.sum_add_distrib]

private def mark (u t : ℝ) : ℝ := if t ≤ u then 1 else 0

private theorem mesh_mark (u : ℝ) (hu : u < 1) (a : ℝ) (ls : List ℝ)
    (sorted : (a::ls).Pairwise (· < ·)) (known : u ≤ a ∨ u ∈ ls) :
    mesh a ls (mark u) = max (u-a) 0 := by
  induction ls generalizing a with
  | nil =>
    have h := known.resolve_right (by simp)
    simp [mesh, mark, not_le.mpr hu, max_eq_right (sub_nonpos.mpr h)]
  | cons b bs ih =>
    have hab := (List.pairwise_cons.mp sorted).1 b (by simp)
    have htail := (List.pairwise_cons.mp sorted).2
    by_cases hua : u ≤ a
    · have hub := le_trans hua hab.le
      rw [mesh, ih b htail (Or.inl hub)]
      simp [mark, not_le.mpr (hua.trans_lt hab), max_eq_right (sub_nonpos.mpr hua),
        max_eq_right (sub_nonpos.mpr hub)]
    · have hm := List.mem_cons.mp (known.resolve_left hua)
      have hbu : b ≤ u := hm.elim (fun h => h.ge) (fun h => ((List.pairwise_cons.mp htail).1 u h).le)
      have hk : u ≤ b ∨ u ∈ bs := hm.imp (fun h => h.le) id
      rw [mesh, ih b htail hk, max_eq_left (sub_nonneg.mpr hbu),
        max_eq_left (sub_nonneg.mpr (hab.le.trans hbu))]
      simp [mark, hbu]

private theorem mean_round (ls : List ℝ) (x : ℝ)
    (hs : (0::ls).Pairwise (· < ·)) (hk : Int.fract x ≤ 0 ∨ Int.fract x ∈ ls) :
    mesh 0 ls (fun t => (marketRound t x : ℝ)) = x := by
  have he (t : ℝ) : (marketRound t x : ℝ) = (⌊x⌋ : ℝ) + mark (Int.fract x) t := by
    by_cases h : t ≤ Int.fract x <;> simp [marketRound, mark, h]
  simp_rw [he]
  rw [mesh_add, mesh_const, mesh_mark _ (Int.fract_lt_one _) _ _ hs hk]
  simp [Int.floor_add_fract]

private theorem mesh_congr (a : ℝ) (ls : List ℝ) (f g : ℝ → ℝ)
    (hg : ∀ t ∈ ls, f t = g t) (h1 : f 1 = g 1) :
    mesh a ls f = mesh a ls g := by
  induction ls generalizing a with
  | nil => simp [mesh, h1]
  | cons b bs ih =>
    simp only [mesh, hg b (by simp), ih b (fun t ht => hg t (by simp [ht]))]

private theorem mesh_lower_strict_last (a : ℝ) (ls : List ℝ) (f : ℝ → ℝ) (v : ℝ)
    (hs : (a::ls).Pairwise (· < ·)) (ha : a < 1) (hb : ∀ t ∈ ls, t < 1)
    (hl : ∀ t ∈ ls, v ≤ f t) (h1 : v < f 1) :
    (1-a)*v < mesh a ls f := by
  induction ls generalizing a with
  | nil => exact mul_lt_mul_of_pos_left h1 (by linarith)
  | cons b bs ih =>
    have hab := (List.pairwise_cons.mp hs).1 b (by simp)
    have hfirst := mul_le_mul_of_nonneg_left (hl b (by simp)) (sub_nonneg.mpr hab.le)
    have hrest := ih b (List.pairwise_cons.mp hs).2 (hb b (by simp))
      (fun t ht => hb t (by simp [ht])) (fun t ht => hl t (by simp [ht]))
    simp only [mesh]
    linarith

variable {C O E : Type*}

private def utilityRound (h t u : ℝ) : ℝ :=
  if h = 1 then -(marketRound t (-u) : ℝ) else (marketRound t u : ℝ)

private theorem utilityRound_mono (h t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) :
    Monotone (utilityRound h t) := by
  intro x y hxy
  by_cases hh : h = 1
  · simp only [utilityRound, hh, ↓reduceIte, neg_le_neg_iff, Int.cast_le]
    exact round_mono t ht h1 (neg_le_neg hxy)
  · simpa [utilityRound, hh] using round_mono t ht h1 hxy

private theorem utilityRound_zero (h t : ℝ) (ht : 0 < t) : utilityRound h t 0 = 0 := by
  simp [utilityRound, round_zero t ht]

private theorem utilityRound_slot (t h : ℝ) (b : ℤ) (x : ℝ)
    (ht : 0 < t) (h1 : t ≤ 1) (hh : h = 1 ∨ h = -1) :
    utilityRound h t (b - h*x) = b - h*(marketRound t x : ℝ) := by
  rcases hh with rfl | rfl
  · simp only [utilityRound, ↓reduceIte, one_mul]
    rw [show -((b:ℝ)-x) = x + ((-b:ℤ):ℝ) by push_cast; ring,
      round_add_int t x _ ht h1]
    push_cast
    ring
  · have hn : (-1:ℝ) ≠ 1 := by norm_num
    simp only [utilityRound, hn, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
    rw [add_comm (b:ℝ) x, round_add_int t x _ ht h1]
    push_cast
    ring

private theorem round_option (c : Option C) (t : ℝ) (p : C → ℝ) (ht : 0 < t) :
    c.elim 0 (fun i => (marketRound t (p i) : ℝ)) = (marketRound t (c.elim 0 p) : ℝ) := by
  cases c <;> simp [round_zero t ht]

private theorem expert_round (s : Finset O) (b : O → ℤ) (c : O → Option C) (h : ℝ)
    (p : C → ℝ) (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) (hh : h = 1 ∨ h = -1) :
    oneSignExpert s (fun o => (b o : ℝ)) c h (fun i => (marketRound t (p i) : ℝ)) =
      utilityRound h t (oneSignExpert s (fun o => (b o : ℝ)) c h p) := by
  have hz := utilityRound_zero h t ht
  have hm := utilityRound_mono h t ht h1
  apply le_antisymm
  · apply oneSignExpert_le
    · rw [← hz]
      exact hm (oneSignExpert_nonneg _ _ _ _ _)
    · intro o ho
      rw [round_option (c o) t p ht, ← utilityRound_slot t h (b o) _ ht h1 hh]
      exact hm (option_le_oneSignExpert s (fun o => (b o : ℝ)) c h p o ho)
  · rcases oneSignExpert_attains s (fun o => (b o : ℝ)) c h p with he | ⟨o, ho, he⟩
    · rw [he, hz]
      exact oneSignExpert_nonneg _ _ _ _ _
    · rw [he, utilityRound_slot t h (b o) _ ht h1 hh, ← round_option (c o) t p ht]
      exact option_le_oneSignExpert s (fun o => (b o : ℝ)) c h (fun i => (marketRound t (p i) : ℝ)) o ho

/-- Increasing the common threshold gives a componentwise descending chain. -/
theorem marketRound_antitone (x : ℝ) : Antitone (fun t => marketRound t x) := by
  intro t u htu
  by_cases hu : u ≤ Int.fract x
  · simp [marketRound, hu, htu.trans hu]
  · by_cases ht : t ≤ Int.fract x <;> simp [marketRound, hu, ht]

/-- Fractional price breakpoints in (0,1), in increasing order. The final
endpoint 1 is implicit, so at most one more price than coordinates is used. -/
def marketCuts [Fintype C] (p : C → ℝ) : List ℝ := by
  classical
  exact (((Finset.univ.image (fun i => Int.fract (p i))).erase 0).sort (· ≤ ·))

private theorem cuts_mem [Fintype C] (p : C → ℝ) (t : ℝ) :
    t ∈ marketCuts p ↔ t ≠ 0 ∧ ∃ i, Int.fract (p i) = t := by
  classical
  simp [marketCuts]

private theorem cuts_pos [Fintype C] (p : C → ℝ) {t : ℝ} (ht : t ∈ marketCuts p) :
    0 < t ∧ t < 1 := by
  obtain ⟨hn, i, rfl⟩ := (cuts_mem p t).mp ht
  exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) hn.symm, Int.fract_lt_one _⟩

private theorem cuts_sorted [Fintype C] (p : C → ℝ) :
    (0 :: marketCuts p).Pairwise (· < ·) := by
  apply List.pairwise_cons.mpr
  refine ⟨fun _ ht => (cuts_pos p ht).1, ?_⟩
  classical
  unfold marketCuts
  exact (Finset.sortedLT_sort _).pairwise

private theorem market_mean_coordinate [Fintype C] (p : C → ℝ) (i : C) :
    mesh 0 (marketCuts p) (fun t => (marketRound t (p i) : ℝ)) = p i := by
  apply mean_round _ _ (cuts_sorted p)
  by_cases hz : Int.fract (p i) = 0
  · exact Or.inl hz.le
  · exact Or.inr ((cuts_mem _ _).mpr ⟨hz, i, rfl⟩)

private theorem mean_slot [Fintype C] (p : C → ℝ) (c : Option C) (b : ℤ) (h : ℝ) :
    mesh 0 (marketCuts p) (fun t => (b : ℝ) - h * c.elim 0
      (fun i => (marketRound t (p i) : ℝ))) = b - h * c.elim 0 p := by
  cases c with
  | none => simp [mesh_const]
  | some i =>
    change mesh 0 (marketCuts p) (fun t => (b : ℝ) - h * (marketRound t (p i) : ℝ)) = _
    simp_rw [sub_eq_add_neg, ← neg_mul]
    rw [mesh_add, mesh_const, mesh_scale, market_mean_coordinate]
    simp

private theorem mean_expert [Fintype C] (p : C → ℝ) (s : Finset O) (b : O → ℤ)
    (c : O → Option C) (h : ℝ) (hh : h = 1 ∨ h = -1) :
    mesh 0 (marketCuts p) (fun t => oneSignExpert s (fun o => (b o : ℝ)) c h
      (fun i => (marketRound t (p i) : ℝ))) = oneSignExpert s (fun o => (b o : ℝ)) c h p := by
  rcases oneSignExpert_attains s (fun o => (b o : ℝ)) c h p with he | ⟨o, _, he⟩
  · have hv t (ht : 0 < t) (h1 : t ≤ 1) := (expert_round s b c h p t ht h1 hh).trans
        (by rw [he, utilityRound_zero h t ht])
    rw [mesh_congr _ _ _ (fun _ => 0) (fun t ht => hv t (cuts_pos p ht).1 (cuts_pos p ht).2.le)
        (hv 1 zero_lt_one le_rfl), mesh_const, he]
    simp
  · have hv (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) := (expert_round s b c h p t ht h1 hh).trans
        (by rw [he, utilityRound_slot t h (b o) _ ht h1 hh, ← round_option (c o) t p ht])
    rw [mesh_congr _ _ _ _ (fun t ht => hv t (cuts_pos p ht).1 (cuts_pos p ht).2.le)
        (hv 1 zero_lt_one le_rfl), mean_slot, he]

/-- Consecutive interval lengths are the convex weights of the shared
threshold roundings, with right endpoint evaluation and final endpoint 1. -/
def marketThresholdMean [Fintype C] (p : C → ℝ) (f : ℝ → ℝ) : ℝ :=
  mesh 0 (marketCuts p) f

/-- Each coordinate and the market use the same finite weights. -/
theorem marketThresholdMean_price [Fintype C] (p : C → ℝ) (i : C) :
    marketThresholdMean p (fun t => (marketRound t (p i) : ℝ)) = p i :=
  market_mean_coordinate _ _

/-- Every individual menu uses exactly the same weights as the price vector. -/
theorem oneSignExpert_threshold_mean [Fintype C] (p : C → ℝ) (s : Finset O)
    (b : O → ℤ) (c : O → Option C) (h : ℝ) (hh : h = 1 ∨ h = -1) :
    marketThresholdMean p (fun t => oneSignExpert s (fun o => (b o : ℝ)) c h
      (fun i => (marketRound t (p i) : ℝ))) = oneSignExpert s (fun o => (b o : ℝ)) c h p :=
  mean_expert p s b c h hh

variable [Fintype C] (s : Finset E) (slots : E → Finset O) (b : E → O → ℤ)
  (c : E → O → Option C) (h w : E → ℝ)

/-- The one-sign market specialized to integer bids. -/
abbrev integerBidMarket := oneSignMarket s slots (fun e o => (b e o : ℝ)) c h w

/-- Exact finite interpolation also holds for arbitrary real weights. -/
theorem oneSignMarket_threshold_mean (hh : ∀ e ∈ s, h e = 1 ∨ h e = -1) (p : C → ℝ) :
    marketThresholdMean p (fun t => oneSignMarket s slots (fun e o => (b e o : ℝ)) c h w
      (fun i => (marketRound t (p i) : ℝ))) =
      oneSignMarket s slots (fun e o => (b e o : ℝ)) c h w p := by
  unfold marketThresholdMean oneSignMarket
  rw [mesh_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [mesh_scale, mean_expert _ _ _ _ _ (hh e he)]

/-- Every real price admits an integer threshold rounding of no larger cost,
with one shared threshold for all coordinates. -/
theorem oneSignMarket_exists_integer_rounding
    (hh : ∀ e ∈ s, h e = 1 ∨ h e = -1) (p : C → ℝ) :
    ∃ t ∈ (1 :: marketCuts p), integerBidMarket s slots b c h w
      (fun i => (marketRound t (p i) : ℝ)) ≤ integerBidMarket s slots b c h w p := by
  classical
  let F := integerBidMarket s slots b c h w
  by_contra! hn
  have hv := mesh_lower_strict_last 0 (marketCuts p) (fun t => F (fun i => (marketRound t (p i) : ℝ)))
    (F p) (cuts_sorted p) zero_lt_one (fun _ ht => (cuts_pos p ht).2)
    (fun t ht => (hn t (by simp [ht])).le) (hn 1 (by simp))
  have eq := oneSignMarket_threshold_mean s slots b c h w hh p
  change mesh 0 (marketCuts p) _ = F p at eq
  rw [eq] at hv
  linarith

/-- In particular the floor of every real minimizer is again a global
minimizer, since the last interval has strictly positive length. -/
theorem oneSignMarket_floor_of_min (hh : ∀ e ∈ s, h e = 1 ∨ h e = -1)
    (p : C → ℝ) (hp : ∀ y, integerBidMarket s slots b c h w p ≤ integerBidMarket s slots b c h w y) :
    ∀ y, integerBidMarket s slots b c h w (fun i => (⌊p i⌋ : ℝ)) ≤ integerBidMarket s slots b c h w y := by
  let F := integerBidMarket s slots b c h w
  suffices hfloor : F (fun i => (⌊p i⌋ : ℝ)) ≤ F p from fun y => hfloor.trans (hp y)
  by_contra! hn
  have h1 : F p < F (fun i => (marketRound 1 (p i) : ℝ)) := by simpa using hn
  have hv := mesh_lower_strict_last 0 (marketCuts p) (fun t => F (fun i => (marketRound t (p i) : ℝ)))
    (F p) (cuts_sorted p) zero_lt_one (fun _ ht => (cuts_pos p ht).2) (fun _ _ => hp _) h1
  have eq := oneSignMarket_threshold_mean s slots b c h w hh p
  change mesh 0 (marketCuts p) _ = F p at eq
  rw [eq] at hv
  linarith

/-- At most n+1 integer price vectors occur in the finite interpolation. -/
theorem marketCuts_count (p : C → ℝ) : (1 :: marketCuts p).length ≤ Fintype.card C + 1 := by
  classical
  simp only [List.length_cons, Nat.add_le_add_iff_right]
  unfold marketCuts
  rw [Finset.length_sort]
  exact Finset.card_erase_le.trans (Finset.card_image_le.trans_eq (Finset.card_univ))

private def clipInt (B x : ℤ) : ℤ := max (-B) (min B x)

private theorem clip_int_score (B b x : ℤ) (hB : 0 ≤ B) (hb : b ≤ B)
    (u : ℝ) (hu : u = 1 ∨ u = -1) :
    b - u * (clipInt B x : ℝ) ≤ max 0 (b - u * (x : ℝ)) := by
  rcases hu with rfl | rfl
  · simp only [one_mul]
    exact_mod_cast (show b - clipInt B x ≤ max 0 (b-x) by unfold clipInt; omega)
  · simp only [neg_one_mul, sub_neg_eq_add]
    exact_mod_cast (show b + clipInt B x ≤ max 0 (b+x) by unfold clipInt; omega)

omit [Fintype C] in
private theorem clip_expert (B : ℤ) (hB : 0 ≤ B) (menu : Finset O) (bid : O → ℤ)
    (coord : O → Option C) (u : ℝ) (hu : u = 1 ∨ u = -1) (bound : ∀ o ∈ menu, bid o ≤ B)
    (z : C → ℤ) :
    oneSignExpert menu (fun o => (bid o : ℝ)) coord u (fun i => (clipInt B (z i) : ℝ)) ≤
    oneSignExpert menu (fun o => (bid o : ℝ)) coord u (fun i => (z i : ℝ)) := by
  have hn := oneSignExpert_nonneg menu (fun o => (bid o : ℝ)) coord u (fun i => (z i : ℝ))
  apply oneSignExpert_le _ _ _ _ _ _ hn
  intro o ho
  have hold := option_le_oneSignExpert menu (fun o => (bid o : ℝ)) coord u (fun i => (z i : ℝ)) o ho
  cases hc : coord o with
  | none => simpa only [hc, Option.elim_none] using hold
  | some i =>
    simp only [hc, Option.elim_some] at hold
    exact (clip_int_score B (bid o) (z i) hB (bound o ho) u hu).trans (max_le hn hold)

/-- Nonnegative wealth and integer bids guarantee an integer price minimizing
the objective over all real prices. The finite integer search box is only
used for attainment. -/
theorem oneSignMarket_exists_integer_min
    (hh : ∀ e ∈ s, h e = 1 ∨ h e = -1) (hw : ∀ e ∈ s, 0 ≤ w e) :
    ∃ z : C → ℤ, ∀ p : C → ℝ, integerBidMarket s slots b c h w (fun i => (z i : ℝ)) ≤
      integerBidMarket s slots b c h w p := by
  classical
  let B := ∑ e ∈ s, ∑ o ∈ slots e, |b e o|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun e _ => Finset.sum_nonneg fun o _ => abs_nonneg (b e o))
  have bound e (he : e ∈ s) o (ho : o ∈ slots e) : b e o ≤ B :=
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (b e j)) ho).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg (b k j)) he))
  let Box := Finset.Icc (-B) B
  have inside (x : ℤ) : clipInt B x ∈ Box := by
    apply Finset.mem_Icc.mpr
    unfold clipInt
    constructor <;> omega
  let _ : Nonempty (↥Box) := ⟨⟨_, inside 0⟩⟩
  let F := integerBidMarket s slots b c h w
  obtain ⟨z, _, best⟩ := Finset.univ.exists_min_image (fun q : C → ↥Box => F (fun i => ((q i).val : ℝ)))
    Finset.univ_nonempty
  refine ⟨fun i => (z i).val, fun p => ?_⟩
  obtain ⟨t, _, hround⟩ := oneSignMarket_exists_integer_rounding s slots b c h w hh p
  let q := fun i => marketRound t (p i)
  let bounded := fun i => (⟨clipInt B (q i), inside (q i)⟩ : ↥Box)
  apply (best bounded (Finset.mem_univ _)).trans
  apply le_trans _ hround
  apply Finset.sum_le_sum
  intro e he
  exact mul_le_mul_of_nonneg_left (clip_expert B hB (slots e) (b e) (c e) (h e)
    (hh e he) (bound e he) q) (hw e he)

/-- An integer-bid menu containing the two opposite signs on one coordinate
has minimum one half, achieved only at price one half. -/
theorem mixedSlot_half_unique (x : ℝ) :
    (1/2 : ℝ) ≤ max 0 (max x (1-x)) ∧
      (max 0 (max x (1-x)) = (1/2 : ℝ) ↔ x = 1/2) := by
  have hx := (le_max_left x (1-x)).trans (le_max_right 0 _)
  have hneg := (le_max_right x (1-x)).trans (le_max_right 0 _)
  constructor
  · linarith
  · constructor
    · intro h
      linarith
    · rintro rfl
      norm_num

/-- Every integral price in this mixed-sign example has value at least one. -/
theorem mixedSlot_integer_gap (z : ℤ) : (1 : ℝ) ≤ max 0 (max (z : ℝ) (1-z)) := by
  rcases show z ≤ 0 ∨ 1 ≤ z by omega with hz | hz
  · have h : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    exact (show 1 ≤ 1-(z : ℝ) by linarith).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have h : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact h.trans ((le_max_left _ _).trans (le_max_right _ _))

end
end LPBounds
