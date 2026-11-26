import LPBounds.OneSignMarket
import Mathlib.Data.Finset.Max

/-! Finite real threshold layers for a unit-demand expert. Each layer is a
sparse directed star with a single auxiliary vertex and finite capacities. -/

namespace LPBounds
noncomputable section
open scoped BigOperators
open Classical

variable {O C E : Type*}

private def levelTop (s : Finset ℝ) : ℝ :=
  (insert 0 s).max' (by simp)

private theorem top_member (s : Finset ℝ) : levelTop s ∈ insert 0 s :=
  Finset.max'_mem _ _

private theorem le_top {s : Finset ℝ} {t : ℝ} (ht : t ∈ insert 0 s) : t ≤ levelTop s :=
  Finset.le_max' _ _ ht

/-- Length of the interval below a positive threshold, down to the preceding
threshold, or down to zero for the first layer. -/
def marketLayerWeight (s : Finset ℝ) (t : ℝ) : ℝ :=
  t - levelTop (s.filter (· < t))

theorem marketLayerWeight_nonneg (s : Finset ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ marketLayerWeight s t := by
  apply sub_nonneg.mpr
  apply Finset.max'_le
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_filter] at hx
  rcases hx with rfl | ⟨_, h⟩
  · exact ht
  · exact h.le

private theorem telescope (s : Finset ℝ) (hs : ∀ t ∈ s, 0 < t) (m : ℝ)
    (hm : m ∈ insert 0 s) :
    (∑ t ∈ s, if t ≤ m then marketLayerWeight s t else 0) = m := by
  induction s using Finset.induction_on_max generalizing m with
  | empty =>
    simp at hm
    simp [hm]
  | insert a s ha ih =>
    have hpos := hs a (Finset.mem_insert_self ..)
    have hposS : ∀ t ∈ s, 0 < t := fun t ht => hs t (Finset.mem_insert_of_mem ht)
    have hnot : a ∉ s := fun h => lt_irrefl _ (ha _ h)
    have hpre : ((insert a s).filter (· < a)) = s := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hx, h⟩ => hx.resolve_left (ne_of_lt h),
        fun hx => ⟨Or.inr hx, ha _ hx⟩⟩
    have old (t : ℝ) (ht : t ∈ s) : marketLayerWeight (insert a s) t = marketLayerWeight s t := by
      simp [marketLayerWeight, Finset.filter_insert, not_lt.mpr (ha t ht).le]
    rw [Finset.sum_insert hnot]
    have hsum : (∑ t ∈ s, if t ≤ m then marketLayerWeight (insert a s) t else 0) =
        ∑ t ∈ s, if t ≤ m then marketLayerWeight s t else 0 := by
      exact Finset.sum_congr rfl fun t ht => by rw [old t ht]
    rw [hsum]
    by_cases hma : m = a
    · subst m
      have all := ih hposS (levelTop s) (top_member s)
      have same : (∑ t ∈ s, if t ≤ a then marketLayerWeight s t else 0) = levelTop s := by
        rw [← all]
        exact Finset.sum_congr rfl fun t ht => by
          rw [ite_eq_left (ha t ht).le, ite_eq_left (le_top (Finset.mem_insert_of_mem ht))]
      rw [same]
      simp [marketLayerWeight, hpre]
    · have hmem : m ∈ insert 0 s := by
        simpa only [Finset.mem_insert, hma, false_or] using hm
      have hlt : m < a := by
        rcases Finset.mem_insert.mp hmem with rfl | h
        · exact hpos
        · exact ha _ h
      simp [not_le.mpr hlt, ih hposS m hmem]

/-- Positive breakpoints that can contribute when selected options gain `d`. -/
def marketLevels (opts : Finset O) (v : O → ℝ) (d base : ℝ) : Finset ℝ :=
  (opts.image (fun i => v i + d - base)).filter (0 < ·)

/-- Only coordinates of slots reaching this particular threshold receive
arcs. Multiple slots at the same coordinate are deduplicated. -/
def marketNeighbors (opts : Finset O) (v : O → ℝ) (key : O → C)
    (d base t : ℝ) : Finset C :=
  (opts.filter (fun i => t ≤ v i + d - base)).image key

def marketHit (n : Finset C) (S : Set C) : Prop := ∃ c ∈ n, c ∈ S

/-- Weighted OR objective of all the expert's threshold stars. -/
def marketCoverage (opts : Finset O) (v : O → ℝ) (key : O → C)
    (d base : ℝ) (S : Set C) : ℝ :=
  let L := marketLevels opts v d base
  ∑ t ∈ L, if marketHit (marketNeighbors opts v key d base t) S then marketLayerWeight L t else 0

/-- On arbitrary real scores, a nonnegative uniform increment on selected
coordinates has exactly the weighted-OR value. -/
theorem marketSup_increment (opts : Finset O) (hne : opts.Nonempty)
    (v : O → ℝ) (key : O → C) (S : Set C) {d : ℝ} (hd : 0 ≤ d) :
    opts.sup' hne (fun i => v i + if key i ∈ S then d else 0) =
      opts.sup' hne v + marketCoverage opts v key d (opts.sup' hne v) S := by
  let b := opts.sup' hne v
  let u := fun i => v i + if key i ∈ S then d else 0
  let m := opts.sup' hne u - b
  let L := marketLevels opts v d b
  have bound (i : O) (hi : i ∈ opts) : v i ≤ b := Finset.le_sup' v hi
  have hm : 0 ≤ m := by
    apply sub_nonneg.mpr
    apply Finset.sup'_mono_fun
    intro i _
    dsimp [u]
    split <;> linarith
  have hit (t : ℝ) (ht : 0 < t) :
      t ≤ m ↔ marketHit (marketNeighbors opts v key d b t) S := by
    constructor
    · intro h
      obtain ⟨i, hi, hui⟩ := (Finset.le_sup'_iff hne).mp (le_sub_iff_add_le.mp h)
      have h0 := bound i hi
      by_cases hS : key i ∈ S
      · refine ⟨key i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, rfl⟩, hS⟩
        simpa only [u, ite_eq_left hS] using (le_sub_iff_add_le.mpr hui)
      · simp [u, hS] at hui
        linarith
    · rintro ⟨_, hc, hS⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hio, hti⟩ := Finset.mem_filter.mp hi
      apply le_sub_iff_add_le.mpr
      apply (Finset.le_sup'_iff hne).mpr
      exact ⟨i, hio, by simpa [u, hS] using (le_sub_iff_add_le.mp hti)⟩
  have hmL : m ∈ insert 0 L := by
    by_cases hz : m = 0
    · simp [hz]
    obtain ⟨i, hi, hmax⟩ := (Finset.le_sup'_iff hne (f := u)).mp (le_refl _)
    have eq := le_antisymm hmax (Finset.le_sup' u hi)
    have h0 := bound i hi
    by_cases hS : key i ∈ S
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hi, by simp [m, eq, u, hS]⟩,
        lt_of_le_of_ne hm (Ne.symm hz)⟩
    · simp [u, hS] at eq
      have hmle : m ≤ 0 := by dsimp [m]; linarith
      exact (hz (le_antisymm hmle hm)).elim
  have tel := telescope L (fun t ht => (Finset.mem_filter.mp ht).2) m hmL
  have val : marketCoverage opts v key d b S = m := by
    rw [← tel]
    exact Finset.sum_congr rfl fun t ht => if_congr (hit t (Finset.mem_filter.mp ht).2).symm rfl rfl
  change opts.sup' hne u = b + _
  rw [val]
  dsimp [m]
  ring

/-- Lowering selected scores gives the complementary OR objective minus a
fixed constant. Its stars are implemented by reversing the arcs and sides. -/
theorem marketSup_decrement (opts : Finset O) (hne : opts.Nonempty)
    (v : O → ℝ) (key : O → C) (S : Set C) {d : ℝ} (hd : 0 ≤ d) :
    opts.sup' hne (fun i => v i - if key i ∈ S then d else 0) =
      opts.sup' hne v + marketCoverage opts v key d (opts.sup' hne v) Sᶜ - d := by
  rw [← marketSup_increment opts hne v key Sᶜ hd]
  let subD := fun z : ℝ => z - d
  change _ = subD _
  rw [Finset.apply_sup'_eq_sup'_comp hne subD (fun x y => (show Monotone subD from fun _ _ h => sub_le_sub_right h d).map_max)]
  apply Finset.sup'_congr _ rfl
  intro i _
  by_cases h : key i ∈ S <;> simp [subD, h]

/-- Direct utility scores, including the outside option. -/
def marketMenuScore (bid : O → ℝ) (coord : O → Option C) (h : ℝ)
    (y : C → ℝ) (a : Option O) : ℝ :=
  a.elim 0 (fun o => bid o - h * (coord o).elim 0 y)

/-- Move all prices in a specified set by the same scalar. -/
def marketSubsetShift (S : Set C) (y : C → ℝ) (α : ℝ) (i : C) : ℝ :=
  y i + if i ∈ S then α else 0

private theorem menu_shift (bid : O → ℝ) (coord : O → Option C) (h : ℝ)
    (y : C → ℝ) (S : Set C) (α : ℝ) (a : Option O) :
    marketMenuScore bid coord h (marketSubsetShift S y α) a =
      marketMenuScore bid coord h y a +
        if a.bind coord ∈ Option.some '' S then -(h * α) else 0 := by
  cases a with
  | none => simp [marketMenuScore]
  | some o =>
    cases hk : coord o with
    | none => simp [marketMenuScore, hk]
    | some i =>
      by_cases hi : i ∈ S <;> simp [marketMenuScore, marketSubsetShift, hk, hi]
      ring

/-- The actual shifted expert utility from OneSignMarket is an affine
constant plus sparse coverage, for either sign of the uniform price move. -/
theorem oneSignExpert_subset_cut_value (slots : Finset O) (bid : O → ℝ)
    (coord : O → Option C) (h : ℝ) (y : C → ℝ) (S : Set C) (α : ℝ) :
    let v := marketMenuScore bid coord h y
    let opts := Finset.insertNone slots
    let key := fun a : Option O => a.bind coord
    let T := Option.some '' S
    let b := oneSignExpert slots bid coord h y
    oneSignExpert slots bid coord h (marketSubsetShift S y α) =
      if h * α ≤ 0 then b + marketCoverage opts v key (-(h * α)) b T
      else b + marketCoverage opts v key (h * α) b Tᶜ - h * α := by
  dsimp only
  let opts := Finset.insertNone slots
  let v := marketMenuScore bid coord h y
  let key := fun a : Option O => a.bind coord
  let T := Option.some '' S
  let b := opts.sup' Finset.insertNone_nonempty v
  change opts.sup' _ (marketMenuScore bid coord h (marketSubsetShift S y α)) = _
  have eq := funext (menu_shift bid coord h y S α)
  rw [eq]
  by_cases hd : h * α ≤ 0
  · rw [ite_eq_left hd]
    exact marketSup_increment opts Finset.insertNone_nonempty v key T (neg_nonneg.mpr hd)
  · rw [ite_eq_right hd]
    convert marketSup_decrement opts Finset.insertNone_nonempty v key T (le_of_not_ge hd) using 1
    apply Finset.sup'_congr _ rfl
    intro a _
    by_cases hit : a.bind coord ∈ Option.some '' S <;> simp [v, key, T, hit, sub_eq_add_neg]
    rfl

/-- Source-side auxiliary bit in one weighted directed OR star.
Coordinate → auxiliary and auxiliary → sink arcs all have capacity w. -/
def marketStarCut (neighbors : Finset C) (S : Set C) (w : ℝ) (aux : Prop)
    [Decidable aux] : ℝ :=
  if aux then w else ((neighbors.filter (· ∈ S)).card : ℝ) * w

theorem marketStarCut_lower (n : Finset C) (S : Set C) {w : ℝ} (hw : 0 ≤ w)
    (aux : Prop) [Decidable aux] :
    (if marketHit n S then w else 0) ≤ marketStarCut n S w aux := by
  by_cases ha : aux <;> by_cases hh : marketHit n S <;> simp [marketStarCut, ha, hh, hw]
  · obtain ⟨c, hn, hc⟩ := hh
    have hcard : 1 ≤ (n.filter (· ∈ S)).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hn, hc⟩⟩
    calc w = 1 * w := (one_mul _).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hw
  · exact mul_nonneg (Nat.cast_nonneg _) hw

theorem marketStarCut_attained (n : Finset C) (S : Set C) (w : ℝ) :
    marketStarCut n S w (marketHit n S) = if marketHit n S then w else 0 := by
  by_cases hh : marketHit n S
  · simp [marketStarCut, hh]
  · have hempty : n.filter (· ∈ S) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun c hn hc => hh ⟨c, hn, hc⟩
    simp [marketStarCut, hh, hempty]

/-- For fixed coordinate sides, the minimum over all auxiliary bit
assignments of this finite network equals the coverage objective. -/
theorem marketCoverage_min_cut (opts : Finset O) (v : O → ℝ) (key : O → C)
    (d b : ℝ) (S : Set C) :
    let L := marketLevels opts v d b
    let n := marketNeighbors opts v key d b
    let cap := fun (choice : ℝ → Prop) =>
      ∑ t ∈ L, marketStarCut (n t) S (marketLayerWeight L t) (choice t)
    (∀ choice, marketCoverage opts v key d b S ≤ cap choice) ∧
      ∃ choice, cap choice = marketCoverage opts v key d b S := by
  dsimp only
  constructor
  · intro choice
    apply Finset.sum_le_sum
    intro t ht
    exact marketStarCut_lower _ _ (marketLayerWeight_nonneg _ (Finset.mem_filter.mp ht).2.le) _
  · refine ⟨fun t => marketHit (marketNeighbors opts v key d b t) S, ?_⟩
    exact Finset.sum_congr rfl fun _ _ => marketStarCut_attained _ _ _

/-- At most one threshold node per input option. -/
theorem marketLevels_card_le (opts : Finset O) (v : O → ℝ) (d b : ℝ) :
    (marketLevels opts v d b).card ≤ opts.card :=
  (Finset.card_filter_le ..).trans Finset.card_image_le

/-- Each star touches at most the coordinates of the expert's own options. -/
theorem marketNeighbors_card_le (opts : Finset O) (v : O → ℝ) (key : O → C)
    (d b t : ℝ) : (marketNeighbors opts v key d b t).card ≤ opts.card :=
  Finset.card_image_le.trans (Finset.card_filter_le ..)

/-- The combined auxiliary-side assignment to the threshold stars of one
expert. The complementary side reverses all arcs, including both terminals. -/
def oneSignExpertCut (slots : Finset O) (bid : O → ℝ) (coord : O → Option C)
    (h : ℝ) (y : C → ℝ) (S : Set C) (α : ℝ) (choice : ℝ → Prop) : ℝ :=
  let opts := Finset.insertNone slots
  let v := marketMenuScore bid coord h y
  let key := fun a : Option O => a.bind coord
  let b := oneSignExpert slots bid coord h y
  let q := h * α
  let d := |q|
  let T : Set (Option C) := if q ≤ 0 then Option.some '' S else (Option.some '' S)ᶜ
  let L := marketLevels opts v d b
  b - max q 0 + ∑ t ∈ L, marketStarCut (marketNeighbors opts v key d b t) T
    (marketLayerWeight L t) (choice t)

theorem oneSignExpert_subset_min_cut (slots : Finset O) (bid : O → ℝ)
    (coord : O → Option C) (h : ℝ) (y : C → ℝ) (S : Set C) (α : ℝ) :
    let u := oneSignExpert slots bid coord h (marketSubsetShift S y α)
    (∀ choice, u ≤ oneSignExpertCut slots bid coord h y S α choice) ∧
      ∃ choice, u = oneSignExpertCut slots bid coord h y S α choice := by
  dsimp only
  rw [oneSignExpert_subset_cut_value]
  let opts := Finset.insertNone slots
  let v := marketMenuScore bid coord h y
  let key := fun a : Option O => a.bind coord
  let b := oneSignExpert slots bid coord h y
  let T := Option.some '' S
  let q := h * α
  by_cases hq : q ≤ 0
  · have hm := marketCoverage_min_cut opts v key (-q) b T
    simp only [oneSignExpertCut, show h * α ≤ 0 from hq, ite_true,
      abs_of_nonpos (show h * α ≤ 0 from hq), max_eq_right (show h * α ≤ 0 from hq), sub_zero]
    exact ⟨fun w => add_le_add (le_refl b) (hm.1 w), hm.2.imp fun w hw => congrArg (b + ·) hw.symm⟩
  · have hn := le_of_not_ge hq
    have hm := marketCoverage_min_cut opts v key q b Tᶜ
    simp only [oneSignExpertCut, show ¬ h * α ≤ 0 from hq, ite_false,
      abs_of_nonneg (show 0 ≤ h * α from hn), max_eq_left (show 0 ≤ h * α from hn)]
    constructor
    · intro w
      simpa only [sub_add_eq_add_sub] using sub_le_sub_right (add_le_add (le_refl b) (hm.1 w)) q
    · obtain ⟨w, hw⟩ := hm.2
      exact ⟨w, by simpa only [sub_add_eq_add_sub] using congrArg (fun z : ℝ => b + z - q) hw.symm⟩

/-- For fixed selected price coordinates, experts share the decision vertices;
their auxiliary nodes are disjoint. Nonnegative weights scale all capacities
and affine constants. The displayed minimum is attained, for real inputs. -/
theorem oneSignMarket_subset_min_cut (experts : Finset E) (slots : E → Finset O)
    (bid : E → O → ℝ) (coord : E → O → Option C) (h weight : E → ℝ)
    (hw : ∀ e ∈ experts, 0 ≤ weight e) (y : C → ℝ) (S : Set C) (α : ℝ) :
    let u := oneSignMarket experts slots bid coord h weight (marketSubsetShift S y α)
    let cap := fun (choice : E → ℝ → Prop) => ∑ e ∈ experts, weight e *
      oneSignExpertCut (slots e) (bid e) (coord e) (h e) y S α (choice e)
    (∀ choice, u ≤ cap choice) ∧ ∃ choice, u = cap choice := by
  dsimp only [oneSignMarket]
  have hmin (e : E) := oneSignExpert_subset_min_cut (slots e) (bid e) (coord e) (h e) y S α
  constructor
  · intro w
    exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ((hmin e).1 (w e)) (hw e he)
  · let w := fun e => Classical.choose (hmin e).2
    exact ⟨w, Finset.sum_congr rfl fun e _ => congrArg (weight e * ·) (Classical.choose_spec (hmin e).2)⟩

end
end LPBounds
