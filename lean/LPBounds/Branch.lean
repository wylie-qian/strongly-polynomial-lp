import Mathlib.Topology.Algebra.Ring.Real

/-! Finite adaptive real comparisons admit a common execution path on a
nonempty open set. The proof allows totalized real division. -/

namespace LPBounds

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Continuous atoms include the coordinate projections of a finite real input. -/
inductive BranchExpr (X : Type*) [TopologicalSpace X] where
  | const (r : ℝ)
  | atom (f : X → ℝ) (hf : Continuous f)
  | add (f g : BranchExpr X)
  | sub (f g : BranchExpr X)
  | mul (f g : BranchExpr X)
  | div (f g : BranchExpr X)

def BranchExpr.eval : BranchExpr X → X → ℝ
  | .const r, _ => r
  | .atom f _, x => f x
  | .add f g, x => f.eval x + g.eval x
  | .sub f g, x => f.eval x - g.eval x
  | .mul f g, x => f.eval x * g.eval x
  | .div f g, x => f.eval x / g.eval x

private def RegularOnOpens (f : X → ℝ) : Prop :=
  ∀ (U : Set X), IsOpen U → U.Nonempty →
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ContinuousOn f V

private theorem common_regular {f g : X → ℝ}
    (rf : RegularOnOpens f) (rg : RegularOnOpens g)
    (U : Set X) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ContinuousOn f V ∧ ContinuousOn g V := by
  obtain ⟨W, hWo, hWn, hWU, hf⟩ := rf U ho hn
  obtain ⟨V, hVo, hVn, hVW, hg⟩ := rg W hWo hWn
  exact ⟨V, hVo, hVn, hVW.trans hWU, hf.mono hVW, hg⟩

private theorem BranchExpr.eval_regular (e : BranchExpr X) : RegularOnOpens e.eval := by
  induction e with
  | const r =>
    intro U ho hn
    exact ⟨U, ho, hn, Set.Subset.rfl, continuousOn_const⟩
  | atom f hc =>
    intro U ho hn
    exact ⟨U, ho, hn, Set.Subset.rfl, hc.continuousOn⟩
  | add f g ihf ihg =>
    intro U ho hn
    obtain ⟨V, hVo, hVn, hVU, hf, hg⟩ := common_regular ihf ihg U ho hn
    exact ⟨V, hVo, hVn, hVU, hf.add hg⟩
  | sub f g ihf ihg =>
    intro U ho hn
    obtain ⟨V, hVo, hVn, hVU, hf, hg⟩ := common_regular ihf ihg U ho hn
    exact ⟨V, hVo, hVn, hVU, hf.sub hg⟩
  | mul f g ihf ihg =>
    intro U ho hn
    obtain ⟨V, hVo, hVn, hVU, hf, hg⟩ := common_regular ihf ihg U ho hn
    exact ⟨V, hVo, hVn, hVU, hf.mul hg⟩
  | div f g ihf ihg =>
    intro U ho hn
    obtain ⟨V, hVo, hVn, hVU, hf, hg⟩ := common_regular ihf ihg U ho hn
    by_cases hex : ∃ x ∈ V, g.eval x ≠ 0
    · obtain ⟨x, hx, hnz⟩ := hex
      let W := V ∩ g.eval ⁻¹' ({0}ᶜ : Set ℝ)
      have hWV : W ⊆ V := Set.inter_subset_left
      have hWo : IsOpen W := hg.isOpen_inter_preimage hVo isClosed_singleton.isOpen_compl
      exact ⟨W, hWo, ⟨x, hx, hnz⟩, hWV.trans hVU,
        (hf.mono hWV).div (hg.mono hWV) (fun _ hy => hy.2)⟩
    · refine ⟨V, hVo, hVn, hVU, (continuousOn_const (c := (0 : ℝ))).congr ?_⟩
      intro x hx
      have hz : g.eval x = 0 := by
        by_contra h
        exact hex ⟨x, hx, h⟩
      simp [BranchExpr.eval, hz]

theorem BranchExpr.exists_open_continuous (e : BranchExpr X) {U : Set X}
    (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ContinuousOn e.eval V :=
  e.eval_regular U ho hn

private def branchSign (r : ℝ) : Ordering :=
  if r < 0 then .lt else if 0 < r then .gt else .eq

private theorem exists_open_sign (e : BranchExpr X) {U : Set X}
    (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ (V : Set X) (s : Ordering), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ x ∈ V, branchSign (e.eval x) = s := by
  obtain ⟨W, hWo, hWn, hWU, hc⟩ := e.exists_open_continuous ho hn
  by_cases hneg : ∃ x ∈ W, e.eval x < 0
  · obtain ⟨x, hx, hlt⟩ := hneg
    refine ⟨W ∩ e.eval ⁻¹' Set.Iio 0, .lt, hc.isOpen_inter_preimage hWo isOpen_Iio,
      ⟨x, hx, hlt⟩, Set.inter_subset_left.trans hWU, ?_⟩
    intro x hs
    have h : e.eval x < 0 := hs.2
    simp [branchSign, h]
  · by_cases hpos : ∃ x ∈ W, 0 < e.eval x
    · obtain ⟨x, hx, hgt⟩ := hpos
      refine ⟨W ∩ e.eval ⁻¹' Set.Ioi 0, .gt, hc.isOpen_inter_preimage hWo isOpen_Ioi,
        ⟨x, hx, hgt⟩, Set.inter_subset_left.trans hWU, ?_⟩
      intro x hs
      have h : 0 < e.eval x := hs.2
      simp [branchSign, h, not_lt_of_ge h.le]
    · refine ⟨W, .eq, hWo, hWn, hWU, ?_⟩
      intro x hx
      have hn' : ¬ e.eval x < 0 := fun h => hneg ⟨x, hx, h⟩
      have hp' : ¬ 0 < e.eval x := fun h => hpos ⟨x, hx, h⟩
      simp [branchSign, hn', hp']

inductive BranchTree (X : Type*) [TopologicalSpace X] (L : Type*) where
  | leaf (p : L)
  | test (guard : BranchExpr X) (lt eq gt : BranchTree X L)

variable {L : Type*}

def BranchTree.eval : BranchTree X L → X → L
  | .leaf p, _ => p
  | .test guard lt eq gt, x =>
    match branchSign (guard.eval x) with
    | .lt => lt.eval x
    | .eq => eq.eval x
    | .gt => gt.eval x

def BranchTree.HasLeaf : BranchTree X L → L → Prop
  | .leaf p, q => p = q
  | .test _ lt eq gt, q => lt.HasLeaf q ∨ eq.HasLeaf q ∨ gt.HasLeaf q

/-- On an open part of any promised open domain, an actual leaf is selected
for all inputs. The leaf carries any desired output program and cost metadata. -/
theorem BranchTree.exists_open_leaf (tree : BranchTree X L) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (p : L) (V : Set X), tree.HasLeaf p ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ x ∈ V, tree.eval x = p := by
  induction tree generalizing U with
  | leaf p =>
    exact ⟨p, U, rfl, hU, hne, Set.Subset.rfl, fun _ _ => rfl⟩
  | test guard lt eq gt ihlt iheq ihgt =>
    obtain ⟨W, s, hWo, hWn, hWU, hsign⟩ := exists_open_sign guard hU hne
    cases s with
    | lt =>
      obtain ⟨p, V, hp, hVo, hVn, hVW, hev⟩ := ihlt hWo hWn
      refine ⟨p, V, Or.inl hp, hVo, hVn, hVW.trans hWU, ?_⟩
      intro x hx
      simpa only [eval, hsign x (hVW hx)] using hev x hx
    | eq =>
      obtain ⟨p, V, hp, hVo, hVn, hVW, hev⟩ := iheq hWo hWn
      refine ⟨p, V, Or.inr (Or.inl hp), hVo, hVn, hVW.trans hWU, ?_⟩
      intro x hx
      simpa only [eval, hsign x (hVW hx)] using hev x hx
    | gt =>
      obtain ⟨p, V, hp, hVo, hVn, hVW, hev⟩ := ihgt hWo hWn
      refine ⟨p, V, Or.inr (Or.inr hp), hVo, hVn, hVW.trans hWU, ?_⟩
      intro x hx
      simpa only [eval, hsign x (hVW hx)] using hev x hx

end
end LPBounds
