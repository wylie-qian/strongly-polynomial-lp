import LPBounds.Rational

/-! An explicit finite unfolding for algorithms whose fuel bound is promised
only on rational inputs. Off-promise runs may exceed that bound. -/
namespace LPBounds
noncomputable section

variable {X σ L : Type*} [TopologicalSpace X]

def unfoldRun (step : σ → TerminalStep X σ L) (fallback : L) :
    ℕ → σ → BranchTree X L
  | 0, _ => .leaf fallback
  | k + 1, s =>
    match step s with
    | .done p => .leaf p
    | .test e next => .test e (unfoldRun step fallback k (next .lt))
        (unfoldRun step fallback k (next .eq)) (unfoldRun step fallback k (next .gt))

private def outcomeSign (e : BranchExpr X) (d : X) : Ordering :=
  if e.eval d < 0 then .lt else if 0 < e.eval d then .gt else .eq

private theorem sign_eq (e : BranchExpr X) (d : X) : e.outcome d = outcomeSign e d := by
  change (match outcomeSign e d with | .lt => Ordering.lt | .eq => .eq | .gt => .gt) = _
  cases outcomeSign e d <;> rfl

theorem unfoldRun_eval (step : σ → TerminalStep X σ L) (fallback : L)
    (k : ℕ) (s : σ) (d : X) :
    (unfoldRun step fallback k s).eval d = (runFor step k s d).getD fallback := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | done p => simp [unfoldRun, runFor, h, BranchTree.eval]
    | test e next =>
      simp only [unfoldRun, runFor, h, sign_eq]
      change (match outcomeSign e d with
        | .lt => (unfoldRun step fallback k (next .lt)).eval d
        | .eq => (unfoldRun step fallback k (next .eq)).eval d
        | .gt => (unfoldRun step fallback k (next .gt)).eval d) = _
      cases outcomeSign e d <;> apply ih

private theorem unfolded_leaf_property (step : σ → TerminalStep X σ L) {P : L → Prop}
    (f : L) (hf : P f) (hLeaf : ∀ s p, step s = .done p → P p)
    (k : ℕ) (s : σ) (p : L) (hp : (unfoldRun step f k s).HasLeaf p) : P p := by
  induction k generalizing s with
  | zero => exact (show f = p from hp) ▸ hf
  | succ k ih =>
    cases h : step s with
    | done q =>
      have he : q = p := by simpa [unfoldRun, h, BranchTree.HasLeaf] using hp
      exact he ▸ hLeaf s q h
    | test e next =>
      simp only [unfoldRun, h, BranchTree.HasLeaf] at hp
      rcases hp with hl | he | hg
      · exact ih _ hl
      · exact ih _ he
      · exact ih _ hg

/-- Fix the input dimensions. A uniform fuel bound on the positive rational
promise alone suffices. The witness is a rational input and an actually
returned regular leaf, and the result counts that leaf's own operations. -/
theorem layeredLP_rational_bounded_lower {m n : ℕ} {State : Type*}
    (step : State → TerminalStep (LPData m n) State (LPLeaf m n)) (start : State)
    (T : ℕ) (bias : ∀ s p, step s = .done p → continuousBiases p.code)
    (solves : ∀ q : QLPData m n, let d := realizeQLP q
      d ∈ positiveData m n → ∃ p, runFor step T start d = some p ∧
        regularRun d.2 p.code (fun _ => 0) d.1 ∧ IsGreatest (objectiveValues d) (p.value d)) :
    ∃ (q : QLPData m n) (p : LPLeaf m n), realizeQLP q ∈ positiveData m n ∧
      runFor step T start (realizeQLP q) = some p ∧ m * n ≤ binaryCost p.code := by
  let fallback : LPLeaf m n := ⟨[], 0⟩
  let tree := unfoldRun step fallback T start
  have heval (q : QLPData m n) (p : LPLeaf m n)
      (h : runFor step T start (realizeQLP q) = some p) : tree.eval (realizeQLP q) = p := by
    simp [tree, unfoldRun_eval, h]
  have hb : ∀ p, tree.HasLeaf p → continuousBiases p.code :=
    unfolded_leaf_property step fallback (by simp [fallback, continuousBiases]) bias T start
  obtain ⟨q, hq, cost⟩ := layeredLP_rational_sharp_lower tree hb
    (fun q hq => by
      obtain ⟨p, hp, hr, _⟩ := solves q hq
      simpa [heval q p hp] using hr)
    (fun q hq => by
      obtain ⟨p, hp, _, hc⟩ := solves q hq
      simpa [heval q p hp] using hc)
  obtain ⟨p, hp, _, _⟩ := solves q hq
  exact ⟨q, p, hq, hp, by simpa [heval q p hp] using cost⟩

end
end LPBounds
