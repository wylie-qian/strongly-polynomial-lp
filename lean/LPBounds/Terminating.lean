import LPBounds.Branch
import Mathlib.Topology.Baire.Lemmas

/-! Countably many real comparisons can be locally stabilized along any
finite terminating trace on a Baire input space. There is no uniform bound
on the number of comparisons in the termination hypothesis. -/

namespace LPBounds

noncomputable section

variable {X : Type*} [TopologicalSpace X] {σ L : Type*}

private def comparisonTree (e : BranchExpr X) : BranchTree X Ordering :=
  .test e (.leaf .lt) (.leaf .eq) (.leaf .gt)

/-- The outcome of comparing the evaluated expression with zero. -/
def BranchExpr.outcome (e : BranchExpr X) (x : X) : Ordering :=
  (comparisonTree e).eval x

private def stable (e : BranchExpr X) : Set X :=
  {x | ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, e.outcome y = e.outcome x}

private theorem stable_open (e : BranchExpr X) : IsOpen (stable e) := by
  apply isOpen_iff_forall_mem_open.2
  intro x hx
  obtain ⟨W, hWo, hxW, hc⟩ := hx
  refine ⟨W, ?_, hWo, hxW⟩
  intro y hy
  exact ⟨W, hWo, hy, fun z hz => (hc z hz).trans (hc y hy).symm⟩

private theorem stable_dense (e : BranchExpr X) : Dense (stable e) := by
  apply dense_iff_inter_open.2
  intro U hU hne
  obtain ⟨p, V, _, hVo, ⟨x, hx⟩, hVU, hc⟩ := (comparisonTree e).exists_open_leaf hU hne
  exact ⟨x, hVU hx, ⟨V, hVo, hx, fun y hy => (hc y hy).trans (hc x hx).symm⟩⟩

/-- A discrete control state can end with a payload or test an arithmetic
expression, moving to a new state according to the result. -/
inductive TerminalStep (X : Type*) [TopologicalSpace X] (σ L : Type*) where
  | done (p : L)
  | test (e : BranchExpr X) (next : Ordering → σ)

private def TerminalStep.guard : TerminalStep X σ L → BranchExpr X
  | .done _ => .const 0
  | .test e _ => e

/-- Execute a program with a fuel bound. A done instruction consumes one
unit of fuel; the payload can store the arithmetic program for its path. -/
def runFor (step : σ → TerminalStep X σ L) : Nat → σ → X → Option L
  | 0, _, _ => none
  | k+1, s, x =>
    match step s with
    | .done p => some p
    | .test e next => runFor step k (next (e.outcome x)) x

private theorem locally_same_run (step : σ → TerminalStep X σ L) (x : X)
    (hx : ∀ s, x ∈ stable (step s).guard) (k : Nat) (s : σ) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, runFor step k s y = runFor step k s x := by
  induction k generalizing s with
  | zero => exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩
  | succ k ih =>
    cases hstep : step s with
    | done p =>
      exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => by simp [runFor, hstep]⟩
    | test e next =>
      have hs : x ∈ stable e := by simpa only [hstep, TerminalStep.guard] using hx s
      obtain ⟨V, hVo, hxV, hsign⟩ := hs
      obtain ⟨W, hWo, hxW, hrun⟩ := ih (next (e.outcome x))
      refine ⟨V ∩ W, hVo.inter hWo, ⟨hxV, hxW⟩, ?_⟩
      intro y hy
      simpa only [runFor, hstep, hsign y hy.1] using hrun y hy.2

/-- A program terminating pointwise on an open domain of a Baire space
selects one common terminal payload in bounded time on an open subdomain.
Control states are countable; termination times may vary without bound. -/
theorem exists_open_terminal_run [BaireSpace X] [Countable σ]
    (step : σ → TerminalStep X σ L) (s₀ : σ) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty)
    (terminates : ∀ x ∈ U, ∃ (k : Nat) (p : L), runFor step k s₀ x = some p) :
    ∃ (k : Nat) (p : L) (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ x ∈ V, runFor step k s₀ x = some p := by
  have hd : Dense (⋂ s : σ, stable (step s).guard) :=
    dense_iInter_of_isOpen (fun s => stable_open (step s).guard)
      (fun s => stable_dense (step s).guard)
  obtain ⟨x, hxU, hstab⟩ := hd.inter_open_nonempty U hU hne
  obtain ⟨k, p, hdone⟩ := terminates x hxU
  obtain ⟨W, hWo, hxW, hrun⟩ := locally_same_run step x (Set.mem_iInter.1 hstab) k s₀
  exact ⟨k, p, U ∩ W, hU.inter hWo, ⟨x, hxU, hxW⟩, Set.inter_subset_left,
    fun y hy => (hrun y hy.2).trans hdone⟩

/-- A comparison history records the newest decision first. -/
private def stateAt (step : σ → TerminalStep X σ L) (s₀ : σ) : List Ordering → σ
  | [] => s₀
  | r :: rs =>
    let prior := stateAt step s₀ rs
    match step prior with
    | .done _ => prior
    | .test _ next => next r

private def tracedStep (step : σ → TerminalStep X σ L) (s₀ : σ)
    (rs : List Ordering) : TerminalStep X (List Ordering) L :=
  match step (stateAt step s₀ rs) with
  | .done p => .done p
  | .test e _ => .test e (fun r => r :: rs)

private theorem runFor_tracedStep (step : σ → TerminalStep X σ L) (s₀ : σ)
    (k : Nat) (rs : List Ordering) (x : X) :
    runFor (tracedStep step s₀) k rs x = runFor step k (stateAt step s₀ rs) x := by
  induction k generalizing rs with
  | zero => rfl
  | succ k ih =>
    cases hs : step (stateAt step s₀ rs) with
    | done p => simp [runFor, tracedStep, hs]
    | test e next => simp [runFor, tracedStep, hs, ih, stateAt]

/-- The set of all syntactic histories is countable even if the type of
program states is arbitrarily large. -/
theorem exists_open_terminal_run_of_traces [BaireSpace X]
    (step : σ → TerminalStep X σ L) (s₀ : σ) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty)
    (terminates : ∀ x ∈ U, ∃ (k : Nat) (p : L), runFor step k s₀ x = some p) :
    ∃ (k : Nat) (p : L) (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ x ∈ V, runFor step k s₀ x = some p := by
  have hterm : ∀ x ∈ U, ∃ (k : Nat) (p : L), runFor (tracedStep step s₀) k [] x = some p := by
    intro x hx
    obtain ⟨k, p, hp⟩ := terminates x hx
    exact ⟨k, p, (runFor_tracedStep step s₀ k [] x).trans hp⟩
  obtain ⟨k, p, V, hVo, hVn, hVU, hsame⟩ :=
    exists_open_terminal_run (tracedStep step s₀) [] hU hne hterm
  exact ⟨k, p, V, hVo, hVn, hVU,
    fun x hx => (runFor_tracedStep step s₀ k [] x).symm.trans (hsame x hx)⟩

end
end LPBounds
