import Mathlib.Data.Nat.Basic

/-! Fixed quote lists with a branch for each group-local feedback mask. The
state at each prefix includes any live, parked, and returned accounts needed
by the next transition. Prices used to build such a tree are supplied in
advance. The next adaptive price can be read from the selected group states. -/

namespace LPBounds

/-- Every prefix stores its ledger. Only a nonterminal prefix has children. -/
inductive QuoteLookahead22 (Mask State : Type*) where
  | leaf (state : State)
  | fork (state : State) (children : Mask → QuoteLookahead22 Mask State)

/-- Precompute group states for all feedback restrictions on the fixed quotes. -/
def buildLookahead22 {Q M W : Type*} (step : Q → M → W → W) :
    List Q → W → QuoteLookahead22 M W
  | [], w => .leaf w
  | q :: qs, w => .fork w (fun m => buildLookahead22 step qs (step q m w))

/-- Reading too far is explicit. Reading an empty suffix returns the stored
prefix ledger, including at an internal node. -/
def selectLookahead22 {M W : Type*} : List M → QuoteLookahead22 M W → Option W
  | [], .leaf w => some w
  | [], .fork w _ => some w
  | _ :: _, .leaf _ => none
  | m :: ms, .fork _ children => selectLookahead22 ms (children m)

/-- Feedback arriving at any prefix selects exactly the directly settled
ledger. The rest of the precomputed quote list need never materialize. -/
theorem lookahead22_prefix {Q M W : Type*} (step : Q → M → W → W)
    (events : List (Q × M)) (future : List Q) (w : W) :
    selectLookahead22 (events.map Prod.snd)
        (buildLookahead22 step (events.map Prod.fst ++ future) w) =
      some (events.foldl (fun acc e => step e.1 e.2 acc) w) := by
  induction events generalizing w with
  | nil => cases future <;> rfl
  | cons e events ih => exact ih (step e.1 e.2 w)

private theorem lookahead22_project_fold {I Q F : Type*} {M W : I → Type*}
    (step : (i : I) → Q → M i → W i → W i) (mask : (i : I) → Q → F → M i)
    (events : List (Q × F)) (w : (i : I) → W i) (i : I) :
    ((events.map fun e => (e.1, mask i e.1 e.2)).foldl
        (fun acc e => step i e.1 e.2 acc) (w i)) =
      (events.foldl (fun acc e j => step j e.1 (mask j e.1 e.2) (acc j)) w) i := by
  induction events generalizing w with
  | nil => rfl
  | cons e es ih => exact ih (fun j => step j e.1 (mask j e.1 e.2) (w j))

/-- A single realized global feedback is restricted separately by each group.
Reassembling those paths gives the exact pool, even with group-dependent
state and mask types. No global-mask tree is needed to select the pool. -/
theorem lookahead22_all_groups {I Q F : Type*} {M W : I → Type*}
    (step : (i : I) → Q → M i → W i → W i) (mask : (i : I) → Q → F → M i)
    (events : List (Q × F)) (future : List Q) (w : (i : I) → W i) :
    (fun i => selectLookahead22 (events.map fun e => mask i e.1 e.2)
      (buildLookahead22 (step i) (events.map Prod.fst ++ future) (w i))) =
      (fun i => some ((events.foldl
        (fun acc e j => step j e.1 (mask j e.1 e.2) (acc j)) w) i)) := by
  funext i
  rw [← lookahead22_project_fold step mask events w i]
  simpa [List.map_map, Function.comp_def] using
    lookahead22_prefix (step i) (events.map fun e => (e.1, mask i e.1 e.2)) future (w i)

/-- Any deterministic global pricing rule sees exactly the directly settled
pool when it reads a selected prefix. Its output may supply a new quote after
the end of the fixed precomputation window. -/
theorem lookahead22_next_price {I Q F P : Type*} {M W : I → Type*}
    (step : (i : I) → Q → M i → W i → W i) (mask : (i : I) → Q → F → M i)
    (events : List (Q × F)) (future : List Q) (w selected : (i : I) → W i)
    (quote : ((i : I) → W i) → P)
    (hread : ∀ i, selectLookahead22 (events.map fun e => mask i e.1 e.2)
      (buildLookahead22 (step i) (events.map Prod.fst ++ future) (w i)) =
        some (selected i)) :
    quote selected = quote (events.foldl
      (fun acc e j => step j e.1 (mask j e.1 e.2) (acc j)) w) := by
  apply congrArg quote
  funext i
  exact Option.some.inj ((hread i).symm.trans
    (congrFun (lookahead22_all_groups step mask events future w) i))

/-- A job receives at most one quantum when a new physical quote reports.
Finishing mid-quantum leaves the unused part unspent. -/
def quoteWorkLeft22 (job quantum : ℕ) : ℕ → ℕ
  | 0 => job
  | n+1 => quoteWorkLeft22 job quantum n - quantum

def quoteWorkSpent22 (job quantum n : ℕ) : ℕ :=
  job - quoteWorkLeft22 job quantum n

theorem lookahead22_work_left (job quantum n : ℕ) :
    quoteWorkLeft22 job quantum n = job - n*quantum := by
  induction n with
  | zero => simp [quoteWorkLeft22]
  | succ n ih => simp [quoteWorkLeft22, ih, Nat.sub_sub, Nat.succ_mul]

/-- Work at *every* successful or aborted prefix is exactly the available
budget capped by the size of the job. -/
theorem lookahead22_prefix_spent (job quantum n : ℕ) :
    quoteWorkSpent22 job quantum n = min job (n*quantum) := by
  rw [quoteWorkSpent22, lookahead22_work_left]
  omega

/-- A single report performs at most one quantum, including the final one. -/
theorem lookahead22_tick (job quantum n : ℕ) :
    quoteWorkSpent22 job quantum (n+1) - quoteWorkSpent22 job quantum n ≤ quantum := by
  rw [lookahead22_prefix_spent, lookahead22_prefix_spent, Nat.succ_mul]
  omega

/-- A complete window discharges the job. An interruption in any prefix
only accrues work for the reports actually received. -/
theorem lookahead22_deadline (job quantum horizon : ℕ) (h : job ≤ horizon*quantum) :
    quoteWorkLeft22 job quantum horizon = 0 ∧
      quoteWorkSpent22 job quantum horizon = job ∧
      ∀ n, quoteWorkSpent22 job quantum n ≤ n*quantum := by
  refine ⟨?_, ?_, ?_⟩
  · exact (lookahead22_work_left ..).trans (Nat.sub_eq_zero_of_le h)
  · rw [lookahead22_prefix_spent, min_eq_left h]
  · intro n
    rw [lookahead22_prefix_spent]
    exact min_le_right ..

end LPBounds
