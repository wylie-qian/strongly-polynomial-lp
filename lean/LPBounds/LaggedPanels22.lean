import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Delayed publication of wealth summaries and chronological background replay.
A multiplier `F t` is the return of probe number `t+1` on the fixed realized
price history. `C t` is the canonical immediately compressed wealth after
exactly `t` completed probes of one expert. -/

namespace LPBounds
noncomputable section
open scoped BigOperators

/-- Product of the next `n` uncompressed probe returns. -/
def lag22Returns (F : ℕ → ℝ) (start : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => lag22Returns F start n * F (start+n)

theorem lag22_returns_nonneg (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t) (s n : ℕ) :
    0 ≤ lag22Returns F s n := by
  induction n with
  | zero => simp [lag22Returns]
  | succ n ih => exact mul_nonneg ih (hF _)

theorem lag22_returns_append (F : ℕ → ℝ) (s a b : ℕ) :
    lag22Returns F s (a+b) = lag22Returns F s a * lag22Returns F (s+a) b := by
  induction b with
  | zero => simp [lag22Returns]
  | succ b ih =>
    rw [Nat.add_succ, lag22Returns, ih, lag22Returns, Nat.add_assoc, mul_assoc]

/-- Any published prefix followed by actual uncompressed returns dominates
    the canonical immediate publication at the same present time. -/
theorem lag22_live_dominates (C F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hstep : ∀ t, C (t+1) ≤ C t * F t) (s n : ℕ) :
    C (s+n) ≤ C s * lag22Returns F s n := by
  induction n with
  | zero => simp [lag22Returns]
  | succ n ih =>
    calc
      C (s+(n+1)) ≤ C (s+n)*F (s+n) := hstep (s+n)
      _ ≤ (C s*lag22Returns F s n)*F (s+n) := mul_le_mul_of_nonneg_right ih (hF _)
      _ = _ := by rw [lag22Returns, mul_assoc]

/-- Publishing a later canonical snapshot and replaying the same suffix can
    only debit this expert. The suffix can include more than two probes. -/
theorem lag22_publication_debits (C F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hstep : ∀ t, C (t+1) ≤ C t * F t) (s advance suffix : ℕ) :
    C (s+advance) * lag22Returns F (s+advance) suffix ≤
      C s * lag22Returns F s (advance+suffix) := by
  rw [lag22_returns_append, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lag22_live_dominates C F hF hstep s advance)
    (lag22_returns_nonneg F hF _ _)

/-- At the end of two probes beyond the new snapshot, switching from a
    two-probe-older snapshot cannot create capital. -/
theorem lag22_two_probe_swap (C F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hstep : ∀ t, C (t+1) ≤ C t * F t) (h : ℕ) :
    C (h+2)*F (h+2)*F (h+3) ≤ C h*F h*F (h+1)*F (h+2)*F (h+3) := by
  simpa [lag22Returns, mul_assoc] using lag22_publication_debits C F hF hstep h 2 2

/-- At every complete prefix the lagged wealth keeps the canonical loss
    allowance at that exact prefix. An interrupted child may already have
    applied any nonnegative unit investment or parked-account multiplier. -/
theorem lag22_interrupted_budget (C F E : ℕ → ℝ) (initial : ℝ) (hF : ∀ t, 0 ≤ F t)
    (hstep : ∀ t, C (t+1) ≤ C t * F t)
    (hbudget : ∀ t, initial * lag22Returns F 0 t * Real.exp (-E t) ≤ C t)
    (s n : ℕ) {account : ℝ} (hp : 0 ≤ account) :
    initial * lag22Returns F 0 (s+n) * Real.exp (-E (s+n)) * account ≤
      C (s+n) * account ∧
    C (s+n) * account ≤ C s * lag22Returns F s n * account :=
  ⟨mul_le_mul_of_nonneg_right (hbudget (s+n)) hp,
   mul_le_mul_of_nonneg_right (lag22_live_dominates C F hF hstep s n) hp⟩

/-- Every nonnegative analysis distribution pays at least its canonical
    terminal log bonus when the market is still using a lagged snapshot. -/
theorem lag22_bonus_charge {I : Type*} (s : Finset I) (π κ canonical live : I → ℝ)
    (hπ : ∀ i ∈ s, 0 ≤ π i) (hκ : ∀ i ∈ s, 0 ≤ κ i)
    (hn : ∀ i ∈ s, 0 ≤ canonical i) (hle : ∀ i ∈ s, canonical i ≤ live i) :
    (∑ i ∈ s, π i * Real.log (1+κ i*canonical i)) ≤
      ∑ i ∈ s, π i * Real.log (1+κ i*live i) := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hπ i hi)
  have hpos : 0 < 1+κ i*canonical i := by
    linarith only [mul_nonneg (hκ i hi) (hn i hi)]
  exact Real.log_le_log hpos (add_le_add (le_refl 1)
    (mul_le_mul_of_nonneg_left (hle i hi) (hκ i hi)))

/-- A failed root would exceed the wealth cap already at the canonical
    balances. The same cap at the live balances excludes failure. -/
theorem lag22_root_success {I : Type*} (s : Finset I) (π κ canonical live : I → ℝ)
    (hπ : ∀ i ∈ s, 0 ≤ π i) (hκ : ∀ i ∈ s, 0 ≤ κ i)
    (hn : ∀ i ∈ s, 0 ≤ canonical i) (hle : ∀ i ∈ s, canonical i ≤ live i)
    (failed : Prop) (cap : ℝ)
    (hlower : failed → cap < ∑ i ∈ s, π i * Real.log (1+κ i*canonical i))
    (hcap : ∑ i ∈ s, π i * Real.log (1+κ i*live i) ≤ cap) : ¬ failed := by
  intro hf
  exact (not_lt_of_ge ((lag22_bonus_charge s π κ canonical live hπ hκ hn hle).trans hcap))
    (hlower hf)

/-- `L` events were buffered in the preceding probe. In each new settlement
    replay at most two chronological events that have already arrived. -/
def lag22Replayed (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => min (lag22Replayed L m + 2) (L+(m+1))

/-- Before and after any new arrival replay uses only available events. -/
theorem lag22_replay_available (L m : ℕ) : lag22Replayed L m ≤ L+m := by
  cases m with
  | zero => simp [lag22Replayed]
  | succ m => exact min_le_right _ _

/-- Two old or newly arrived events are available on every settlement up
    to and including the final one. -/
theorem lag22_replay_rate (L m : ℕ) (hm : m ≤ L) : lag22Replayed L m = 2*m := by
  induction m with
  | zero => simp [lag22Replayed]
  | succ m ih =>
    rw [lag22Replayed, ih (by omega), min_eq_left (by omega)]
    omega

/-- If a replayed event belongs to the new probe, its zero-based local index
    is strictly below the number of new events already received. -/
theorem lag22_replay_has_dependency (L m j : ℕ) (hj : j < lag22Replayed L m) :
    j < L ∨ (L ≤ j ∧ j-L < m) := by
  have h := lag22_replay_available L m
  omega

/-- The full pair of probes is caught up exactly at the final arrival. With
    a nonempty probe, the last event could not have been replayed earlier. -/
theorem lag22_replay_caught_up (L : ℕ) (hL : 0 < L) :
    lag22Replayed L L = 2*L ∧
    (∀ m < L, lag22Replayed L m ≤ 2*L-2) ∧
    (∀ m, 2*L - 1 < lag22Replayed L m → L ≤ m) := by
  refine ⟨lag22_replay_rate L L le_rfl, ?_, ?_⟩
  · intro m hm
    rw [lag22_replay_rate L m (by omega)]
    omega
  · intro m hl
    have h := lag22_replay_available L m
    omega

end
end LPBounds
