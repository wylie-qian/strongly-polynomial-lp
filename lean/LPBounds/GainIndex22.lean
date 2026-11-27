import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Option
import Mathlib.Data.Int.Basic

/-! A settled menu pays the least feedback among its maximum-utility options.
For a fixed returned feedback vector, one oriented comparison per pair with
different feedback determines the payment, including all boundary ties. -/

namespace LPBounds

variable {I U G : Type*} [LinearOrder U] [LinearOrder G]

/-- The utility maximizers in a nonempty finite menu. -/
def winningOptions22 (s : Finset I) (hs : s.Nonempty) (u : I → U) : Finset I :=
  s.filter fun i => u i = s.sup' hs u

private theorem winningOptions22_nonempty (s : Finset I) (hs : s.Nonempty) (u : I → U) :
    (winningOptions22 s hs u).Nonempty := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs u
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩

/-- The feedback paid by a menu with pessimistic settlement of utility ties. -/
def worstWinnerGain22 (s : Finset I) (hs : s.Nonempty) (u : I → U) (a : I → G) : G :=
  (winningOptions22 s hs u).inf' (winningOptions22_nonempty s hs u) a

/-- All utility winners meet the target iff some option meeting it strictly
beats every option below it. The strict test assigns a boundary tie to the
lower feedback. Neither direction compares two options on the same side. -/
theorem gainIndex22_atLeast_iff (s : Finset I) (hs : s.Nonempty) (u : I → U)
    (a : I → G) (t : G) :
    t ≤ worstWinnerGain22 s hs u a ↔
      ∃ i ∈ s, t ≤ a i ∧ ∀ j ∈ s, a j < t → u j < u i := by
  change t ≤ (winningOptions22 s hs u).inf' _ a ↔ _
  rw [Finset.le_inf'_iff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := winningOptions22_nonempty s hs u
    obtain ⟨his, himax⟩ := Finset.mem_filter.mp hi
    refine ⟨i, his, h i hi, ?_⟩
    intro j hj hjlow
    have hne : u j ≠ s.sup' hs u := fun heq =>
      (not_le_of_gt hjlow) (h j (Finset.mem_filter.mpr ⟨hj, heq⟩))
    exact himax ▸ lt_of_le_of_ne (Finset.le_sup' u hj) hne
  · rintro ⟨i, hi, _, hdom⟩ j hj
    obtain ⟨hjs, hjmax⟩ := Finset.mem_filter.mp hj
    apply le_of_not_gt
    intro hbad
    exact (not_lt_of_ge (hjmax ▸ Finset.le_sup' u hi)) (hdom j hjs hbad)

/-- The complementary test is weak. A slot with sufficiently low feedback
may tie a better-feedback slot and still determine the settlement. -/
theorem gainIndex22_atMost_iff (s : Finset I) (hs : s.Nonempty) (u : I → U)
    (a : I → G) (t : G) :
    worstWinnerGain22 s hs u a ≤ t ↔
      ∃ i ∈ s, a i ≤ t ∧ ∀ j ∈ s, t < a j → u j ≤ u i := by
  constructor
  · intro h
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' (winningOptions22_nonempty s hs u) a
    obtain ⟨his, himax⟩ := Finset.mem_filter.mp hi
    exact ⟨i, his, heq ▸ h, fun j hj _ => himax ▸ Finset.le_sup' u hj⟩
  · rintro ⟨i, hi, hlow, hdom⟩
    obtain ⟨j, hj⟩ := winningOptions22_nonempty s hs u
    obtain ⟨hjs, hjmax⟩ := Finset.mem_filter.mp hj
    rcases le_or_gt (a j) t with h | h
    · exact (Finset.inf'_le a hj).trans h
    · have himax : u i = s.sup' hs u :=
        le_antisymm (Finset.le_sup' u hi) (hjmax ▸ hdom j hjs h)
      exact (Finset.inf'_le a (show i ∈ winningOptions22 s hs u from
        Finset.mem_filter.mpr ⟨hi, himax⟩)).trans hlow

/-- Exact support test for one feedback value. A witness may ignore every
option with its own feedback, and the two orientations treat ties oppositely. -/
theorem gainIndex22_payoff_iff (s : Finset I) (hs : s.Nonempty) (u : I → U)
    (a : I → G) (t : G) :
    worstWinnerGain22 s hs u a = t ↔
      ∃ i ∈ s, a i = t ∧ (∀ j ∈ s, a j < t → u j < u i) ∧
        (∀ j ∈ s, t < a j → u j ≤ u i) := by
  constructor
  · intro h
    obtain ⟨i, hi, hp⟩ := Finset.exists_mem_eq_inf' (winningOptions22_nonempty s hs u) a
    obtain ⟨his, himax⟩ := Finset.mem_filter.mp hi
    refine ⟨i, his, hp.symm.trans h, ?_, fun j hj _ => himax ▸ Finset.le_sup' u hj⟩
    intro j hj hlow
    have hne : u j ≠ s.sup' hs u := by
      intro heq
      have hwin : j ∈ winningOptions22 s hs u := Finset.mem_filter.mpr ⟨hj, heq⟩
      exact (not_le_of_gt hlow) (h ▸ Finset.inf'_le a hwin)
    exact himax ▸ lt_of_le_of_ne (Finset.le_sup' u hj) hne
  · rintro ⟨i, hi, hpay, hl, hh⟩
    exact le_antisymm ((gainIndex22_atMost_iff s hs u a t).mpr ⟨i, hi, hpay.le, hh⟩)
      ((gainIndex22_atLeast_iff s hs u a t).mpr ⟨i, hi, hpay.ge, hl⟩)

/-- Agreement on the strict test from every worse-feedback option to every
better-feedback option gives identical settlement for two utility profiles. -/
theorem gainIndex22_cross_gains (s : Finset I) (hs : s.Nonempty) (a : I → G)
    (u v : I → U)
    (hc : ∀ i ∈ s, ∀ j ∈ s, a j < a i → (u j < u i ↔ v j < v i)) :
    worstWinnerGain22 s hs u a = worstWinnerGain22 s hs v a := by
  have transport (f g : I → U)
      (h : ∀ i ∈ s, ∀ j ∈ s, a j < a i → f j < f i → g j < g i) :
      worstWinnerGain22 s hs f a ≤ worstWinnerGain22 s hs g a := by
    obtain ⟨i, hi, hpaid, hdom⟩ := (gainIndex22_atLeast_iff s hs f a _).mp le_rfl
    exact (gainIndex22_atLeast_iff s hs g a _).mpr
      ⟨i, hi, hpaid, fun j hj hlow =>
        h i hi j hj (lt_of_lt_of_le hlow hpaid) (hdom j hj hlow)⟩
  exact le_antisymm (transport u v fun i hi j hj h => (hc i hi j hj h).mp)
    (transport v u fun i hi j hj h => (hc i hi j hj h).mpr)

/-- Along a prescribed history, a ledger that uses only the returned gain at
each update has the same terminal state on the entire cross-comparison cell.
The history may be empty and may contain repeated prices or tied scores. -/
theorem gainIndex22_history_eq {T W : Type*} (s : Finset I) (hs : s.Nonempty)
    (a : T → I → G) (u v : T → I → U) (update : T → G → W → W)
    (hc : ∀ e i, i ∈ s → ∀ j ∈ s, a e j < a e i → (u e j < u e i ↔ v e j < v e i))
    (events : List T) (initial : W) :
    events.foldl (fun w e => update e (worstWinnerGain22 s hs (u e) (a e)) w) initial =
      events.foldl (fun w e => update e (worstWinnerGain22 s hs (v e) (a e)) w) initial := by
  induction events generalizing initial with
  | nil => rfl
  | cons e events ih =>
    simp only [List.foldl_cons, gainIndex22_cross_gains s hs (a e) (u e) (v e) (hc e)]
    exact ih _

/-- With the zero-utility, zero-feedback outside option included, a positive
settlement requires a positive-utility slot strictly ahead of every slot
with nonpositive feedback. A tie with the outside option pays at most zero. -/
theorem gainIndex22_outside_positive (s : Finset I) (u a : I → ℤ) :
    1 ≤ worstWinnerGain22 (Finset.insertNone s) Finset.insertNone_nonempty
        (fun i => i.elim 0 u) (fun i => i.elim 0 a) ↔
      ∃ i ∈ s, 1 ≤ a i ∧ 0 < u i ∧ ∀ j ∈ s, a j < 1 → u j < u i := by
  rw [gainIndex22_atLeast_iff]
  constructor
  · rintro ⟨_ | i, hi, ha, hdom⟩
    · exact (by decide : ¬ (1 : ℤ) ≤ 0).elim ha
    · exact ⟨i, Finset.some_mem_insertNone.mp hi, ha,
        hdom none Finset.none_mem_insertNone (show (0 : ℤ) < 1 by decide),
        fun j hj hlow => hdom (some j) (Finset.some_mem_insertNone.mpr hj) hlow⟩
  · rintro ⟨i, hi, ha, hpos, hdom⟩
    refine ⟨some i, Finset.some_mem_insertNone.mpr hi, ha, ?_⟩
    rintro (_ | j) hj hlow
    · exact hpos
    · exact hdom j (Finset.some_mem_insertNone.mp hj) hlow

/-- Integer utilities turn the strict comparison into a single oriented
threshold in the expert's two bids. -/
theorem gainIndex22_integer_cut (goodBid badBid goodPrice badPrice : ℤ) :
    badBid - badPrice < goodBid - goodPrice ↔
      goodPrice - badPrice + 1 ≤ goodBid - badBid := by
  omega

end LPBounds
