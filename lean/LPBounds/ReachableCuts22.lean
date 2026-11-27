import Mathlib.Data.Finset.Basic
import Mathlib.Order.Basic
/-! A finite menu may keep the highest bid in every class of coordinates
with identical observed prices and feedback. Comparisons between options of
the same payoff can also be omitted when settling the worst tie. -/

namespace LPBounds

/-- Worst-tie payoff clears a cutoff precisely when a good option strictly beats every bad one. -/
theorem reachable_gain_cutoff {I A B : Type*} [LinearOrder A] [LinearOrder B]
    (s : Finset I) (score : I → A) (pay : I → B) (top : I) (t : B)
    (htop : top ∈ s) (hmax : ∀ i ∈ s, score i ≤ score top) :
    (∀ i ∈ s, score i = score top → t ≤ pay i) ↔
    ∃ i ∈ s, t ≤ pay i ∧ ∀ j ∈ s, pay j < t → score j < score i := by
  constructor
  · intro h
    refine ⟨top, htop, h top htop rfl, ?_⟩
    intro j hj hbad
    exact lt_of_le_of_ne (hmax j hj) (fun heq => (not_le_of_gt hbad) (h j hj heq))
  · rintro ⟨i, hi, _, hbeats⟩ j hj htop'
    by_contra hbad
    have hlt := hbeats j hj (lt_of_not_ge hbad)
    rw [htop'] at hlt
    exact (not_lt_of_ge (hmax i hi)) hlt

/-- Keeping a best-scoring representative of the same payoff preserves every strict cutoff. -/
theorem reachable_champion_cutoff {I A B : Type*} [LinearOrder A] [LinearOrder B]
    (s keep : Finset I) (score : I → A) (pay : I → B) (rep : I → I) (t : B)
    (hsub : keep ⊆ s) (hrep : ∀ i ∈ s, rep i ∈ keep)
    (hscore : ∀ i ∈ s, score i ≤ score (rep i))
    (hpay : ∀ i ∈ s, pay (rep i) = pay i) :
    (∃ i ∈ s, t ≤ pay i ∧ ∀ j ∈ s, pay j < t → score j < score i) ↔
    ∃ i ∈ keep, t ≤ pay i ∧ ∀ j ∈ keep, pay j < t → score j < score i := by
  constructor
  · rintro ⟨i, hi, hgood, hbeats⟩
    refine ⟨rep i, hrep i hi, (hpay i hi).symm ▸ hgood, ?_⟩
    intro j hj hbad
    exact (hbeats j (hsub hj) hbad).trans_le (hscore i hi)
  · rintro ⟨i, hi, hgood, hbeats⟩
    refine ⟨i, hsub hi, hgood, ?_⟩
    intro j hj hbad
    exact (hscore j hj).trans_lt (hbeats (rep j) (hrep j hj) ((hpay j hj).symm ▸ hbad))

end LPBounds
