import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! When each signed circuit fits a bounded integral demand interval, a short
window of price replies suffices to exclude a side as soon as no consistent
support contains the target. Every retained support can be reduced to the
target and one correctly labeled representative per observation. -/

namespace LPBounds

def feedback23Compatible {R I : Type*} (s : Finset I)
    (score : R → I → ℤ) (good : R → I → Prop) : Prop :=
  ∀ r i, i ∈ s → (∀ j ∈ s, score r j ≤ score r i) → good r i

theorem feedback23_winners {R I : Type*} {s : Finset I}
    {score : R → I → ℤ} {good : R → I → Prop} (hne : s.Nonempty) :
    feedback23Compatible s score good ↔
    ∃ w : R → I, ∀ r, w r ∈ s ∧ good r (w r) ∧
      ∀ i ∈ s, ¬ good r i → score r i < score r (w r) := by
  classical
  constructor
  · intro h
    have cert (r : R) : ∃ j ∈ s, good r j ∧ ∀ i ∈ s, ¬good r i → score r i < score r j := by
      obtain ⟨j, hj, hm⟩ := s.exists_max_image (score r) hne
      refine ⟨j, hj, h r j hj hm, ?_⟩
      intro i hi hbad
      apply lt_of_not_ge
      intro hge
      exact hbad (h r i hi (fun a ha => (hm a ha).trans hge))
    choose w hw using cert
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩ r i hi hm
    by_contra hbad
    exact (not_lt_of_ge (hm _ (hw r).1)) ((hw r).2.2 i hi hbad)

theorem feedback23_small_support {R I : Type*} [Fintype R] [DecidableEq I]
    {s : Finset I} {score : R → I → ℤ} {good : R → I → Prop} {target : I}
    (ht : target ∈ s) (hc : feedback23Compatible s score good) :
    ∃ k : Finset I, target ∈ k ∧ k ⊆ s ∧ k.card ≤ Fintype.card R + 1 ∧
      feedback23Compatible k score good := by
  classical
  obtain ⟨w, hw⟩ := (feedback23_winners ⟨target, ht⟩).mp hc
  let v := Finset.univ.image w
  have hsub : insert target v ⊆ s := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · exact h ▸ ht
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
      exact (hw r).1
  refine ⟨insert target v, Finset.mem_insert_self .., hsub, ?_, ?_⟩
  · calc
      _ ≤ v.card + 1 := Finset.card_insert_le _ _
      _ ≤ Fintype.card R + 1 := Nat.add_le_add_right (by
        simpa [v] using (Finset.card_image_le (s := (Finset.univ : Finset R)) (f := w))) 1
  · refine (feedback23_winners (s := insert target v) (score := score) (good := good)
      ⟨target, Finset.mem_insert_self ..⟩).mpr ?_
    refine ⟨w, fun r => ⟨?_, (hw r).2.1, fun i hi hbad => (hw r).2.2 i (hsub hi) hbad⟩⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)

/-- Difference-graph edge including the integral strict-tie correction. -/
theorem feedback23_strict_edge (a b p q : ℤ) :
    a - p < b - q ↔ a ≤ b + (p-q) - 1 := by omega

/-- With a feasible choice of representatives, new coordinates only receive
upper constraints. The greatest table on those representatives tests every
target simultaneously. No new outgoing winner constraint is introduced. -/
theorem feedback23_extend_target {R : Type*} (W x : ℤ) (old best shift : R → ℤ)
    (bad : R → Prop) (hbest : ∀ r, old r ≤ best r)
    (hx : 0 ≤ x ∧ x ≤ W ∧ ∀ r, bad r → x ≤ old r + shift r) :
    0 ≤ W ∧ ∀ r, bad r → 0 ≤ best r + shift r := by
  refine ⟨hx.1.trans hx.2.1, ?_⟩
  intro r hr
  exact hx.1.trans ((hx.2.2 r hr).trans (by linarith [hbest r]))

theorem feedback23_zero_target {R : Type*} (W : ℤ) (cap shift : R → ℤ) (bad : R → Prop)
    (hW : 0 ≤ W) :
    (∃ x : ℤ, 0 ≤ x ∧ x ≤ W ∧ ∀ r, bad r → x ≤ cap r + shift r) ↔
    ∀ r, bad r → 0 ≤ cap r + shift r := by
  constructor
  · rintro ⟨x, hx, _, hb⟩ r hr
    exact hx.trans (hb r hr)
  · exact fun h => ⟨0, le_rfl, hW, h⟩

end LPBounds
