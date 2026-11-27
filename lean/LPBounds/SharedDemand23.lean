import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Charging whole price searches to refinements of a fixed circuit's scalar
differences, and clearing packet markets after discarding infeasible boxes. -/

namespace LPBounds

/-- Integer potential counts the contaminated trials of one fixed circuit.
Different circuits can use different indicator sequences. -/
theorem shared23_exception_count (spent level : ℕ → ℕ)
    (step : ∀ t, level t + spent t ≤ level (t+1)) (n : ℕ) :
    level 0 + ∑ t ∈ Finset.range n, spent t ≤ level n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := step n
    omega

/-- An odd sorted sample with at most k bad trials has an admissible median.
The sorted order (hence bad) can be different for every coordinate. -/
theorem shared23_median_mem {α : Type*} [LinearOrder α] (k : ℕ)
    (value : Fin (2*k+1) → α) (ordered : Monotone value)
    (bad : Finset (Fin (2*k+1))) (few : bad.card ≤ k) (lo hi : α)
    (valid : ∀ j, j ∉ bad → lo ≤ value j ∧ value j ≤ hi) :
    lo ≤ value ⟨k, by omega⟩ ∧ value ⟨k, by omega⟩ ≤ hi := by
  classical
  have excess (idx : Fin (k+1) → Fin (2*k+1)) (inj : Function.Injective idx)
      (allbad : ∀ j, idx j ∈ bad) : False := by
    have inc : Finset.univ.image idx ⊆ bad := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact allbad j
    have big := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at big
    omega
  constructor
  · by_contra! h
    let idx : Fin (k+1) → Fin (2*k+1) := fun j => ⟨j.val, by omega⟩
    have hinj : Function.Injective idx := by
      intro a b he
      exact Fin.ext (congrArg (fun j : Fin (2*k+1) => j.val) he)
    apply excess idx hinj
    intro j
    by_contra hn
    have hj : idx j ≤ ⟨k, by omega⟩ := by change j.val ≤ k; omega
    exact (not_le_of_gt h) ((valid _ hn).1.trans (ordered hj))
  · by_contra! h
    let idx : Fin (k+1) → Fin (2*k+1) := fun j => ⟨k+j.val, by omega⟩
    have hi' : Function.Injective idx := by
      intro a b he
      have hval := congrArg Fin.val he
      change k+a.val = k+b.val at hval
      exact Fin.ext (Nat.add_left_cancel hval)
    apply excess idx hi'
    intro j
    by_contra hn
    have hj : (⟨k, by omega⟩ : Fin (2*k+1)) ≤ idx j := by change k ≤ k+j.val; omega
    exact (not_le_of_gt h) ((ordered hj).trans (valid _ hn).2)

/-- An uncut product of frozen scalar leaves retains the starting mass of
that whole rectangle. Its common multiplier cannot exceed the root budget
divided by that mass, even with unequal initial capital in the other boxes. -/
theorem shared23_packet_bound (mass multiplier budget K : ℝ) (hK : 0 < K)
    (hm : 1 / K ≤ mass) (hf : 0 ≤ multiplier) (charge : mass * multiplier ≤ budget) :
    multiplier ≤ K * budget := by
  have h := mul_le_mul_of_nonneg_right hm hf
  have hdiv : multiplier / K ≤ budget := by
    rw [div_eq_inv_mul]
    simpa [one_div] using h.trans charge
  simpa [mul_comm] using (div_le_iff₀ hK).mp hdiv

/-- Ghosts removed by the pricing grid or the final winner cuts pay for the
possible loss of negative proxy gains. Here g is the signed payoff on the
retained packets, G the proxy payoff before the last deletion. -/
theorem shared23_clear (M priced kept g G err eta fee : ℝ)
    (hkp : kept ≤ priced) (hpm : priced ≤ M)
    (heta : 0 ≤ eta) (hcost : eta * (1+fee) ≤ 1)
    (hG : G ≤ 0)
    (herr : g ≤ G + err + (priced-kept))
    (hsmall : err ≤ fee * M) :
    kept + eta * (g - fee * kept) ≤ M := by
  have hgap : 0 ≤ M-kept := by linarith
  have h1 : g-fee*kept ≤ (1+fee)*(M-kept) := by nlinarith only [herr,hG,hsmall,hpm]
  have h2 := mul_le_mul_of_nonneg_left h1 heta
  have h3 := mul_le_mul_of_nonneg_right hcost hgap
  nlinarith only [h2,h3]

/-- Dropping parked capital after the quote cannot increase its settled
value. At a funded split the child returns at most the amount it received. -/
theorem shared23_funded (M kept gain cost c child park : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hkept : kept ≤ M)
    (market : kept + cost * gain ≤ M)
    (hpark : park ≤ (1-c)*(kept+cost*gain)) (hchild : child ≤ c*kept) :
    park+child ≤ M := by
  have h1 := mul_le_mul_of_nonneg_left market (sub_nonneg.mpr hc1)
  have h2 := mul_le_mul_of_nonneg_left hkept hc
  linarith

/-- Only raw bids and ordered pair differences can occur, over all menus,
chosen pivot levels and both comparison types of one fixed signed circuit. -/
theorem shared23_feature_card {I : Type*} [DecidableEq I]
    (s : Finset I) (a : I → ℤ) :
    ((s.image a) ∪ ((s ×ˢ s).image (fun p => a p.1 - a p.2))).card ≤
      s.card + s.card*s.card := by
  calc
    _ ≤ (s.image a).card + ((s ×ˢ s).image (fun p => a p.1 - a p.2)).card :=
      Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add Finset.card_image_le (by
      simpa using (Finset.card_image_le (s := s ×ˢ s) (f := fun p => a p.1 - a p.2)))

/-- Persistence and a split on at least one path charge an exceptional
attempt at most once, even when many markets used that same scalar. -/
theorem shared23_depth_charge {I : Type*} (keys : Finset I) (depth : ℕ → I → ℕ)
    (t : ℕ) (dirty : Prop) [Decidable dirty]
    (mono : ∀ i ∈ keys, depth t i ≤ depth (t+1) i)
    (hit : dirty → ∃ i ∈ keys, depth t i < depth (t+1) i) :
    (∑ i ∈ keys, depth t i) + (if dirty then 1 else 0) ≤ ∑ i ∈ keys, depth (t+1) i := by
  by_cases h : dirty
  · simp only [ite_eq_left h]
    exact Finset.sum_lt_sum mono (hit h)
  · simpa [h] using (Finset.sum_le_sum mono)

/-- Summing the observed split charges gives the bound for the actual
sequence, also when the common true demands are fixed after it finishes. -/
theorem shared23_trial_budget {I : Type*} (keys : Finset I) (depth : ℕ → I → ℕ)
    (dirty : ℕ → Prop) [DecidablePred dirty] (n b : ℕ)
    (mono : ∀ t i, i ∈ keys → depth t i ≤ depth (t+1) i)
    (hit : ∀ t, dirty t → ∃ i ∈ keys, depth t i < depth (t+1) i)
    (cap : ∀ i ∈ keys, depth n i ≤ b) :
    (∑ t ∈ Finset.range n, if dirty t then 1 else 0) ≤ keys.card*b := by
  have h := shared23_exception_count (fun t => if dirty t then 1 else 0)
    (fun t => ∑ i ∈ keys, depth t i)
    (fun t => shared23_depth_charge keys depth t (dirty t) (mono t) (hit t)) n
  have hc : (∑ i ∈ keys, depth n i) ≤ keys.card*b := by
    calc
      _ ≤ ∑ _i ∈ keys, b := Finset.sum_le_sum cap
      _ = _ := by simp
  omega

/-- At a fixed quote, all retained packets outside boundary strips have
the representative gain. Removed packets can have proxy gain as low as -1. -/
theorem shared23_payoff_error {I : Type*} (s : Finset I)
    (w actual proxy : I → ℝ) (keep strip : I → Bool)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, actual i ≤ 1)
    (hp : ∀ i ∈ s, -1 ≤ proxy i)
    (same : ∀ i ∈ s, keep i = true → strip i = false → actual i = proxy i) :
    (∑ i ∈ s, if keep i then w i * actual i else 0) ≤
      (∑ i ∈ s, w i * proxy i) + (∑ i ∈ s, if strip i then 2*w i else 0) +
      (∑ i ∈ s, if keep i then 0 else w i) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have wl := hw i hi
  have lb := mul_le_mul_of_nonneg_left (hp i hi) wl
  have ub := mul_le_mul_of_nonneg_left (ha i hi) wl
  cases hk : keep i <;> cases hs : strip i <;> simp [hk, hs, same, hi] <;> linarith

theorem shared23_weighted_root_cap {I : Type*} (s : Finset I)
    (pi ret : I → ℝ) (credit bound : ℝ) (hc : 0 ≤ credit)
    (hpi : ∀ i ∈ s, 0 ≤ pi i) (hr : ∀ i ∈ s, 0 ≤ ret i)
    (hb : ∀ i ∈ s, ret i ≤ bound) :
    (∑ i ∈ s, pi i * Real.log (1+credit*ret i)) ≤
      (∑ i ∈ s, pi i) * Real.log (1+credit*bound) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hpi i hi)
  exact Real.log_le_log (by nlinarith [mul_nonneg hc (hr i hi)])
    (by linarith [mul_le_mul_of_nonneg_left (hb i hi) hc])

end LPBounds
