import LPBounds.Stage20Certificate

/-! Coarse directional bounds for translation-invariant submodular prices. -/

namespace LPBounds
noncomputable section
open scoped BigOperators

variable {I : Type*}

def priceScale21Raise (p : I → ℝ) (s : Set I) (a : ℝ) (i : I) : ℝ := by
  classical exact p i + if i ∈ s then a else 0

/-- Earlier increments on nested supersets can only raise the next marginal. -/
theorem priceScale21_nested_marginal (F : (I → ℝ) → ℝ)
    (subm : ∀ u v, F (u ⊓ v) + F (u ⊔ v) ≤ F u + F v)
    {p u : I → ℝ} (s : Set I) {a : ℝ} (ha : 0 ≤ a)
    (leq : ∀ i, u i ≤ p i) (agree : ∀ i ∈ s, u i = p i) :
    F (priceScale21Raise p s a) - F p ≤ F (priceScale21Raise u s a) - F u := by
  classical
  have lo : priceScale21Raise u s a ⊓ p = u := by
    funext i
    change min (priceScale21Raise u s a i) (p i) = u i
    by_cases h : i ∈ s
    · simp [priceScale21Raise, h, agree i h, ha]
    · simp [priceScale21Raise, h, leq i]
  have hi : priceScale21Raise u s a ⊔ p = priceScale21Raise p s a := by
    funext i
    change max (priceScale21Raise u s a i) (p i) = priceScale21Raise p s a i
    by_cases h : i ∈ s
    · simp [priceScale21Raise, h, agree i h, ha]
    · simpa [priceScale21Raise, h] using max_eq_right (leq i)
  have h := subm (priceScale21Raise u s a) p
  rw [lo, hi] at h
  linarith

/-- Accumulate nested level sets for an arbitrary nonnegative coarse displacement. -/
theorem priceScale21_layers (F : (I → ℝ) → ℝ)
    (subm : ∀ u v, F (u ⊓ v) + F (u ⊔ v) ≤ F u + F v)
    (translate : ∀ (u : I → ℝ) (c : ℝ), F (fun i => u i + c) = F u)
    (p : I → ℝ) (z : I → ℕ) {a loss : ℝ} (ha : 0 ≤ a)
    (hlocal : ∀ s : Set I, -loss ≤ F (priceScale21Raise p s a) - F p) (k : ℕ) :
    F p - (k : ℝ)*loss ≤ F (fun i => p i + a*(min k (z i) : ℕ)) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let x (i : I) : ℝ := p i + a*(min k (z i) : ℕ)
    let u (i : I) : ℝ := x i - a*k
    let s : Set I := {i | k < z i}
    have hu (i : I) : u i ≤ p i := by
      have h : ((min k (z i) : ℕ) : ℝ) ≤ k := by exact_mod_cast min_le_left k (z i)
      dsimp [u,x]
      linarith [mul_le_mul_of_nonneg_left h ha]
    have hs (i : I) (hi : i ∈ s) : u i = p i := by
      change k < z i at hi
      dsimp only [u,x]
      rw [min_eq_left hi.le, add_sub_cancel_right]
    have u_to_x : (fun i => u i + a*k) = x := by funext i; dsimp [u]; ring
    have jump : (fun i => priceScale21Raise u s a i + a*k) =
        (fun i => p i + a*(min (k+1) (z i) : ℕ)) := by
      funext i
      by_cases hi : k < z i
      · have hs' : i ∈ s := hi
        simp only [priceScale21Raise, ite_eq_left hs', u, x, min_eq_left hi.le,
          min_eq_left (Nat.succ_le_of_lt hi), Nat.cast_succ]
        ring
      · have hs' : i ∉ s := hi
        have hz := Nat.le_of_not_gt hi
        simp only [priceScale21Raise, ite_eq_right hs', u, x, min_eq_right hz,
          min_eq_right (Nat.le_succ_of_le hz), add_zero, sub_add_cancel]
    have h := priceScale21_nested_marginal F subm s ha hu hs
    have hx := translate u (a*k)
    have hj := translate (priceScale21Raise u s a) (a*k)
    rw [u_to_x] at hx
    rw [jump] at hj
    change F p - (k : ℝ)*loss ≤ F x at ih
    rw [Nat.cast_succ]
    linarith [hlocal s]

/-- At height k all the truncated coordinates have reached their targets. -/
theorem priceScale21_coarse_grid (F : (I → ℝ) → ℝ)
    (subm : ∀ u v, F (u ⊓ v) + F (u ⊔ v) ≤ F u + F v)
    (translate : ∀ (u : I → ℝ) (c : ℝ), F (fun i => u i + c) = F u)
    (p : I → ℝ) (z : I → ℕ) {a loss : ℝ} (ha : 0 ≤ a)
    (hlocal : ∀ s : Set I, -loss ≤ F (priceScale21Raise p s a) - F p)
    (height : ℕ) (hz : ∀ i, z i ≤ height) :
    F p - height*loss ≤ F (fun i => p i + a*z i) := by
  simpa [min_eq_right (hz _)] using priceScale21_layers F subm translate p z ha hlocal height

/-- Quantitative passage from an arbitrary point to its rounded coarse grid point. -/
theorem priceScale21_round_loss {current rounded coarseEnergy distance coarseDistance a l : ℝ}
    (hl : 0 ≤ l) (grid : coarseEnergy - rounded ≤ l*coarseDistance)
    (err : rounded-current ≤ a) (metric : coarseDistance ≤ distance+a) :
    coarseEnergy-current ≤ l*distance+(1+l)*a := by
  linarith [mul_le_mul_of_nonneg_left metric hl]

/-- Across a phase of halved step size, strong moves exhaust the additive rounding budget. -/
theorem priceScale21_phase_budget {beta l delta j gap : ℝ}
    (hb : 0 < beta) (hd : 0 < delta) (hl : l ≤ 1/2)
    (strong : (l+delta)*j*beta ≤ gap)
    (anchor : gap ≤ l*j*beta + (1+l)*(2*beta)) : j ≤ 3/delta := by
  apply (le_div_iff₀ hd).2
  apply (le_of_mul_le_mul_right (a := beta) (by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-l by linarith) hb.le]) hb)

/-- An actual run of the adaptive projected greedy oracle has a 1/(16B) gap. -/
theorem priceScale21_regret (n B : ℕ) (hn : 0 < n) (hB : 0 < B)
    (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n) (hsub : stage19Submodular f)
    (hz : f ∅ = 0) (ht : f (Finset.range n) = 0)
    (hu : ∀ s, s ⊆ Finset.range n → f s ≤ 1) :
    let T := 1024*n*B^2
    let eta := 1/(64*(B : ℝ))
    let oracle := stage20GreedyOracle n f sorter
    (∑ t ∈ Finset.range T,
      stage20Dot n (stage20Gradient eta oracle t) (stage20Iterate eta oracle t)) / (T : ℝ)
      - stage20DualValue n (stage20Average T (stage20Gradient eta oracle)) ≤ 1/(16*(B : ℝ)) := by
  dsimp only
  have hT : 0 < 1024*n*B^2 := by positivity
  have h := stage20_average_gap n _ hT (1/(64*(B : ℝ))) (by positivity)
    (stage20GreedyOracle n f sorter) (fun t _ => stage20_greedy_norm n f sorter _ hsub hz ht hu)
  have hb : (B : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have ident : (n : ℝ) / (2*(1/(64*(B : ℝ)))*((1024*n*B^2 : ℕ) : ℝ)) +
      2*(1/(64*(B : ℝ))) = 1/(16*(B : ℝ)) := by
    push_cast
    field_simp
    ring
  exact h.trans_eq ident

/-- On each ordered fractional simplex, a winner tied at the integer base and
favoured by the fractional parts stays a winner, including on its boundary. -/
theorem priceScale21_integer_tie_winner (s : Set I) (a : I → ℤ) (r : I → ℝ)
    {i : I} (hi : i ∈ s) (peak : ∀ j ∈ s, a j ≤ a i)
    (frac : ∀ j ∈ s, 0 ≤ r j ∧ r j ≤ 1)
    (best : ∀ j ∈ s, a j = a i → r j ≤ r i) :
    ∀ j ∈ s, (a j : ℝ) + r j ≤ a i + r i := by
  intro j hj
  by_cases he : a j = a i
  · rw [he]
    linarith [best j hj he]
  · have hz : a j + 1 ≤ a i := by have := peak j hj; omega
    have hr : (a j : ℝ) + 1 ≤ a i := by exact_mod_cast hz
    linarith [(frac j hj).2, (frac i hi).1]

/-- Rejecting the cheapest integer corner leaves a uniform separation margin for
the whole quarter-sublevel at the real query center. -/
theorem priceScale21_cut_margin {linear target optimum center vertex clipped afterMove : ℝ}
    (support : linear ≤ target-center) (cheapest : vertex ≤ center)
    (box : clipped ≤ vertex) (feasible : optimum ≤ afterMove)
    (descent : afterMove-clipped < -(3/8)) (hlevel : target ≤ optimum+1/4) :
    linear < -(1/8) := by linarith

/-- Left quadrature for bounded increasing marginal sequences. The total error
is at most the mesh times the total variation, independently of the horizon. -/
theorem priceScale21_quadrature (v w : ℕ → ℝ) {mesh : ℝ}
    (inc : ∀ k, v k ≤ v (k+1)) (weight : ∀ k, w k ≤ mesh) (n : ℕ) :
    (∑ k ∈ Finset.range n, w k * (v (k+1)-v k)) ≤ mesh*(v n-v 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := mul_le_mul_of_nonneg_right (weight n) (sub_nonneg.mpr (inc n))
    linarith

/-- A marked option wins after a k-unit shift precisely when some originally
marked option was within k of the peak, with all ties included. -/
theorem priceScale21_winner_near_peak (s : Finset I) (good : Set I) (u : I → ℤ)
    (k : ℕ) [DecidablePred (· ∈ good)] :
    (∃ i ∈ s, i ∈ good ∧ ∀ j ∈ s, u j ≤ u i + k) ↔
    ∃ i ∈ s, i ∈ good ∧ ∀ j ∈ s, u j + (if j ∈ good then (k : ℤ) else 0) ≤ u i + k := by
  constructor
  · rintro ⟨i, hi, hg, hclose⟩
    let t := s.filter (· ∈ good)
    have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, hg⟩
    obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup' (⟨i, hit⟩ : t.Nonempty) u
    obtain ⟨hws, hwg⟩ := Finset.mem_filter.mp hw
    refine ⟨w, hws, hwg, ?_⟩
    intro j hj
    have inside (a : I) (ha : a ∈ t) : u a ≤ u w := by
      rw [← hmax]
      exact Finset.le_sup' u ha
    by_cases hg' : j ∈ good
    · simpa [hg'] using inside j (Finset.mem_filter.mpr ⟨hj, hg'⟩)
    · simp only [ite_eq_right hg', add_zero]
      linarith [hclose j hj, inside i hit]
  · rintro ⟨i, hi, hg, htop⟩
    refine ⟨i, hi, hg, ?_⟩
    intro j hj
    have h := htop j hj
    by_cases hg' : j ∈ good <;> simp [hg'] at h <;> omega


end
end LPBounds
