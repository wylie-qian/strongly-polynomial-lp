import LPBounds.Stage17
import LPBounds.HistoryClassCertificate
import LPBounds.GroupRestart

/-! Repeated-query obstruction and the fixed-history-type cost interface.

These theorems do not assert that an arbitrary LP reaches a fixed point, or
that a minor-based price selector has the required progress property. They
prove that, once the same price/reply has been consumed, asking it again
cannot shrink either surviving pool. The explicit LP realization is checked
separately in the accompanying exact-arithmetic experiments.
-/

namespace LPBounds

open scoped BigOperators
open Classical

noncomputable section

variable {I A B : Type*}

/-- A repeated deterministic price/reply test is idempotent, regardless of
the number of history classes, ties, or absent coordinates. -/
theorem historyRepeat_pool (experts : Finset A) (rows : A → SurvivorMenu I)
    (adjust : I → ℤ) (good : Set I) :
    survivorPool (survivorPool experts rows adjust good) rows adjust good =
      survivorPool experts rows adjust good := by
  ext e
  simp [survivorPool]

/-- Both sides keep exactly the same candidate pairs at a repeated query. -/
theorem historyRepeat_pair_count (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (p : I → ℤ) (good : Set I) :
    (survivorPool (survivorPool pos rp (-p) good) rp (-p) good).card *
      (survivorPool (survivorPool neg rm p goodᶜ) rm p goodᶜ).card =
    (survivorPool pos rp (-p) good).card *
      (survivorPool neg rm p goodᶜ).card := by
  rw [historyRepeat_pool, historyRepeat_pool]

/-- If both surviving pools are nonempty, no strict constant-factor
contraction can hold on repetition. This is a conclusion, not an assumed
failure of a progress theorem. -/
theorem historyRepeat_no_contraction (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (p : I → ℤ) (good : Set I) (ρ : ℝ) (hρ : ρ < 1)
    (hp : 0 < (survivorPool pos rp (-p) good).card)
    (hm : 0 < (survivorPool neg rm p goodᶜ).card) :
    ¬ ((survivorPool (survivorPool pos rp (-p) good) rp (-p) good).card *
        (survivorPool (survivorPool neg rm p goodᶜ) rm p goodᶜ).card : ℕ) ≤
      ρ * ((survivorPool pos rp (-p) good).card *
        (survivorPool neg rm p goodᶜ).card : ℕ) := by
  rw [historyRepeat_pair_count]
  have hprod : 0 < ((survivorPool pos rp (-p) good).card *
      (survivorPool neg rm p goodᶜ).card : ℕ) := Nat.mul_pos hp hm
  have hreal : (0 : ℝ) < ((survivorPool pos rp (-p) good).card *
      (survivorPool neg rm p goodᶜ).card : ℕ) := by exact_mod_cast hprod
  exact not_le.mpr (by nlinarith)

/-- A duplicate observation already in a possibly long history does not
alter its anchored integer pool. No restriction on the number of label
classes occurs in the statement. -/
theorem historyRepeat_history [Fintype I] (H : ℕ)
    (hist : PriceSymmetryHistory I) (a : (Option I → ℤ) × Set (Option I))
    (ha : a ∈ hist) :
    priceSymmetryHistoryPool H (a :: hist) = priceSymmetryHistoryPool H hist := by
  ext w
  simp only [priceSymmetryHistoryPool, Finset.mem_filter, Finset.mem_univ, true_and,
    List.forall_mem_cons]
  exact ⟨fun h => h.2, fun h => ⟨h a ha, h⟩⟩

/-- Applying a deterministic observation rule at the same deterministic
state-based price recreates the entire update. If that update is already a
fixed point, it remains one for every further iteration. -/
theorem historyRepeat_state_iterate {S : Type*} (step : S → S) (state : S)
    (stable : step state = state) (k : ℕ) : (step^[k]) state = state := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, stable]

/-- One longest-path relaxation after subtracting the common cycle radius. -/
def historyGraphRelax [DecidableEq I] (p : I → ℚ) (u v : I) (w spread : ℚ) : I → ℚ :=
  fun i => if i = v then max (p v) (p u + w - spread) else p i

/-- A zero-price component cannot be moved by a relaxation whose adjusted
edge weight is nonpositive. The closure hypothesis applies only when the
edge enters the component. -/
theorem historyGraph_frozen_step [DecidableEq I] (p : I → ℚ) (U : Set I)
    (u v : I) (w spread : ℚ) (hp : ∀ i ∈ U, p i = 0)
    (closed : v ∈ U → u ∈ U) (small : v ∈ U → w ≤ spread) :
    ∀ i ∈ U, historyGraphRelax p u v w spread i = 0 := by
  intro i hi
  by_cases hv : i = v
  · subst i
    have hw : 0 + w - spread ≤ 0 := by linarith [small hi]
    simp only [historyGraphRelax, ite_true, hp v hi, hp u (closed hi)]
    exact max_eq_left hw
  · simp [historyGraphRelax, hv, hp i hi]

/-- The component remains at zero through every finite adaptive sequence
of edge relaxations; no bound on the sequence length is assumed. -/
theorem historyGraph_frozen_trace [DecidableEq I] (p : ℕ → I → ℚ) (U : Set I)
    (u v : ℕ → I) (w spread : ℕ → ℚ) (start : ∀ i ∈ U, p 0 i = 0)
    (update : ∀ k, p (k+1) = historyGraphRelax (p k) (u k) (v k) (w k) (spread k))
    (closed : ∀ k, v k ∈ U → u k ∈ U)
    (small : ∀ k, v k ∈ U → w k ≤ spread k) :
    ∀ k i, i ∈ U → p k i = 0 := by
  intro k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [update k]
    exact historyGraph_frozen_step (p k) U (u k) (v k) (w k) (spread k) ih
      (closed k) (small k)

/-- Approximate local minimization suffices: if a unit-set price move
lowers the energy by at most half the current pair count, the retained
weighted counts sum to at most three halves of that pair count. -/
theorem historyApprox_count_cut (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (p : I → ℤ) (good : Set I)
    (move : 0 ≤ 2 * (survivorEnergy pos neg rp rm (survivorRaise p good) -
      survivorEnergy pos neg rp rm p) + (pos.card : ℤ) * neg.card) :
    2 * ((survivorPool pos rp (-p) good).card * neg.card +
      (survivorPool neg rm p goodᶜ).card * pos.card) ≤ 3 * (pos.card * neg.card) := by
  rw [survivor_energy_move] at move
  have h : 2 * (((survivorPool pos rp (-p) good).card : ℤ) * neg.card +
      ((survivorPool neg rm p goodᶜ).card : ℤ) * pos.card) ≤
      3 * ((pos.card : ℤ) * neg.card) := by omega
  exact_mod_cast h

/-- The preceding approximate count certificate yields a 9/16 bound on
the retained pair fraction. A strict improvement of the exact minimum
computation is therefore not needed for logarithmically many queries. -/
theorem historyApprox_pair_contraction {p m x y : ℕ} (hp : 0 < p) (hm : 0 < m)
    (h : 2 * (x*m+y*p) ≤ 3*(p*m)) : 16*(x*y) ≤ 9*(p*m) := by
  have hreal : (2 : ℝ)*((x:ℝ)*m+(y:ℝ)*p) ≤ 3*((p:ℝ)*m) := by exact_mod_cast h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hnonneg : (0 : ℝ) ≤ 2*((x:ℝ)*m+(y:ℝ)*p) := by positivity
  have hsq := mul_self_le_mul_self hnonneg hreal
  have h : (16*((x:ℝ)*y)-9*((p:ℝ)*m))*((p:ℝ)*m) ≤ 0 := by
    nlinarith [sq_nonneg ((x:ℝ)*m-(y:ℝ)*p)]
  have hout : 16*((x:ℝ)*y) ≤ 9*((p:ℝ)*m) := by
    by_contra! hgt
    have hpos := mul_pos (sub_pos.mpr hgt) (mul_pos hp' hm')
    linarith
  exact_mod_cast hout

/-- Checking only anchor-free whole-class increases and decreases
certifies 9/16 pair contraction for every reply, even one splitting every
old class. The certificate is an explicit collection of computable energy
inequalities; the conclusion is derived from submodularity and symmetry. -/
theorem historyClass_approx_pair_certificate {G : Type*} [Fintype I] [DecidableEq I]
    (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (group : I → G) (p : I → ℤ) (t : I)
    (hp : 0 < pos.card) (hm : 0 < neg.card)
    (fixed : ∀ i j, group i = group j → p ∘ Equiv.swap i j = p)
    (invariant : ∀ i j, group i = group j → ∀ q,
      survivorEnergy pos neg rp rm (q ∘ Equiv.swap i j) = survivorEnergy pos neg rp rm q)
    (check : ∀ s : Finset I,
      (∀ i j, group i = group j → (i ∈ s ↔ j ∈ s)) → t ∉ s →
      (0 ≤ 2*(survivorEnergy pos neg rp rm (survivorRaise p (s : Set I)) -
        survivorEnergy pos neg rp rm p) + (pos.card : ℤ)*neg.card) ∧
      (0 ≤ 2*(survivorEnergy pos neg rp rm (fun i => p i - survivorMark (i ∈ (s : Set I))) -
        survivorEnergy pos neg rp rm p) + (pos.card : ℤ)*neg.card)) :
    ∀ good : Set I,
      16*((survivorPool pos rp (-p) good).card * (survivorPool neg rm p goodᶜ).card) ≤
      9*(pos.card*neg.card) := by
  let pairs : ℤ := (pos.card : ℤ)*neg.card
  let base : ℤ := survivorEnergy pos neg rp rm p
  have complete := historyClass_anchored_lower pos neg rp rm group p t (base - pairs/2)
    fixed invariant (fun s whole anchor => ?_)
  · intro good
    have bound := complete good
    have move : 0 ≤ 2*(survivorEnergy pos neg rp rm (survivorRaise p good) -
        survivorEnergy pos neg rp rm p) + (pos.card : ℤ)*neg.card := by
      change 0 ≤ 2*(survivorEnergy pos neg rp rm (survivorRaise p good) - base) + pairs
      omega
    exact historyApprox_pair_contraction hp hm
      (historyApprox_count_cut pos neg rp rm p good move)
  obtain ⟨up, down⟩ := check s whole anchor
  change 0 ≤ 2*(survivorEnergy pos neg rp rm (survivorRaise p (s : Set I)) - base) + pairs at up
  change 0 ≤ 2*(survivorEnergy pos neg rp rm
    (fun i => p i - survivorMark (i ∈ (s : Set I))) - base) + pairs at down
  constructor <;> omega

/-- A four-type pricing subroutine bounded by N^26 gives total N^33 under
the existing N^7 quote bound and N^23 calibration budget. This theorem
does not establish either subroutine bound from an arbitrary LP input. -/
theorem historyFour_total_cost {n q setup price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq*n^7) (hs : setup ≤ cs*n^28)
    (hw : price ≤ cw*n^26) (hc : calibration ≤ cc*n^23) :
    setup + q*(price+calibration) ≤ (cs+cq*cw+cq*cc)*n^33 := by
  simpa using chartPrice_total_cost hn hq hs hw hc

/-- The analogous three-type N^21 subroutine fits below the N^30 total
calibration term. It is likewise an explicit budget implication. -/
theorem historyThree_total_cost {n q setup price calibration cq cs cw cc : ℕ}
    (hn : 1 ≤ n) (hq : q ≤ cq*n^7) (hs : setup ≤ cs*n^28)
    (hw : price ≤ cw*n^21) (hc : calibration ≤ cc*n^23) :
    setup + q*(price+calibration) ≤ (cs+cq*cw+cq*cc)*n^30 := by
  simpa using chartPrice_total_cost hn hq hs hw hc

end
end LPBounds
