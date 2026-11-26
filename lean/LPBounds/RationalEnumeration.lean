import LPBounds.RationalBounded

/-! A boundary example for a countably annotated comparison program. At each
fixed dimension its states contain one candidate rational instance and one
preassigned rational answer per table entry. Comparisons are free and the
cost counts the returned register program. Building or storing the infinite
table is outside this cost model. -/

namespace LPBounds

noncomputable section

variable {m n : ℕ}

/-- Compare the full input with the candidate using their metric distance. -/
def enumerationDistanceTest (c : LPData m n) : BranchExpr (LPData m n) :=
  .atom (fun d => dist d c) (continuous_id.dist continuous_const)

private theorem distance_outcome (d c : LPData m n) :
    (enumerationDistanceTest c).outcome d = if d = c then .eq else .gt := by
  change (match (if dist d c < 0 then Ordering.lt else if 0 < dist d c then .gt else .eq) with
    | .lt => Ordering.lt | .eq => .eq | .gt => .gt) = _
  by_cases h : d = c
  · subst c
    simp
  · simp [h, dist_pos.mpr h, not_lt.mpr dist_nonneg]

/-- The zero-distance test can also be performed by checking all m*n+m+n
scalar coordinates in succession, skipping a candidate at the first mismatch. -/
theorem enumeration_hit_iff_coordinates (d c : LPData m n) :
    (enumerationDistanceTest c).outcome d = .eq ↔
      (∀ ij, d.1 ij = c.1 ij) ∧ (∀ i, d.2.1 i = c.2.1 i) ∧
        (∀ j, d.2.2 j = c.2.2 j) := by
  rw [distance_outcome]
  by_cases he : d = c
  · subst c
    simp
  · simp only [he, ↓reduceIte, reduceCtorEq, false_iff]
    exact fun ⟨hA, hu, hv⟩ => he (Prod.ext (funext hA) (Prod.ext (funext hu) (funext hv)))

private def constantLeaf (v : ℝ) : LPLeaf m n :=
  ⟨[.affine 0 (fun _ => v) 0 0 0 0], 0⟩

private theorem constantLeaf_value (v : ℝ) (d : LPData m n) : (constantLeaf v).value d = v := by
  change (0 : MatrixInputs m n →ₗ[ℝ] ℝ) d.1 + v + 0 * 0 + 0 * 0 = v
  simp

private theorem constantLeaf_regular (v : ℝ) (d : LPData m n) :
    regularRun d.2 (constantLeaf v).code (fun _ => 0) d.1 :=
  ⟨continuousAt_const, trivial⟩

private theorem constantLeaf_bias (v : ℝ) :
    continuousBiases (constantLeaf (m := m) (n := n) v).code := by
  intro ins hi
  simp only [constantLeaf, List.mem_singleton] at hi
  subst ins
  exact continuous_const

private def candidateLeaf (q : QLPData m n) : LPLeaf m n :=
  constantLeaf (matrixPairing q.1 q.2.1 q.2.2 : ℚ)

private theorem candidateLeaf_eq (q : QLPData m n) :
    candidateLeaf q = constantLeaf (m := m) (n := n)
      (matrixPairing (realizeQLP q).1 (realizeQLP q).2.1 (realizeQLP q).2.2) := by
  simp [candidateLeaf, matrixPairing, realizeQLP, Rat.cast_sum, Rat.cast_mul]

/-- Left states test candidates in order. Right states return the constant
already attached to that candidate. -/
def rationalEnumerationStep (table : ℕ → QLPData m n) :
    ℕ ⊕ ℕ → TerminalStep (LPData m n) (ℕ ⊕ ℕ) (LPLeaf m n)
  | .inl i => .test (enumerationDistanceTest (realizeQLP (table i))) (fun r =>
      if r = .eq then .inr i else .inl (i + 1))
  | .inr i => .done (candidateLeaf (table i))

private theorem enumeration_hit (table : ℕ → QLPData m n) (i : ℕ) :
    runFor (rationalEnumerationStep table) 2 (.inl i) (realizeQLP (table i)) =
      some (candidateLeaf (table i)) := by
  simp [runFor, rationalEnumerationStep, distance_outcome]

private theorem enumeration_reaches (table : ℕ → QLPData m n) (d : LPData m n)
    (i k : ℕ) (target : d = realizeQLP (table (i + k))) :
    ∃ fuel, runFor (rationalEnumerationStep table) fuel (.inl i) d =
      some (constantLeaf (matrixPairing d.1 d.2.1 d.2.2)) := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.add_zero] at target
    subst d
    exact ⟨2, (enumeration_hit table i).trans (congrArg some (candidateLeaf_eq _))⟩
  | succ k ih =>
    by_cases hit : d = realizeQLP (table i)
    · rw [hit]
      exact ⟨2, (enumeration_hit table i).trans (congrArg some (candidateLeaf_eq _))⟩
    · obtain ⟨fuel, h⟩ := ih (i+1) (by simpa only [Nat.succ_add, Nat.add_succ] using target)
      exact ⟨fuel+1, by simpa [runFor, rationalEnumerationStep, distance_outcome, hit] using h⟩

private theorem runFor_unique {X σ L : Type*} [TopologicalSpace X]
    (step : σ → TerminalStep X σ L) (x : X) (k j : ℕ) (s : σ) (p q : L)
    (hp : runFor step k s x = some p) (hq : runFor step j s x = some q) : p = q := by
  induction k generalizing s j with
  | zero => simp [runFor] at hp
  | succ k ih =>
    cases j with
    | zero => simp [runFor] at hq
    | succ j =>
      cases h : step s with
      | done a =>
        simp [runFor, h] at hp hq
        exact hp.symm.trans hq
      | test e next =>
        exact ih j (next (e.outcome x)) (by simpa [runFor, h] using hp)
          (by simpa [runFor, h] using hq)

/-- Every rational input eventually returns an answer. For positive rational
inputs, every returned answer is a regular exact optimal value and its leaf
contains zero charged gates. These statements use the same countable table. -/
theorem layeredLP_rational_enumeration_zero_cost (m n : ℕ) :
    ∃ table : ℕ → QLPData m n, Function.Surjective table ∧
      (∀ q : QLPData m n, ∃ k p,
        runFor (rationalEnumerationStep table) k (.inl 0) (realizeQLP q) = some p) ∧
      (∀ (q : QLPData m n) (k : ℕ) (p : LPLeaf m n), let d := realizeQLP q
        d ∈ positiveData m n → runFor (rationalEnumerationStep table) k (.inl 0) d = some p →
          binaryCost p.code = 0 ∧ continuousBiases p.code ∧
          regularRun d.2 p.code (fun _ => 0) d.1 ∧ IsGreatest (objectiveValues d) (p.value d)) := by
  obtain ⟨table, onto⟩ := exists_surjective_nat (QLPData m n)
  have reaches (q : QLPData m n) : ∃ k,
      runFor (rationalEnumerationStep table) k (.inl 0) (realizeQLP q) = some (constantLeaf
        (matrixPairing (realizeQLP q).1 (realizeQLP q).2.1 (realizeQLP q).2.2)) := by
    obtain ⟨i, hi⟩ := onto q
    exact enumeration_reaches table (realizeQLP q) 0 i (by simp [hi])
  refine ⟨table, onto, ?_, ?_⟩
  · intro q
    obtain ⟨k, hk⟩ := reaches q
    exact ⟨k, _, hk⟩
  · intro q k p
    dsimp only
    intro hpos hrun
    obtain ⟨j, hj⟩ := reaches q
    have heq := runFor_unique _ _ k j _ _ _ hrun hj
    subst p
    exact ⟨rfl, constantLeaf_bias _, constantLeaf_regular _ _, by
      rw [constantLeaf_value]
      exact layeredLP_optimum _ hpos⟩

/-- When both dimensions are positive, every fixed fuel limit misses a
positive rational input, even though each rational input eventually finishes. -/
theorem layeredLP_rational_enumeration_unbounded (h : 0 < m * n) :
    ∃ table : ℕ → QLPData m n,
      (∀ q : QLPData m n, ∃ k p,
        runFor (rationalEnumerationStep table) k (.inl 0) (realizeQLP q) = some p) ∧
      ∀ T : ℕ, ∃ q : QLPData m n, realizeQLP q ∈ positiveData m n ∧
        runFor (rationalEnumerationStep table) T (.inl 0) (realizeQLP q) = none := by
  obtain ⟨table, _, halts, correct⟩ := layeredLP_rational_enumeration_zero_cost m n
  refine ⟨table, halts, fun T => ?_⟩
  by_contra! bounded
  have bias (s : ℕ ⊕ ℕ) (p : LPLeaf m n)
      (hs : rationalEnumerationStep table s = .done p) : continuousBiases p.code := by
    cases s with
    | inl i => simp [rationalEnumerationStep] at hs
    | inr i =>
      simp [rationalEnumerationStep] at hs
      subst p
      exact constantLeaf_bias _
  obtain ⟨q, p, hq, hp, hcost⟩ :=
    layeredLP_rational_bounded_lower (rationalEnumerationStep table) (.inl 0) T bias (by
      intro q
      dsimp only
      intro hq
      cases hp : runFor (rationalEnumerationStep table) T (.inl 0) (realizeQLP q) with
      | none => exact (bounded q hq hp).elim
      | some p =>
        have valid := correct q T p hq hp
        exact ⟨p, rfl, valid.2.2⟩)
  have hzero := (correct q T p hq hp).1
  omega

end
end LPBounds
