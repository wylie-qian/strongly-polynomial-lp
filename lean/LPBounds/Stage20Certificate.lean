import LPBounds.Stage20Greedy

/-!
# The finite certificate-or-descent algorithm

The queried sets are exactly the chain prefixes used by the recursively
defined greedy calls, together with the empty initialization query.
Their minimum is attained, and the full projected iteration proves its
gap against the averaged modular lower certificate. No gap, convergence,
optimal iterate, or small-gradient condition is a premise.
-/

namespace LPBounds

open scoped BigOperators
noncomputable section

def stage20QuerySets (n T : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n) :
    Finset (Finset ℕ) :=
  insert ∅ ((Finset.range T).biUnion fun t =>
    (Finset.range (n+1)).image fun k =>
      (Finset.range k).image (sorter.order
        (stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t)))

def stage20RunAverage (n : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n) : ℕ → ℝ :=
  stage20Average (256*n) (stage20Gradient (1/32) (stage20GreedyOracle n f sorter))

theorem stage20_query_empty (n T : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n) :
    ∅ ∈ stage20QuerySets n T f sorter := Finset.mem_insert_self ..

theorem stage20_query_chain (n T : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n)
    (t k : ℕ) (ht : t < T) (hk : k ≤ n) :
    (Finset.range k).image (sorter.order
      (stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t)) ∈
        stage20QuerySets n T f sorter := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨t, Finset.mem_range.mpr ht, ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩

/-- Every gradient coordinate needed by the finite trajectory is the
difference of two values in the stated chain-query schedule. Coordinates
outside the finite ground set are never needed by this algorithm. -/
theorem stage20_gradient_queries (n T : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n)
    (t i : ℕ) (ht : t < T) (hi : i < n) :
    ∃ before ∈ stage20QuerySets n T f sorter,
      ∃ after ∈ stage20QuerySets n T f sorter,
        stage20Gradient (1/32) (stage20GreedyOracle n f sorter) t i = f after - f before := by
  let x := stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t
  let j := (sorter.order x).symm i
  have hj : j < n := stage20_sorter_inverse_mem n sorter x i hi
  refine ⟨(Finset.range j).image (sorter.order x),
    stage20_query_chain n T f sorter t j ht (by omega),
    (Finset.range (j+1)).image (sorter.order x),
    stage20_query_chain n T f sorter t (j+1) ht (by omega), ?_⟩
  rfl

theorem stage20_query_subset (n T : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n)
    (s : Finset ℕ) (hs : s ∈ stage20QuerySets n T f sorter) :
    s ⊆ Finset.range n := by
  rcases Finset.mem_insert.mp hs with rfl | hs
  · exact Finset.empty_subset _
  · obtain ⟨t, _ht, hchain⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hchain
    have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [← sorter.ground (stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t)]
    exact Finset.image_subset_image (Finset.range_mono hk')

theorem stage20_query_min (n T : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n) :
    ∃ best ∈ stage20QuerySets n T f sorter,
      ∀ s ∈ stage20QuerySets n T f sorter, f best ≤ f s :=
  (stage20QuerySets n T f sorter).exists_min_image f
    ⟨∅, stage20_query_empty n T f sorter⟩

/-- The number of distinct queried sets is bounded by the actual finite
chain-evaluation schedule: one initialization and n+1 values per step. -/
theorem stage20_query_card (n T : ℕ) (f : Finset ℕ → ℝ) (sorter : Stage20Sorter n) :
    (stage20QuerySets n T f sorter).card ≤ 1 + T*(n+1) := by
  unfold stage20QuerySets
  calc
    _ ≤ 1 + ((Finset.range T).biUnion fun t =>
        (Finset.range (n+1)).image fun k =>
          (Finset.range k).image (sorter.order
            (stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t))).card := by
      have h := Finset.card_insert_le ∅ ((Finset.range T).biUnion fun t =>
        (Finset.range (n+1)).image fun k =>
          (Finset.range k).image (sorter.order
            (stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t)))
      omega
    _ ≤ 1 + ∑ t ∈ Finset.range T,
        ((Finset.range (n+1)).image fun k =>
          (Finset.range k).image (sorter.order
            (stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t))).card :=
      Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ _t ∈ Finset.range T, (n+1) := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro t _ht
      exact (Finset.card_image_le).trans_eq (Finset.card_range _)
    _ = _ := by simp

theorem stage20_query_schedule_quadratic (n : ℕ) (hn : 0 < n) :
    1 + (256*n)*(n+1) ≤ 513*n^2 := by
  nlinarith

/-- Every gradient in the actual run is a base, hence its average is a
base. The average is defined from all 256*n actual recursive oracle calls. -/
theorem stage20_run_average_base (n : ℕ) (hn : 0 < n) (f : Finset ℕ → ℝ)
    (sorter : Stage20Sorter n) (hsub : stage19Submodular f) (hzero : f ∅ = 0) :
    stage19Base n f (stage20RunAverage n f sorter) := by
  apply stage20_average_base n (256*n) (by omega) f
  intro t _ht
  exact stage20_greedy_base n f sorter _ hsub hzero

/-- The actual queried-chain minimum satisfies the advertised 1/8 gap.
The norm premise of the generic regret theorem is discharged from
submodularity, normalization, and the value upper bound. -/
theorem stage20_queried_gap (n : ℕ) (hn : 0 < n) (f : Finset ℕ → ℝ)
    (sorter : Stage20Sorter n) (hsub : stage19Submodular f)
    (hzero : f ∅ = 0) (htotal : f (Finset.range n) = 0)
    (hupper : ∀ s, s ⊆ Finset.range n → f s ≤ 1) :
    ∃ best ∈ stage20QuerySets n (256*n) f sorter,
      best ⊆ Finset.range n ∧
      f best - stage20DualValue n (stage20RunAverage n f sorter) ≤ 1/8 := by
  obtain ⟨best, hbest, hmin⟩ := stage20_query_min n (256*n) f sorter
  refine ⟨best, hbest, stage20_query_subset n (256*n) f sorter best hbest, ?_⟩
  have hT : (0 : ℝ) < (256*n : ℕ) := by positivity
  have hzero' : f best ≤ 0 := by
    simpa [hzero] using hmin ∅ (stage20_query_empty n (256*n) f sorter)
  have hlin (t : ℕ) (ht : t < 256*n) :
      f best ≤ stage20Dot n
        (stage20Gradient (1/32) (stage20GreedyOracle n f sorter) t)
        (stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t) := by
    apply stage20_chain_linear_bound n hn f sorter _ hzero
      (fun i _ => stage20_iterate_box _ _ t i) (f best) hzero'
    intro k hk
    exact hmin _ (stage20_query_chain n (256*n) f sorter t k ht hk)
  have havg : f best ≤
      (∑ t ∈ Finset.range (256*n), stage20Dot n
        (stage20Gradient (1/32) (stage20GreedyOracle n f sorter) t)
        (stage20Iterate (1/32) (stage20GreedyOracle n f sorter) t)) /
          ((256*n : ℕ) : ℝ) := by
    apply (le_div_iff₀ hT).mpr
    calc
      _ = ∑ _t ∈ Finset.range (256*n), f best := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun t ht => hlin t (Finset.mem_range.mp ht)
  have hgap := stage20_gap_256 n hn (stage20GreedyOracle n f sorter)
    (fun _t _ht => stage20_greedy_norm n f sorter _ hsub hzero htotal hupper)
  change _ - stage20DualValue n (stage20RunAverage n f sorter) ≤ 1/8 at hgap
  linarith

/-- A complete finite algorithm: either the computable dual certificate
passes, covering every direction, or one of the actually evaluated
chain prefixes has value strictly below -3/8. -/
theorem stage20_certificate_or_descent (n : ℕ) (hn : 0 < n) (f : Finset ℕ → ℝ)
    (sorter : Stage20Sorter n) (hsub : stage19Submodular f)
    (hzero : f ∅ = 0) (htotal : f (Finset.range n) = 0)
    (hupper : ∀ s, s ⊆ Finset.range n → f s ≤ 1) :
    ∃ best ∈ stage20QuerySets n (256*n) f sorter,
      best ⊆ Finset.range n ∧
      ((-(1/2 : ℝ) ≤ stage20DualValue n (stage20RunAverage n f sorter) ∧
        ∀ s, s ⊆ Finset.range n → -(1/2 : ℝ) ≤ f s) ∨ f best < -(3/8 : ℝ)) := by
  obtain ⟨best, hb, hbs, hgap⟩ := stage20_queried_gap n hn f sorter hsub hzero htotal hupper
  refine ⟨best, hb, hbs, ?_⟩
  by_cases hc : -(1/2 : ℝ) ≤ stage20DualValue n (stage20RunAverage n f sorter)
  · exact Or.inl ⟨hc, stage19_base_certificate n f _
      (stage20_run_average_base n hn f sorter hsub hzero) _ hc⟩
  · right
    push Not at hc
    linarith

/-- The end-to-end finite-oracle theorem uses the concrete merge sorter;
there is no assumed sorting oracle or assumed regret/gap inequality. -/
theorem stage20_canonical_certificate_or_descent (n : ℕ) (hn : 0 < n)
    (f : Finset ℕ → ℝ) (hsub : stage19Submodular f)
    (hzero : f ∅ = 0) (htotal : f (Finset.range n) = 0)
    (hupper : ∀ s, s ⊆ Finset.range n → f s ≤ 1) :
    ∃ best ∈ stage20QuerySets n (256*n) f (stage20CanonicalSorter n),
      best ⊆ Finset.range n ∧
      ((-(1/2 : ℝ) ≤ stage20DualValue n (stage20RunAverage n f (stage20CanonicalSorter n)) ∧
        ∀ s, s ⊆ Finset.range n → -(1/2 : ℝ) ≤ f s) ∨ f best < -(3/8 : ℝ)) :=
  stage20_certificate_or_descent n hn f (stage20CanonicalSorter n) hsub hzero htotal hupper

end
end LPBounds
