import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Returning an independent price block from its inherited median range.
All prices and bids below are in a slot's signed coordinate; subtracting
the inherited threshold turns the required surplus bound into zero. -/

namespace LPBounds

/-- Lower-quantile bounds from a known prefix and the total unknown weight.
The cumulative distribution may have atoms and the lower quantile resolves ties. -/
theorem roots23_median_box {K : Type*} [LinearOrder K] (knownMass full : K → ℝ)
    (tail half : ℝ) (lo hi median : K)
    (hadd : ∀ q, knownMass q ≤ full q ∧ full q ≤ knownMass q + tail)
    (hlo : ∀ q, q < lo → knownMass q + tail < half) (hhi : half ≤ knownMass hi)
    (hmedian : half ≤ full median) (hbefore : ∀ q, q < median → full q < half) :
    lo ≤ median ∧ median ≤ hi := by
  constructor
  · by_contra! h
    exact (not_lt_of_ge hmedian) ((hadd median).2.trans_lt (hlo median h))
  · by_contra! h
    exact (not_lt_of_ge (hhi.trans (hadd hi).1)) (hbefore hi h)

/-- Each internal coordinate of an ordinary median lies between two child
coordinates. The children witnessing the two bounds may depend on the slot. -/
theorem roots23_return_box {V I : Type*} (height : V → ℕ) (leaf : V → Prop)
    (value : V → I → ℤ) (lo hi : I → ℤ)
    (hleaf : ∀ v, leaf v → ∀ i, lo i ≤ value v i ∧ value v i ≤ hi i)
    (hchild : ∀ v, ¬leaf v → ∀ i,
      (∃ w, height w < height v ∧ value w i ≤ value v i) ∧
      (∃ w, height w < height v ∧ value v i ≤ value w i)) :
    ∀ v i, lo i ≤ value v i ∧ value v i ≤ hi i := by
  intro v
  induction v using (measure height).wf.induction with
  | h v ih =>
    intro i
    by_cases h : leaf v
    · exact hleaf v h i
    · obtain ⟨⟨a, ha, hda⟩, ⟨b, hb, hdb⟩⟩ := hchild v h i
      exact ⟨(ih a ha i).1.trans hda, hdb.trans (ih b hb i).2⟩

/-- A hypothetical successful completion in the leaf box bounds the demand
at every slot. The completion may be different for different hypotheses. -/
theorem roots23_cap_of_completion {I : Type*} (s : Finset I)
    (bid quote cap : I → ℤ) (t : ℤ)
    (hs : ∀ i ∈ s, bid i - quote i ≤ t) (hb : ∀ i ∈ s, quote i ≤ cap i) :
    ∀ i ∈ s, bid i - t ≤ cap i := by
  intro i hi
  linarith [hs i hi, hb i hi]

/-- At an outward-labelled corner each maximizing slot has been placed at
its own signed upper price. Every bid in the hypothesis is met. -/
theorem roots23_outward_corner {I : Type*} (s : Finset I)
    (bid cap quote : I → ℤ) (correct : I → Prop)
    (hb : ∀ i ∈ s, bid i ≤ cap i)
    (hz : ∀ i ∈ s, (∀ j ∈ s, bid j - quote j ≤ bid i - quote i) → correct i)
    (hout : ∀ i ∈ s, correct i → quote i = cap i) :
    ∀ i ∈ s, bid i ≤ quote i := by
  intro i hi
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j => bid j - quote j) ⟨i, hi⟩
  have hc := hout j hj (hz j hj hmax)
  have hle := hmax i hi
  linarith [hb j hj]

/-- In an integral box of width at most one, a bid that needs its favourable
endpoint has doubled midpoint surplus exactly one, attaining the maximum.
Hence one midpoint reply selects a feasible corner in every coordinate. -/
theorem roots23_unit_midpoint {I : Type*} (s : Finset I)
    (bid lo hi : I → ℤ) (correct : I → Prop) [DecidablePred correct]
    (hb : ∀ i ∈ s, bid i ≤ hi i) (width : ∀ i ∈ s, hi i ≤ lo i + 1)
    (hz : ∀ i ∈ s, (∀ j ∈ s, 2*bid j-lo j-hi j ≤ 2*bid i-lo i-hi i) → correct i) :
    ∀ i ∈ s, bid i ≤ (if correct i then hi i else lo i) := by
  intro i hi'
  by_cases h : correct i
  · simpa [h] using hb i hi'
  · simp only [h, ↓reduceIte]
    by_contra! paid
    apply h (hz i hi' ?_)
    intro j hj
    have wi := width i hi'
    have bi := hb i hi'
    have wj := width j hj
    have bj := hb j hj
    omega

/-- A real matrix can reveal the sign of every slot within g of the top.
One query then fixes an entire, possibly high-dimensional, integer box. -/
theorem roots23_margin_corner {I : Type*} (s : Finset I) (bid lo hi middle : I → ℤ)
    (correct : I → Prop) [DecidablePred correct] (left right g : ℤ)
    (hb : ∀ i ∈ s, bid i ≤ hi i) (hl : ∀ i ∈ s, middle i - lo i ≤ left)
    (hr : ∀ i ∈ s, hi i - middle i ≤ right) (width : left + right ≤ g + 1)
    (visible : ∀ i ∈ s,
      (∀ j ∈ s, bid j - middle j ≤ bid i - middle i + g) → correct i) :
    ∀ i ∈ s, bid i ≤ (if correct i then hi i else lo i) := by
  intro i hi'
  by_cases h : correct i
  · simpa [h] using hb i hi'
  · simp only [h, ↓reduceIte]
    by_contra! paid
    apply h (visible i hi' ?_)
    intro j hj
    have := hl i hi'
    have := hr j hj
    have := hb j hj
    omega

/-- Rounding every physical midpoint down leaves complementary floor and
ceiling radii; their sum is the maximal width, even in a signed coordinate. -/
theorem roots23_midpoint_split (l u w : ℤ) (h : u-l ≤ w) :
    (l + (u-l)/2) - l ≤ w/2 ∧ u - (l + (u-l)/2) ≤ (w+1)/2 ∧
    (w+1)/2 + w/2 = w := by omega

/-- With r the ceiling of sqrt(n), the precision of the reference chart
separates two opposite slots at threshold 1/(16r). -/
theorem roots23_soft_separation (n r δ : ℝ) (hn : 0 < n) (hr : 0 < r)
    (hs : r^2 ≤ 4*n) (hδ : 0 ≤ δ) (hprec : 2000000*n^2*δ ≤ 1) :
    7*n*δ < 1/(4096*r^2) := by
  apply (lt_div_iff₀ (by positivity : 0 < 4096*r^2)).2
  have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ 28672*n*δ by positivity)
  have hd : 0 ≤ n^2*δ := by positivity
  nlinarith

/-- With a single unfixed coordinate, an incorrect label strictly bounds its
translated bid, since every other coordinate has nonpositive surplus. -/
theorem roots23_axis_cut {I : Type*} (s : Finset I) (score : I → ℤ)
    (i : I) (correct : I → Prop)
    (frozen : ∀ j ∈ s, j ≠ i → score j ≤ 0)
    (hz : (∀ j ∈ s, score j ≤ score i) → correct i) (hwrong : ¬correct i) :
    score i ≤ -1 := by
  by_contra! bad
  apply hwrong (hz ?_)
  intro j hj
  by_cases h : j = i
  · simp [h]
  · have := frozen j hj h
    omega

/-- Both possible integral midpoint updates leave at most half of the
remaining integer prices, including the final two-price interval. -/
theorem roots23_halve_count (n : ℕ) (hn : 2 ≤ n) :
    n - (n-1)/2 - 1 ≤ n/2 ∧ max 1 ((n-1)/2) ≤ n/2 := by
  omega

def roots23Clamp (lo hi y : ℤ) : ℤ := min hi (max lo y)

/-- A nonnegative winner whose simulated price is interior also wins after
clipping every query to the known box. Clipped high-price rivals reach at
most zero; clipping a low price can only lower its surplus. -/
theorem roots23_clipped_winner {I : Type*} (s : Finset I) (bid lo hi y : I → ℤ)
    (i : I) (hin : lo i ≤ y i ∧ y i ≤ hi i)
    (hb : ∀ j ∈ s, bid j ≤ hi j) (hwin : ∀ j ∈ s, bid j-y j ≤ bid i-y i)
    (hpos : 0 ≤ bid i-y i) :
    ∀ j ∈ s, bid j - roots23Clamp (lo j) (hi j) (y j) ≤
      bid i - roots23Clamp (lo i) (hi i) (y i) := by
  intro j hj
  have heq : roots23Clamp (lo i) (hi i) (y i) = y i := by
    simp [roots23Clamp, max_eq_right hin.1, min_eq_right hin.2]
  rw [heq]
  by_cases h : hi j ≤ max (lo j) (y j)
  · rw [roots23Clamp, min_eq_left h]
    linarith [hb j hj]
  · rw [roots23Clamp, min_eq_right (le_of_not_ge h)]
    linarith [hwin j hj, le_max_right (lo j) (y j)]

end LPBounds
