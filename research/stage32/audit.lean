import LPBounds.FundedCharge24
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace Stage32Audit

/-- Translating a maximum to an old quote costs only the relative movement
of the coordinate and its competitors. -/
theorem anchorGap {ι : Type*} (S : Set ι) (i : ι) (r s : ι → ℝ) (w : ℝ)
    (hmax : ∀ j ∈ S, r j ≤ r i) (hmove : ∀ j ∈ S, s j - s i ≤ w) :
    ∀ j ∈ S, r j + s j ≤ r i + s i + w := by
  intro j hj
  linarith [hmax j hj, hmove j hj]

/-- If labels at an old price exclude a side at i, that coordinate cannot
maximize a compatible residual at the proposed price within this cone. -/
theorem excludeMaximizer {ι : Type*} (S : Set ι) (i : ι) (r s : ι → ℝ) (w : ℝ)
    (label : Prop) (hwrong : ¬ label)
    (hband : (∀ j ∈ S, r j+s j ≤ r i+s i+w) → label)
    (hmove : ∀ j ∈ S, s j-s i ≤ w) : ¬ (∀ j ∈ S, r j ≤ r i) := by
  intro hm
  exact hwrong (hband (anchorGap S i r s w hm hmove))

/-- At a true maximizing coordinate any certified prefix supplies the full
quota of already executed, threshold-violating children. -/
theorem prefixFailureCount {ι : Type*} (J : Finset ι) (price : ι → ℝ)
    (height : ι → ℝ) (p a t : ℝ) (quota : ℕ) (bad : t < a-p)
    (hm : quota ≤ (J.filter (fun j => price j ≤ p)).card)
    (hh : ∀ j ∈ J, a-price j ≤ height j) :
    quota ≤ (J.filter (fun j => t < height j)).card := by
  apply hm.trans (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨hj, hv⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj, by linarith [hh j hj]⟩

/-- Stopping after T real payments preserves the full scheduled lower charge
at a failed node. The unused baselines would have been nonpositive. -/
theorem shorterCashClock (T r m e b : ℝ) (hT : T ≤ r) (hm : r/2 ≤ m)
    (he : 0 ≤ e) (hb : b ≤ 0) : r*(e/2+b) ≤ m*e+T*b := by
  have h1 := mul_le_mul_of_nonneg_right hm he
  have h2 := mul_le_mul_of_nonpos_right hT hb
  linarith

/-- Evidence for an unchanged empirical distribution survives permutations of
its support even when every physical coordinate moves. -/
theorem permutedLeafMass {ι α : Type*} [Fintype ι] (π : Equiv.Perm ι)
    (x : ι → α) (mass : α → ℝ) : ∑ i, mass (x (π i)) = ∑ i, mass (x i) := by
  exact Equiv.sum_comp π (fun i => mass (x i))

/-- A typed integer dilation sends a half-open leaf to a leaf of at most
the dilated old width whenever the transported boundaries were retained. -/
theorem transportedLeafWidth (scale l r v b lo hi : ℤ) (hscale : 0 < scale)
    (hl : l ≤ v) (hr : v < r) (hleft : scale*l+b ≤ lo) (hright : hi ≤ scale*r+b) :
    scale*l+b ≤ scale*v+b ∧ scale*v+b < scale*r+b ∧ hi-lo ≤ scale*(r-l) := by
  have h1 := mul_le_mul_of_nonneg_left hl hscale.le
  have h2 := mul_lt_mul_of_pos_left hr hscale
  constructor
  · linarith
  constructor <;> linarith

/-- One bad-mass allowance at the long leaves suffices after a change of
witness. This bound can then be summed over real rebuilds. -/
theorem transportedMassBound {ι : Type*} (I : Finset ι) (μ Δ B : ι → ℝ)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (ht : ∀ i ∈ I, Δ i ≤ B i) :
    ∑ i ∈ I, μ i * Δ i ≤ ∑ i ∈ I, μ i * B i := by
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (ht i hi) (hμ i hi))

/-- For two nearly nonnegative orthogonal chart vectors, every other product
can cancel only a bounded amount of the j-th product. -/
theorem orthogonalEnvelope {ι : Type*} [DecidableEq ι] (I : Finset ι) (j : ι)
    (hmem : j ∈ I) (u v : ι → ℝ) (τ : ℝ) (hz : ∑ i ∈ I, u i*v i = 0)
    (hlo : ∀ i ∈ I.erase j, -(2*τ) ≤ u i*v i) :
    u j*v j ≤ (I.erase j).card * (2*τ) := by
  have hs := Finset.sum_le_sum hlo
  have he := Finset.sum_erase_add I (fun i => u i * v i) hmem
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  linarith

/-- A strictly positive separating objective kills the homogeneous recession
part of a nonnegative certificate. -/
theorem zeroRecessionCoordinate {ι : Type*} [Fintype ι] (a u : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, a i*u i ≤ 0) :
    ∀ i, u i = 0 := by
  intro i
  have hi : a i*u i ≤ ∑ j, a j*u j :=
    Finset.single_le_sum (f := fun j => a j*u j)
      (fun j _ => mul_nonneg (ha j).le (hu j)) (Finset.mem_univ i)
  by_contra h
  exact (not_lt_of_ge (hi.trans ht)) (mul_pos (ha i) (lt_of_le_of_ne (hu i) (Ne.symm h)))

/-- Logarithmic shrinkage inside consecutive epochs equals the endpoint
budget plus just the changes at the intervening dictionary versions. -/
theorem carriedDepthIdentity (a b : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a i-b i) =
      a 0-a n + ∑ i ∈ Finset.range n, (a (i+1)-b i) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- The same returned roots work for all coordinates if their individual
wrong-or-abstained budgets are uniform. -/
theorem jointVote {ι : Type*} (bad : ι → ℕ) (T K : ℕ)
    (bound : ∀ i, bad i ≤ K) (enough : 2*K+1 ≤ T) :
    ∀ i, K+1 ≤ T-bad i := by
  intro i
  have h := bound i
  omega

/-- Counting actual children per generation allows a mixture of short and
full nodes. The integer count avoids division or empty-generation cases. -/
theorem levelWidthBound (count : ℕ → ℕ) (u L n : ℕ)
    (hstart : count 0 ≤ L) (hstep : ∀ j < n, count (j+1) ≤ count j*u) :
    count n ≤ L*u^n := by
  induction n with
  | zero => simpa using hstart
  | succ k ih =>
    have hk := ih (fun j hj => hstep j (by omega))
    simpa [pow_succ, Nat.mul_assoc] using
      (hstep k (by omega)).trans (Nat.mul_le_mul_right u hk)

/-- The quadratic upper envelope in the calculation of the stationary
funding obstruction is attained at most at its vertex. -/
theorem fundingEnvelope (Q b x : ℝ) (hq : 0 < Q) : b*x-Q*x^2 ≤ b^2/(4*Q) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*Q)).mpr
  nlinarith [sq_nonneg (2*Q*x-b)]

private abbrev logWindow (x a b : ℝ) : Prop := a < Real.log x ∧ Real.log x < b

local macro "unit_log32 " x:term "," n:num : tactic => `(tactic|
  (have lo := Real.sum_range_le_log_div (x := $x) (by norm_num) (by norm_num) $n
   have hi := Real.log_div_le_sum_range_add (x := $x) (by norm_num) (by norm_num) $n
   norm_num [Finset.sum_range_succ] at lo hi
   constructor <;> linarith))

private theorem logTwo : logWindow 2 0.69314718055 0.69314718057 := by
  unit_log32 (1/3 : ℝ), 14

private theorem gainSix : logWindow (57487069/40000000) 0.3626805814 0.3626805816 := by
  unit_log32 (17487069/97487069 : ℝ), 9

private theorem gainFive : logWindow (171276867/125000000) 0.3149676150 0.3149676153 := by
  unit_log32 (46276867/296276867 : ℝ), 8

theorem phaseSixRate :
    let z : ℝ := 1.97247473102750
    let δ : ℝ := 0.12885134394927
    let g := z/(1+(z^2-1)*δ)
    Real.log 39359 / Real.log g < 29.17301 := by
  dsimp
  set g : ℝ := (1.97247473102750)/(1+((1.97247473102750)^2-1)*(0.12885134394927))
  have hg : 1 < g := by norm_num [g]
  have hbase : (57487069/40000000 : ℝ) ≤ g := by norm_num [g]
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 57487069/40000000) hbase
  have hr : logWindow (39359/32768) 0.1832722358 0.1832722361 := by
    unit_log32 (6591/72127 : ℝ), 7
  apply (div_lt_iff₀ (Real.log_pos hg)).mpr
  rw [show (39359 : ℝ) = (39359/32768) * (2 : ℝ)^15 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [logTwo.2, hr.2, gainSix.1]

theorem phaseFiveRate :
    let z : ℝ := 1.99344512130372
    let δ : ℝ := 0.15294828094018
    let g := z/(1+(z^2-1)*δ)
    Real.log 16069 / Real.log g < 30.74808 := by
  dsimp
  set g : ℝ := (1.99344512130372)/(1+((1.99344512130372)^2-1)*(0.15294828094018))
  have hg : 1 < g := by norm_num [g]
  have hbase : (171276867/125000000 : ℝ) ≤ g := by norm_num [g]
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 171276867/125000000) hbase
  have hr : logWindow (16069/8192) 0.6737338816 0.6737338819 := by
    unit_log32 (7877/24261 : ℝ), 13
  apply (div_lt_iff₀ (Real.log_pos hg)).mpr
  rw [show (16069 : ℝ) = (16069/8192) * (2 : ℝ)^13 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [logTwo.2, hr.2, gainFive.1]

theorem cappedSixRate :
    let z : ℝ := 1.97247473102750
    let δ : ℝ := 0.12885134394927
    let g := z/(1+(z^2-1)*δ)
    Real.log 26239 / Real.log g < 28.055 := by
  dsimp
  set g : ℝ := (1.97247473102750)/(1+((1.97247473102750)^2-1)*(0.12885134394927))
  have hg : 1 < g := by norm_num [g]
  have hbase : (57487069/40000000 : ℝ) ≤ g := by norm_num [g]
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 57487069/40000000) hbase
  have hr : logWindow (26239/16384) 0.4709416046 0.4709416049 := by
    unit_log32 (9855/42623 : ℝ), 10
  apply (div_lt_iff₀ (Real.log_pos hg)).mpr
  rw [show (26239 : ℝ) = (26239/16384) * (2 : ℝ)^14 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [logTwo.2, hr.2, gainSix.1]

theorem cappedFiveRate :
    let z : ℝ := 1.99344512130372
    let δ : ℝ := 0.15294828094018
    let g := z/(1+(z^2-1)*δ)
    Real.log 10712 / Real.log g < 29.461 := by
  dsimp
  set g : ℝ := (1.99344512130372)/(1+((1.99344512130372)^2-1)*(0.15294828094018))
  have hg : 1 < g := by norm_num [g]
  have hbase : (171276867/125000000 : ℝ) ≤ g := by norm_num [g]
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 171276867/125000000) hbase
  have hr : logWindow (10712/8192) 0.2682065400 0.2682065402 := by
    unit_log32 (315/2363 : ℝ), 8
  apply (div_lt_iff₀ (Real.log_pos hg)).mpr
  rw [show (10712 : ℝ) = (10712/8192) * (2 : ℝ)^13 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [logTwo.2, hr.2, gainFive.1]

theorem phaseCashConservation {ι : Type*} (I : Finset ι) (w η g : ι → ℝ)
    (hclear : ∑ i ∈ I, (w i*η i)*g i ≤ 0) :
    ∑ i ∈ I, w i*(1+η i*g i) ≤ ∑ i ∈ I, w i := by
  have hx (i : ι) : w i*(1+η i*g i) = w i+(w i*η i)*g i := by ring
  simp_rw [hx]
  rw [Finset.sum_add_distrib]
  linarith

theorem phaseClocks :
    let s : ℚ := 29.17301
    let f : ℚ := 30.74808
    let q : ℚ := 29.173010001
    let p : ℚ := 28.224234988
    let fee : ℚ := 1/10^6
    q/s > 1 ∧ p/s+1/f > 1 ∧ 64*q/1867072641 ≤ fee ∧
      64*p/1806351040 ≤ fee ∧ max (89/4) (6+q+7+fee) = 42.173011001 ∧
      max (89/4) (max (6+p+8+fee) (6+p+1+7+fee)) = 42.224235988 := by norm_num

theorem cappedClocks :
    let s : ℚ := 28.055
    let f : ℚ := 29.461
    let q : ℚ := 28.055000001
    let p : ℚ := 27.102724110
    let fee : ℚ := 1/10^6
    q/s > 1 ∧ p/s+1/f > 1 ∧ max (89/4) (6+q+7+fee) = 41.055001001 ∧
      max (89/4) (max (6+p+8+fee) (6+p+1+7+fee)) = 41.102725110 := by norm_num

/-- A guarded root with N^5 total searches saves one power in either
funded schedule, including the unchanged at-risk quote peak. -/
theorem carriedBudgets :
    max (89/4) (5+29.173010001+7+1/10^6 : ℚ) = 41.173011001 ∧
    max (89/4) (5+28.224234988+8+1/10^6 : ℚ) = 41.224235988 ∧
    (81/4 : ℚ) < 23 := by norm_num

#print axioms anchorGap
#print axioms excludeMaximizer
#print axioms prefixFailureCount
#print axioms shorterCashClock
#print axioms permutedLeafMass
#print axioms transportedLeafWidth
#print axioms transportedMassBound
#print axioms orthogonalEnvelope
#print axioms zeroRecessionCoordinate
#print axioms carriedDepthIdentity
#print axioms jointVote
#print axioms levelWidthBound
#print axioms fundingEnvelope
#print axioms phaseSixRate
#print axioms phaseFiveRate
#print axioms cappedSixRate
#print axioms cappedFiveRate
#print axioms phaseCashConservation
#print axioms phaseClocks
#print axioms cappedClocks
#print axioms carriedBudgets

end Stage32Audit
