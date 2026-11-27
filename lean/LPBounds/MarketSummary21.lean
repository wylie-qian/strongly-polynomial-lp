import LPBounds.UpperParameters
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Deterministic approximate clearing for bounded-size menus.
The error bounds concern every possible feedback vector at the chosen price.
Only the measure used to find the price is summarized. Settlement uses the
true wealth of each expert. -/

namespace LPBounds

noncomputable section
open scoped BigOperators

/-- Subtract the same fee from every gain, including an abstaining expert's. -/
theorem marketSummary_settlement_identity {I : Type*} (s : Finset I) (w g : I → ℝ)
    (η fee : ℝ) :
    ∑ i ∈ s, w i * (1 + η * (g i - fee)) =
      (∑ i ∈ s, w i) + η * ((∑ i ∈ s, w i * g i) - fee * ∑ i ∈ s, w i) := by
  simp only [mul_add, mul_one, mul_sub, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_sub_distrib]
  simp only [mul_left_comm, mul_comm]

/-- Approximate clearing suffices at every split. A child's returned total is
    bounded by the total that it received at this split. -/
theorem marketSummary_conservation {I : Type*} (s : Finset I) (w g child : I → ℝ)
    {η fee c : ℝ} (hη : 0 ≤ η) (hc : c ≤ 1)
    (hprice : ∑ i ∈ s, w i * g i ≤ fee * ∑ i ∈ s, w i)
    (hchild : ∑ i ∈ s, child i ≤ c * ∑ i ∈ s, w i) :
    ∑ i ∈ s, ((1-c) * (w i * (1+η*(g i-fee))) + child i) ≤ ∑ i ∈ s, w i := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, marketSummary_settlement_identity]
  have hterm := mul_nonpos_of_nonneg_of_nonpos hη (sub_nonpos.mpr hprice)
  have hpark := mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_right hterm : (∑ i ∈ s, w i) +
      η * ((∑ i ∈ s, w i * g i) - fee * ∑ i ∈ s, w i) ≤ _) (sub_nonneg.mpr hc)
  linarith [add_le_add hpark hchild]

/-- Compression by cell representatives preserves the mass in every cell.
    Evaluating the grouped score equals giving each input its representative's score. -/
theorem marketSummary_representatives {I J : Type*} [Fintype J] [DecidableEq J]
    (s : Finset I) (group : I → J) (rep : J → I) (w g : I → ℝ) :
    (∑ j, (∑ i ∈ s, if group i = j then w i else 0) * g (rep j)) =
      ∑ i ∈ s, w i * g (rep (group i)) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

/-- Only cells crossing a queried gain comparison can make an error. Their
    total mass times the oscillation of the gain bounds the absolute error. -/
theorem marketSummary_crossing_mass {I : Type*} (s : Finset I) (w g sample : I → ℝ)
    (bad : I → Prop) [DecidablePred bad] {δ : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, |g i| ≤ 1)
    (hs : ∀ i ∈ s, |sample i| ≤ 1)
    (hexact : ∀ i ∈ s, ¬bad i → g i = sample i)
    (hmass : (∑ i ∈ s, if bad i then w i else 0) ≤ δ * ∑ i ∈ s, w i) :
    |(∑ i ∈ s, w i * g i) - ∑ i ∈ s, w i * sample i| ≤
      2 * δ * ∑ i ∈ s, w i := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |w i * g i - w i * sample i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, 2 * (if bad i then w i else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hb : bad i
      · simp only [hb, ite_true, ← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
        have hdiff : |g i - sample i| ≤ 2 := by
          have h1 := abs_le.mp (hg i hi)
          have h2 := abs_le.mp (hs i hi)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [mul_le_mul_of_nonneg_left hdiff (hw i hi)]
      · simp [hb, hexact i hi hb]
    _ = 2 * ∑ i ∈ s, (if bad i then w i else 0) := Finset.mul_sum .. |>.symm
    _ ≤ _ := by linarith

/-- A threshold crosses at most one selected strip per direction. Each
    expert is only charged once in the union, even when several comparisons tie. -/
theorem marketSummary_union_mass {I J : Type*} (s : Finset I) (dirs : Finset J)
    (w : I → ℝ) (cross : J → I → Prop) [∀ j, DecidablePred (cross j)] {δ : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hstrip : ∀ j ∈ dirs, (∑ i ∈ s, if cross j i then w i else 0) ≤ δ * ∑ i ∈ s, w i) :
    (∑ i ∈ s, if ∃ j ∈ dirs, cross j i then w i else 0) ≤
      dirs.card * δ * ∑ i ∈ s, w i := by
  classical
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ dirs, (if cross j i then w i else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      have hnonneg (j) (_ : j ∈ dirs) : 0 ≤ (if cross j i then w i else 0) := by
        split <;> simp_all
      by_cases hc : ∃ j ∈ dirs, cross j i
      · obtain ⟨j, hj, hj'⟩ := hc
        have hsingle := Finset.single_le_sum hnonneg hj
        simpa [hj', show ∃ j ∈ dirs, cross j i from ⟨j, hj, hj'⟩] using hsingle
      · simpa [hc] using Finset.sum_nonneg hnonneg
    _ = ∑ j ∈ dirs, ∑ i ∈ s, (if cross j i then w i else 0) := Finset.sum_comm
    _ ≤ ∑ _j ∈ dirs, δ * ∑ i ∈ s, w i := Finset.sum_le_sum hstrip
    _ = _ := by simp [mul_assoc]

/-- Uniform gain approximation for the actual weighted representatives. The
    gain may depend arbitrarily on every three-way comparison, including ties. -/
theorem marketSummary_uniform_score {I C D : Type*} [Fintype C] [DecidableEq C] [Fintype D]
    (s : Finset I) (group : I → C) (rep : C → I) (w : I → ℝ)
    (sign : I → D → Ordering) (gain : (D → Ordering) → ℝ)
    (cross : D → I → Prop) [∀ d, DecidablePred (cross d)] {δ : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ a, |gain a| ≤ 1)
    (hstrip : ∀ d, (∑ i ∈ s, if cross d i then w i else 0) ≤ δ * ∑ i ∈ s, w i)
    (hsame : ∀ i ∈ s, ∀ d, ¬cross d i → sign i d = sign (rep (group i)) d) :
    |(∑ i ∈ s, w i * gain (sign i)) -
      ∑ c, (∑ i ∈ s, if group i = c then w i else 0) * gain (sign (rep c))| ≤
        2 * (Fintype.card D * δ) * ∑ i ∈ s, w i := by
  classical
  rw [marketSummary_representatives s group rep w (fun i => gain (sign i))]
  have hbad := marketSummary_union_mass s Finset.univ w cross hw (fun d _ => hstrip d)
  apply marketSummary_crossing_mass s w (fun i => gain (sign i))
    (fun i => gain (sign (rep (group i)))) (fun i => ∃ d ∈ Finset.univ, cross d i)
    hw (fun i _ => hg _) (fun i _ => hg _) _ (by simpa using hbad)
  intro i hi good
  apply congrArg gain
  funext d
  exact hsame i hi d (fun hc => good ⟨d, Finset.mem_univ _, hc⟩)

/-- Five slots plus the outside option give fifteen comparisons. A marked
    strip of mass at most 1280/K per comparison gives total error 38400/K. -/
theorem marketSummary_five_slot_uniform_score {I C : Type*} [Fintype C] [DecidableEq C]
    (s : Finset I) (group : I → C) (rep : C → I) (w : I → ℝ)
    (sign : I → Fin 15 → Ordering) (gain : (Fin 15 → Ordering) → ℝ)
    (cross : Fin 15 → I → Prop) [∀ d, DecidablePred (cross d)] {K : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ a, |gain a| ≤ 1)
    (hstrip : ∀ d, (∑ i ∈ s, if cross d i then w i else 0) ≤ (1280/K) * ∑ i ∈ s, w i)
    (hsame : ∀ i ∈ s, ∀ d, ¬cross d i → sign i d = sign (rep (group i)) d) :
    |(∑ i ∈ s, w i * gain (sign i)) -
      ∑ c, (∑ i ∈ s, if group i = c then w i else 0) * gain (sign (rep c))| ≤
        (38400/K) * ∑ i ∈ s, w i := by
  calc
    _ ≤ 2 * (Fintype.card (Fin 15) * (1280/K)) * ∑ i ∈ s, w i :=
      marketSummary_uniform_score s group rep w sign gain cross hw hg hstrip hsame
    _ = _ := by
      simp only [Fintype.card_fin, Nat.cast_ofNat, div_eq_mul_inv]
      ring

/-- The same relative error bound works after applying each row of a
    nonnegative lazy map to measures, or summing children with unit coefficients.
    The moments may be signed and the matrix coefficients are nonnegative. -/
theorem marketSummary_positive_mix {I : Type*} (s : Finset I) (a x y mass : I → ℝ)
    {ε : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (he : ∀ i ∈ s, |x i - y i| ≤ ε * mass i) :
    |(∑ i ∈ s, a i * x i) - ∑ i ∈ s, a i * y i| ≤ ε * ∑ i ∈ s, a i * mass i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (ha i hi), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he i hi) (ha i hi)

/-- Any number of successive positive updates leaves the relative-error
    allowance per component unchanged, with the current exact mass. -/
theorem marketSummary_lazy_updates {I : Type*} [Fintype I] (a : ℕ → I → I → ℝ)
    (trueStat estimate mass : ℕ → I → ℝ) {ε : ℝ}
    (ha : ∀ n i j, 0 ≤ a n i j)
    (htrue : ∀ n i, trueStat (n+1) i = ∑ j, a n i j * trueStat n j)
    (hest : ∀ n i, estimate (n+1) i = ∑ j, a n i j * estimate n j)
    (hmass : ∀ n i, mass (n+1) i = ∑ j, a n i j * mass n j)
    (hinit : ∀ i, |trueStat 0 i - estimate 0 i| ≤ ε * mass 0 i) (n : ℕ) :
    ∀ i, |trueStat n i - estimate n i| ≤ ε * mass n i := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    intro i
    rw [htrue, hest, hmass]
    exact marketSummary_positive_mix Finset.univ (a n i) (trueStat n) (estimate n) (mass n)
      (fun j _ => ha n i j) (fun j _ => ih j)

/-- Replacing a snapshot by a new summary adds its own error once. This
    recurrence is over spatial summary levels, with common exact total mass. -/
theorem marketSummary_depth_error (stat : ℕ → ℝ) {M step : ℝ}
    (adjacent : ∀ k, |stat k - stat (k+1)| ≤ step * M) (n : ℕ) :
    |stat 0 - stat n| ≤ (n : ℝ) * step * M := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      _ = |(stat 0 - stat k) + (stat k - stat (k+1))| := by ring_nf
      _ ≤ |stat 0 - stat k| + |stat k - stat (k+1)| := abs_add_le ..
      _ ≤ (k : ℝ)*step*M + step*M := add_le_add ih (adjacent k)
      _ = _ := by push_cast; ring

/-- An exact minimizer for the summary can be used at actual wealth when its
    one-sided gain error is small for the feedback that later materializes. -/
theorem marketSummary_exact_charge {trueGain estimated mass fee : ℝ}
    (hclear : estimated ≤ 0) (herr : |trueGain - estimated| ≤ fee * mass) :
    trueGain ≤ fee * mass := by
  have h := (abs_le.mp herr).2
  linarith

/-- Every expert, including a future-pivot expert whose present gain is zero,
    loses at most one fee in log wealth per settlement. -/
theorem marketSummary_log_loss {η fee g : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hf : 0 ≤ fee) (hf' : fee ≤ 1) (hg : -1 ≤ g) :
    0 < 1+η*(g-fee) ∧ Real.log (1+η*g) - fee ≤ Real.log (1+η*(g-fee)) := by
  have hbase : 1-2*η ≤ 1+η*(g-fee) := by
    nlinarith [mul_nonneg hη (show 0 ≤ g - fee + 2 by linarith)]
  have hp : 0 < 1+η*(g-fee) := by linarith
  have hq : 0 < 1+η*g := by nlinarith [mul_nonneg hη hf]
  have hx : (1+η*g) / (1+η*(g-fee)) ≤ 1 + fee := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hf (show 0 ≤ 1+η*(g-fee)-η by linarith)]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at hlog
  exact ⟨hp, by linarith⟩

/-- The same bound accumulates on the actual product of consecutive charged
    growth factors, independently of changing gains. -/
theorem marketSummary_log_product {I : Type*} (s : Finset I) (g : I → ℝ)
    {η fee : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hf : 0 ≤ fee) (hf' : fee ≤ 1)
    (hg : ∀ i ∈ s, -1 ≤ g i) :
    (∑ i ∈ s, Real.log (1+η*g i)) - s.card * fee ≤
      Real.log (∏ i ∈ s, (1+η*(g i-fee))) := by
  have h i hi := marketSummary_log_loss hη hη' hf hf' (hg i hi)
  rw [Real.log_prod (fun i hi => (h i hi).1.ne')]
  calc
    _ = ∑ i ∈ s, (Real.log (1+η*g i) - fee) := by simp [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun i hi => (h i hi).2

/-- The loss on one probe under all the parent's analysis weights, including
    its parked future descriptions, is at most total analysis mass times the fee. -/
theorem marketSummary_weighted_loss {I : Type*} (s : Finset I) (π g : I → ℝ)
    {η fee M : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hf : 0 ≤ fee) (hf' : fee ≤ 1)
    (hg : ∀ i ∈ s, -1 ≤ g i) (hw : ∀ i ∈ s, 0 ≤ π i) (hM : ∑ i ∈ s, π i ≤ M) :
    (∑ i ∈ s, π i * Real.log (1+η*g i)) - M*fee ≤
      ∑ i ∈ s, π i * Real.log (1+η*(g i-fee)) := by
  calc
    _ ≤ (∑ i ∈ s, π i * Real.log (1+η*g i)) - (∑ i ∈ s, π i) * fee :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hM hf) _
    _ = ∑ i ∈ s, π i * (Real.log (1+η*g i) - fee) := by
      simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (marketSummary_log_loss hη hη' hf hf' (hg i hi)).2 (hw i hi)

/-- Coordinatewise integer rounding of a convex interpolation to a fixed
    feasible endpoint. -/
def marketSummary_contract {I : Type*} (t : ℝ) (v x : I → ℤ) (i : I) : ℤ :=
  ⌊(1-t)*(x i : ℝ) + t*(v i : ℝ)⌋

/-- Every integral difference constraint shared by the endpoints survives
    coordinatewise rounding. -/
theorem marketSummary_contract_feasible {I : Type*} {t : ℝ} (v x : I → ℤ) (i j : I)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) {b : ℤ} (hx : x i ≤ x j + b) (hv : v i ≤ v j + b) :
    marketSummary_contract t v x i ≤ marketSummary_contract t v x j + b := by
  unfold marketSummary_contract
  rw [← Int.floor_add_intCast]
  apply Int.floor_mono
  have hx' : (x i : ℝ) ≤ x j + b := by exact_mod_cast hx
  have hv' : (v i : ℝ) ≤ v j + b := by exact_mod_cast hv
  nlinarith [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left hv' h0]

/-- Integer box bounds, including a distinguished coordinate fixed at zero,
    also survive the contraction. -/
theorem marketSummary_contract_box {I : Type*} {t : ℝ} (v x : I → ℤ) (i : I)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) {a b : ℤ} (hx : a ≤ x i ∧ x i ≤ b)
    (hv : a ≤ v i ∧ v i ≤ b) :
    a ≤ marketSummary_contract t v x i ∧ marketSummary_contract t v x i ≤ b := by
  unfold marketSummary_contract
  have hxa : (a : ℝ) ≤ x i := by exact_mod_cast hx.1
  have hva : (a : ℝ) ≤ v i := by exact_mod_cast hv.1
  have hxb : (x i : ℝ) ≤ b := by exact_mod_cast hx.2
  have hvb : (v i : ℝ) ≤ b := by exact_mod_cast hv.2
  constructor
  · apply Int.le_floor.mpr
    nlinarith [mul_le_mul_of_nonneg_left hxa (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hva h0]
  · apply Int.floor_le_iff.mpr
    nlinarith [mul_le_mul_of_nonneg_left hxb (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hvb h0]

/-- A difference of two rounded coordinates differs by strictly less than one
    from the exact interpolated projection, including integral endpoints. -/
theorem marketSummary_contract_projection {I : Type*} (t : ℝ) (v x : I → ℤ) (i j : I) :
    |((marketSummary_contract t v x i : ℝ) - marketSummary_contract t v x j) -
      ((1-t)*((x i : ℝ)-x j) + t*((v i : ℝ)-v j))| < 1 := by
  unfold marketSummary_contract
  have hxi := Int.floor_le ((1-t)*(x i : ℝ)+t*(v i : ℝ))
  have hxj := Int.floor_le ((1-t)*(x j : ℝ)+t*(v j : ℝ))
  have hxi' := Int.lt_floor_add_one ((1-t)*(x i : ℝ)+t*(v i : ℝ))
  have hxj' := Int.lt_floor_add_one ((1-t)*(x j : ℝ)+t*(v j : ℝ))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem marketSummary_coordinate_fiber {t : ℝ} {v x y : ℤ} (ht : t ≤ 1/2)
    (h : ⌊(1-t)*(x : ℝ)+t*(v : ℝ)⌋ = ⌊(1-t)*(y : ℝ)+t*(v : ℝ)⌋) : y ≤ x+1 := by
  have hy := Int.lt_floor_add_one ((1-t)*(y : ℝ)+t*(v : ℝ))
  rw [← h] at hy
  have hx := Int.floor_le ((1-t)*(x : ℝ)+t*(v : ℝ))
  by_contra! hxy
  have hn : x+2 ≤ y := by omega
  have hr : (x : ℝ) + 2 ≤ y := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-t by linarith)]

private def marketSummary_parity (z : ℤ) : Fin 2 :=
  ⟨(z%2).toNat, by omega⟩

private theorem marketSummary_contract_parity {I : Type*} {t : ℝ} (v x y : I → ℤ)
    (ht : t ≤ 1/2) (hc : marketSummary_contract t v x = marketSummary_contract t v y)
    (hp : (fun i => marketSummary_parity (x i)) = (fun i => marketSummary_parity (y i))) :
    x = y := by
  funext i
  have he := congrFun hc i
  have h₁ := marketSummary_coordinate_fiber ht he
  have h₂ := marketSummary_coordinate_fiber ht he.symm
  have hp' := congrArg Fin.val (congrFun hp i)
  change (x i % 2).toNat = (y i % 2).toNat at hp'
  omega

/-- Across pairwise disjoint interpolated copies of a strip, the combined map
    has at most two integer preimages per coordinate. Encoding parity makes
    the count valid for positive and negative coordinates alike. -/
theorem marketSummary_disjoint_contractions {I K : Type*} [Fintype I]
    (strip ambient : Finset (I → ℤ)) (copies : Finset K) (v : I → ℤ) (step : K → ℝ)
    (ht : ∀ k ∈ copies, step k ≤ 1/2)
    (hinto : ∀ k ∈ copies, ∀ x ∈ strip, marketSummary_contract (step k) v x ∈ ambient)
    (hsep : ∀ k ∈ copies, ∀ l ∈ copies, ∀ x ∈ strip, ∀ y ∈ strip,
      marketSummary_contract (step k) v x = marketSummary_contract (step l) v y → k = l) :
    copies.card * strip.card ≤ ambient.card * 2 ^ Fintype.card I := by
  classical
  let code : (↥copies × ↥strip) → (↥ambient × (I → Fin 2)) := fun p =>
    (⟨marketSummary_contract (step p.1) v p.2, hinto _ p.1.2 _ p.2.2⟩,
      fun i => marketSummary_parity (p.2.val i))
  have hinj : Function.Injective code := by
    intro ⟨⟨k,hk⟩,⟨x,hx⟩⟩ ⟨⟨l,hl⟩,⟨y,hy⟩⟩ h
    have he := congrArg (fun a : ↥ambient × (I → Fin 2) => a.1.val) h
    have hp := congrArg Prod.snd h
    change marketSummary_contract (step k) v x = marketSummary_contract (step l) v y at he
    obtain rfl := hsep _ hk _ hl _ hx _ hy he
    obtain rfl := marketSummary_contract_parity v x y (ht _ hk) he hp
    rfl
  simpa using Fintype.card_le_of_injective code hinj

/-- For a strip of projected width w, interpolate toward an endpoint at
    distance at least W/2 from its lower edge. The constructed copies are
    disjoint in the projected direction. The closure premise follows for
    integer difference regions in a box by the two feasibility lemmas above. -/
theorem marketSummary_strip_width {I : Type*} [Fintype I] (i j : I)
    (strip ambient : Finset (I → ℤ)) (v : I → ℤ) {lo w W : ℝ}
    (hw : 0 ≤ w) (hW : 0 < W) (hfar : W ≤ 2 * (((v i : ℝ) - v j) - lo))
    (hrange : ∀ x ∈ strip, lo ≤ (x i : ℝ) - x j ∧ (x i : ℝ) - x j ≤ lo+w)
    (hclosed : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → ∀ x ∈ strip,
      marketSummary_contract t v x ∈ ambient) :
    W * strip.card ≤ 4 * (2:ℝ) ^ Fintype.card I * (w+3) * ambient.card := by
  let proj (x : I → ℤ) : ℝ := (x i : ℝ) - x j
  let distance := proj v - lo
  let gap := w+3
  have hd : 0 < distance := by change 0 < (v i : ℝ) - v j - lo; linarith
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hden : 0 < 2*gap := by positivity
  let n := ⌊distance / (2*gap)⌋₊ + 1
  let step (k : ℕ) : ℝ := k * gap / distance
  have htime (k : ℕ) (hk : k ∈ Finset.range n) : 0 ≤ step k ∧ step k ≤ 1/2 := by
    have hn : k ≤ ⌊distance / (2*gap)⌋₊ := by
      simpa [n, Nat.lt_succ_iff] using (Finset.mem_range.mp hk)
    have hfloor := Nat.floor_le (div_nonneg hd.le hden.le)
    have hr : (k : ℝ) ≤ distance / (2*gap) := (Nat.cast_le.mpr hn).trans hfloor
    have hmul := (le_div_iff₀ hden).mp hr
    exact ⟨by dsimp [step]; positivity, (div_le_iff₀ hd).mpr (by linarith)⟩
  have hband (k : ℕ) (hk : k ∈ Finset.range n) (x) (hx : x ∈ strip) :
      lo + k*gap - 1 < proj (marketSummary_contract (step k) v x) ∧
        proj (marketSummary_contract (step k) v x) < lo + k*gap + w + 1 := by
    have hp := abs_lt.mp (marketSummary_contract_projection (step k) v x i j)
    change -1 < proj (marketSummary_contract (step k) v x) -
      ((1-step k)*proj x + step k*proj v) ∧
      proj (marketSummary_contract (step k) v x) -
        ((1-step k)*proj x + step k*proj v) < 1 at hp
    have tx := htime k hk
    have hx' : lo ≤ proj x ∧ proj x ≤ lo+w := hrange x hx
    have hlo := mul_le_mul_of_nonneg_left hx'.1 (show 0 ≤ 1-step k by linarith [tx.2])
    have hhi := mul_le_mul_of_nonneg_left hx'.2 (show 0 ≤ 1-step k by linarith [tx.2])
    have hd' : step k * (proj v - lo) = k * gap := div_mul_cancel₀ _ hd.ne'
    exact ⟨by linarith [hp.1], by nlinarith [hp.2, mul_nonneg tx.1 hw]⟩
  have hsep (k l : ℕ) (hk : k ∈ Finset.range n) (hl : l ∈ Finset.range n)
      (hkl : k < l) (x y) (hx : x ∈ strip) (hy : y ∈ strip) :
      proj (marketSummary_contract (step k) v x) < proj (marketSummary_contract (step l) v y) := by
    have hkl' : (k : ℝ)+1 ≤ l := by exact_mod_cast (Nat.succ_le_of_lt hkl)
    have hstep := mul_le_mul_of_nonneg_right hkl' hgap.le
    have hgap' : gap = w+3 := rfl
    linarith [(hband k hk x hx).2, (hband l hl y hy).1]
  have hcount := marketSummary_disjoint_contractions strip ambient (Finset.range n) v step
    (fun k hk => (htime k hk).2)
    (fun k hk => hclosed _ (htime k hk).1 (htime k hk).2) (by
      intro k hk l hl x hx y hy h
      rcases lt_trichotomy k l with hkl | hkl | hlk
      · exact ((hsep k l hk hl hkl x y hx hy).ne (congrArg proj h)).elim
      · exact hkl
      · exact ((hsep l k hl hk hlk y x hy hx).ne (congrArg proj h.symm)).elim)
  rw [Finset.card_range] at hcount
  have hreal : (n : ℝ) * strip.card ≤ ambient.card * (2:ℝ)^Fintype.card I := by
    exact_mod_cast hcount
  have hfloor : distance / (2*gap) < (n : ℝ) := by
    simpa [n] using Nat.lt_floor_add_one (distance / (2*gap))
  have hn := (div_lt_iff₀ hden).mp hfloor
  change W ≤ 2*distance at hfar
  calc
    _ ≤ (4*gap*n) * strip.card := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (4*gap) * ((n:ℝ)*strip.card) := by ring
    _ ≤ (4*gap) * (ambient.card * (2:ℝ)^Fintype.card I) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by dsimp [gap]; ring

/-- A width-W/K+1 strip in at most D integer coordinates contains at most
    a 20·2^D/K fraction of the uniform mass when 0 < K ≤ W. -/
theorem marketSummary_strip_dimension {d D : ℕ} {K W w S P : ℝ} (hd : d ≤ D)
    (hK : 0 < K) (hKW : K ≤ W) (hw : 0 ≤ w) (hP : 0 ≤ P)
    (hwidth : w ≤ W/K + 1) (hstrip : W*S ≤ 4*(2:ℝ)^d*(w+3)*P) :
    K*S ≤ 20*(2:ℝ)^D*P := by
  have hW := lt_of_lt_of_le hK hKW
  have hw' : w-1 ≤ W/K := by linarith
  have hk : K*(w+3) ≤ 5*W := by linarith [(le_div_iff₀ hK).mp hw']
  have hd' : (2:ℝ)^d ≤ 2^D := pow_le_pow_right₀ (by norm_num) hd
  have hconst : K*(4*(2:ℝ)^d*(w+3)) ≤ 20*2^D*W := calc
    _ = (4*(2:ℝ)^d) * (K*(w+3)) := by ring
    _ ≤ (4*2^D) * (5*W) := mul_le_mul (by linarith) hk (by positivity) (by positivity)
    _ = _ := by ring
  apply (mul_le_mul_iff_right₀ hW).mp
  linarith [mul_le_mul_of_nonneg_left hstrip hK.le, mul_le_mul_of_nonneg_right hconst hP]

/-- The dimension-five strip constant used by the four-slot menu. -/
theorem marketSummary_strip_640 {d : ℕ} {K W w S P : ℝ} (hd : d ≤ 5)
    (hK : 0 < K) (hKW : K ≤ W) (hw : 0 ≤ w) (hP : 0 ≤ P)
    (hwidth : w ≤ W/K + 1) (hstrip : W*S ≤ 4*(2:ℝ)^d*(w+3)*P) :
    K*S ≤ 640*P := by
  simpa only [show 20*(2:ℝ)^5 = 640 by norm_num] using
    marketSummary_strip_dimension hd hK hKW hw hP hwidth hstrip

/-- The dimension-six strip constant used by the five-slot menu. -/
theorem marketSummary_strip_1280 {d : ℕ} {K W w S P : ℝ} (hd : d ≤ 6)
    (hK : 0 < K) (hKW : K ≤ W) (hw : 0 ≤ w) (hP : 0 ≤ P)
    (hwidth : w ≤ W/K + 1) (hstrip : W*S ≤ 4*(2:ℝ)^d*(w+3)*P) :
    K*S ≤ 1280*P := by
  simpa only [show 20*(2:ℝ)^6 = 1280 by norm_num] using
    marketSummary_strip_dimension hd hK hKW hw hP hwidth hstrip

/-- Strip mass for a finite box with arbitrary integral difference constraints.
    The two feasible witnesses need only span W in the chosen direction. -/
theorem marketSummary_dbm_strip_dimension {I : Type*} [Fintype I] (i j : I)
    (strip ambient : Finset (I → ℤ)) (low high : I → ℤ) (constraints : I → I → ℤ → Prop)
    (hambient : ∀ x, x ∈ ambient ↔ (∀ k, low k ≤ x k ∧ x k ≤ high k) ∧
      (∀ a b c, constraints a b c → x a ≤ x b+c)) (hsub : strip ⊆ ambient)
    (v₀ v₁ : I → ℤ) (hv₀ : v₀ ∈ ambient) (hv₁ : v₁ ∈ ambient)
    {lo K w W : ℝ} {D : ℕ} (hd : Fintype.card I ≤ D) (hK : 0 < K) (hKW : K ≤ W)
    (hw : 0 ≤ w) (hwidth : w ≤ W/K+1)
    (hspan : W ≤ ((v₁ i : ℝ)-v₁ j) - ((v₀ i : ℝ)-v₀ j))
    (hrange : ∀ x ∈ strip, lo ≤ (x i : ℝ) - x j ∧ (x i : ℝ) - x j ≤ lo+w) :
    K * strip.card ≤ 20*(2:ℝ)^D * ambient.card := by
  have closed (v) (hv : v ∈ ambient) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1/2)
      (x) (hx : x ∈ strip) : marketSummary_contract t v x ∈ ambient := by
    obtain ⟨hxbox, hxdiff⟩ := (hambient x).mp (hsub hx)
    obtain ⟨hvbox, hvdiff⟩ := (hambient v).mp hv
    apply (hambient _).mpr
    exact ⟨fun k => marketSummary_contract_box v x k h0 (by linarith) (hxbox k) (hvbox k),
      fun a b c hc => marketSummary_contract_feasible v x a b h0 (by linarith)
        (hxdiff a b c hc) (hvdiff a b c hc)⟩
  apply marketSummary_strip_dimension hd hK hKW hw (by positivity) hwidth
  by_cases hs : W ≤ 2 * (((v₁ i : ℝ) - v₁ j) - lo)
  · exact marketSummary_strip_width i j strip ambient v₁ hw (hK.trans_le hKW) hs hrange
      (closed v₁ hv₁)
  · have hs' : W ≤ 2 * (((v₀ j : ℝ) - v₀ i) - (-(lo+w))) := by linarith
    apply marketSummary_strip_width j i strip ambient v₀ hw (hK.trans_le hKW) hs' _ (closed v₀ hv₀)
    intro x hx
    obtain ⟨hlo, hhi⟩ := hrange x hx
    exact ⟨by linarith, by linarith⟩

/-- The five-coordinate DBM leaf used in the four-slot market. -/
theorem marketSummary_dbm_strip {I : Type*} [Fintype I] (i j : I)
    (strip ambient : Finset (I → ℤ)) (low high : I → ℤ) (constraints : I → I → ℤ → Prop)
    (hambient : ∀ x, x ∈ ambient ↔ (∀ k, low k ≤ x k ∧ x k ≤ high k) ∧
      (∀ a b c, constraints a b c → x a ≤ x b+c)) (hsub : strip ⊆ ambient)
    (v₀ v₁ : I → ℤ) (hv₀ : v₀ ∈ ambient) (hv₁ : v₁ ∈ ambient)
    {lo K w W : ℝ} (hd : Fintype.card I ≤ 5) (hK : 0 < K) (hKW : K ≤ W)
    (hw : 0 ≤ w) (hwidth : w ≤ W/K+1)
    (hspan : W ≤ ((v₁ i : ℝ)-v₁ j) - ((v₀ i : ℝ)-v₀ j))
    (hrange : ∀ x ∈ strip, lo ≤ (x i : ℝ) - x j ∧ (x i : ℝ) - x j ≤ lo+w) :
    K * strip.card ≤ 640 * (ambient.card : ℝ) := by
  simpa only [show 20*(2:ℝ)^5 = 640 by norm_num] using
    marketSummary_dbm_strip_dimension i j strip ambient low high constraints hambient hsub
      v₀ v₁ hv₀ hv₁ hd hK hKW hw hwidth hspan hrange

/-- The six-coordinate DBM leaf used in the five-slot market. -/
theorem marketSummary_dbm_strip_six {I : Type*} [Fintype I] (i j : I)
    (strip ambient : Finset (I → ℤ)) (low high : I → ℤ) (constraints : I → I → ℤ → Prop)
    (hambient : ∀ x, x ∈ ambient ↔ (∀ k, low k ≤ x k ∧ x k ≤ high k) ∧
      (∀ a b c, constraints a b c → x a ≤ x b+c)) (hsub : strip ⊆ ambient)
    (v₀ v₁ : I → ℤ) (hv₀ : v₀ ∈ ambient) (hv₁ : v₁ ∈ ambient)
    {lo K w W : ℝ} (hd : Fintype.card I ≤ 6) (hK : 0 < K) (hKW : K ≤ W)
    (hw : 0 ≤ w) (hwidth : w ≤ W/K+1)
    (hspan : W ≤ ((v₁ i : ℝ)-v₁ j) - ((v₀ i : ℝ)-v₀ j))
    (hrange : ∀ x ∈ strip, lo ≤ (x i : ℝ) - x j ∧ (x i : ℝ) - x j ≤ lo+w) :
    K * strip.card ≤ 1280 * (ambient.card : ℝ) := by
  simpa only [show 20*(2:ℝ)^6 = 1280 by norm_num] using
    marketSummary_dbm_strip_dimension i j strip ambient low high constraints hambient hsub
      v₀ v₁ hv₀ hv₁ hd hK hKW hw hwidth hspan hrange

private theorem summary_log_plus :
    (66124177 / 1000000000 : ℝ) < Real.log (547 / 512) ∧
      Real.log (547 / 512) < 66124178 / 1000000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-35 / 512 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

private theorem summary_log_minus :
    -(70808135 / 1000000000 : ℝ) < Real.log (477 / 512) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (35 / 512 : ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  have h₁ := (abs_le.mp h).1
  linarith

private theorem summary_log_offset :
    Real.log (70016 / 3 : ℝ) < 1005792 / 100000 := by
  have h2 := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 6
  have h3 := Real.sum_range_le_log_div (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h2 h3
  have hp := summary_log_plus.2
  rw [show (70016 / 3 : ℝ) = ((547 / 512 : ℝ) * (2 : ℝ)^16) / 3 by norm_num,
    Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  norm_num
  linarith

private theorem summary_log_investment :
    -(3 / 65533 : ℝ) ≤ Real.log (65533 / 65536) := by
  have h := Real.log_le_sub_one_of_pos (x := (65536 / 65533 : ℝ)) (by norm_num)
  rw [show (65536 / 65533 : ℝ) = (65533 / 65536 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
  norm_num at h
  linarith

open FourSlotCandidate

/-- Explicit strict numerical margins for the original four-slot tree. They
    cover paying the fee on all analysis mass once per probe. -/
theorem marketSummary_four_slot_margins {fee : ℝ} (hf : fee ≤ 1/(2:ℝ)^60) :
    epsilon + massBound*fee < hitProbability*Real.log (1+eta) +
      (1-hitProbability)*Real.log (1-eta) ∧
    epsilon + massBound*fee < sigma*branching/transferBound + Real.log (1-eta) ∧
    sigma + massBound*fee < epsilon/2 + massBound*Real.log (1-invest) -
      massBound*Real.log ((1+eta)/invest)/branching ∧ massBound < sigma*rootCoefficient := by
  have hp := summary_log_plus.1
  have hm := summary_log_minus
  have hi := summary_log_investment
  have ho := summary_log_offset
  norm_num [epsilon, sigma, hitProbability, delta, eta, invest, transferBound, massBound,
    branching, rootCoefficient] at hf ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

end
end LPBounds
