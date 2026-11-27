import LPBounds.SharedDemand23

/-!
Cross-block settlements with a fresh product prior. The packet bound applies
to one realized child. The pivot transfer averages its bonus over hypothetical
analysis weights, and the depth budget is charged along the realized trace.
-/

namespace LPBounds

noncomputable section
open scoped BigOperators

/-- The child conserves total investment across groups. Each group refunds
at most its own returned amount, which may exceed that group's investment. -/
theorem funded24_pool_conservation {E G : Type*} [DecidableEq G]
    (experts : Finset E) (groups : Finset G) (group : E → G)
    (parent refund : E → ℝ) (stake : ℝ) (returned : G → ℝ)
    (covers : ∀ e ∈ experts, group e ∈ groups)
    (distribute : ∀ g ∈ groups,
      (∑ e ∈ experts.filter (fun e => group e = g), refund e) ≤ returned g)
    (conserve : (∑ g ∈ groups, returned g) ≤
      ∑ g ∈ groups, stake * ∑ e ∈ experts.filter (fun e => group e = g), parent e) :
    (∑ e ∈ experts, refund e) ≤ stake * ∑ e ∈ experts, parent e := by
  calc
    _ = ∑ g ∈ groups, ∑ e ∈ experts.filter (fun e => group e = g), refund e := by
      rw [Finset.sum_fiberwise_of_maps_to covers]
    _ ≤ ∑ g ∈ groups, returned g := Finset.sum_le_sum distribute
    _ ≤ ∑ g ∈ groups, stake * ∑ e ∈ experts.filter (fun e => group e = g), parent e :=
      conserve
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to covers]

/-- The deliberately retained fraction of the actual pooled return. Each
fresh marginal contributes one leaf prior and one factor per binary split. -/
def funded24Retention (rho L : ℝ) (H depth : ℕ) : ℝ :=
  rho / (L^H * (2 : ℝ)^depth)

/-- With uniform mass inside an entry leaf, a dyadic descendant carries
the entry leaf's mass times one half for every intervening split. -/
theorem funded24_dyadic_leaf_mass {A : Type*} (packet : Finset A) (prior : A → ℝ)
    {L : ℝ} (hL : 0 < L) (b entryDepth exitDepth : ℕ)
    (hdepth : entryDepth ≤ exitDepth) (hb : exitDepth ≤ b)
    (hsize : packet.card = 2^(b-exitDepth))
    (uniform : ∀ a ∈ packet, prior a = 1 / (L * (2 : ℝ)^(b-entryDepth))) :
    (∑ a ∈ packet, prior a) = L⁻¹ * (2 : ℝ)⁻¹ ^ (exitDepth-entryDepth) := by
  have hentry : b-entryDepth = (b-exitDepth)+(exitDepth-entryDepth) := by omega
  calc
    _ = (2 : ℝ)^(b-exitDepth) * (1 / (L * (2 : ℝ)^(b-entryDepth))) := by
      rw [Finset.sum_congr rfl uniform, Finset.sum_const, nsmul_eq_mul, hsize]
      norm_cast
    _ = _ := by
      rw [hentry, pow_add, inv_pow]
      field_simp

/-- A whole product packet follows the true expert's return. The rest of
the fresh prior has nonnegative value and can only raise the pooled factor. -/
theorem funded24_retained_packet {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (packet : ∀ i, Finset (X i)) (prior : ∀ i, X i → ℝ) (depth : I → ℕ)
    (ret : (∀ i, X i) → ℝ) {rho L mu pooled : ℝ}
    (hL : 0 < L) (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (hprior : ∀ i x, 0 ≤ prior i x) (hret : ∀ x, 0 ≤ ret x)
    (leaf : ∀ i, (L⁻¹ * (2 : ℝ)⁻¹ ^ depth i) ≤ ∑ x ∈ packet i, prior i x)
    (stable : ∀ x ∈ Fintype.piFinset packet, mu ≤ ret x)
    (round : rho * ∑ x : ∀ i, X i, (∏ i, prior i (x i)) * ret x ≤ pooled) :
    funded24Retention rho L (Fintype.card I) (∑ i, depth i) * mu ≤ pooled := by
  classical
  let mass := fun x : ∀ i, X i => ∏ i, prior i (x i)
  have nonneg (x : ∀ i, X i) : 0 ≤ mass x :=
    Finset.prod_nonneg fun i _ => hprior i (x i)
  have hp : (L^Fintype.card I * (2 : ℝ)^(∑ i, depth i))⁻¹ ≤
      ∑ x ∈ Fintype.piFinset packet, mass x := by
    rw [show (∑ x ∈ Fintype.piFinset packet, mass x) =
        ∏ i, ∑ x ∈ packet i, prior i x from (Finset.prod_univ_sum packet prior).symm]
    calc
      _ = ∏ i, L⁻¹ * (2 : ℝ)⁻¹ ^ depth i := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        simp [inv_pow, mul_comm]
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => leaf i
  have hsum : (∑ x ∈ Fintype.piFinset packet, mass x) * mu ≤
      ∑ x : ∀ i, X i, mass x * ret x := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (stable x hx) (nonneg x)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
        mul_nonneg (nonneg x) (hret x))
  calc
    _ = rho * ((L^Fintype.card I * (2 : ℝ)^(∑ i, depth i))⁻¹ * mu) := by
      rw [funded24Retention, div_eq_mul_inv, mul_assoc]
    _ ≤ rho * ∑ x : ∀ i, X i, mass x * ret x :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hp hmu).trans hsum) hrho
    _ ≤ _ := round

/-- The exact log loss from the product-prior packet and relative rounding.
The bonus bound also includes experts with zero individual return. -/
theorem funded24_bonus_loss {rho L mu pooled k : ℝ} (H depth : ℕ)
    (hL : 1 ≤ L) (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hmu : 0 ≤ mu) (hk : 0 ≤ k)
    (settle : funded24Retention rho L H depth * mu ≤ pooled) :
    Real.log (1+k*mu) - (H * Real.log L + depth * Real.log 2 - Real.log rho) ≤
      Real.log (1+k*pooled) := by
  let a := funded24Retention rho L H depth
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have ha : 0 < a := div_pos hrho (by positivity)
  have ha1 : a ≤ 1 := by
    have hpow : 1 ≤ L^H * (2 : ℝ)^depth := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hL) (one_le_pow₀ (by norm_num))
    apply (div_le_iff₀ (by positivity : 0 < L^H * (2 : ℝ)^depth)).2
    simpa using hrho1.trans hpow
  have hp : 0 ≤ pooled := (mul_nonneg ha.le hmu).trans settle
  have hmul : a * (1+k*mu) ≤ 1+k*pooled := by
    have h := mul_le_mul_of_nonneg_left settle hk
    linarith only [ha1, show k * (a*mu) ≤ k*pooled from h, mul_add a 1 (k*mu),
      show a*(k*mu) = k*(a*mu) by ring]
  have hx : 0 < (1:ℝ)+k*mu := by positivity
  have hl := Real.log_le_log (mul_pos ha hx) hmul
  rw [Real.log_mul ha.ne' hx.ne'] at hl
  have halog : Real.log a = Real.log rho - (H * Real.log L + depth * Real.log 2) := by
    change Real.log (rho / (L^H * (2 : ℝ)^depth)) = _
    rw [Real.log_div hrho.ne' (by positivity),
      Real.log_mul (pow_pos hLpos H).ne' (by positivity), Real.log_pow, Real.log_pow]
  linarith only [halog, hl]

/-- The cross-block parent may use a different investment coefficient.
The common loss includes the coefficient change and the optional rounding
allowance. The depth increment is transferred separately. -/
theorem funded24_cross_block_bonus {rho L mu pooled kParent kChild inherited : ℝ}
    (H Hmax depth : ℕ) (hH : H ≤ Hmax)
    (hL : 1 ≤ L) (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hmu : 0 ≤ mu)
    (hp : 0 < kParent) (hc : 0 ≤ kChild)
    (settle : funded24Retention rho L H depth * mu ≤ pooled) :
    Real.log (1+kChild*mu) + inherited -
      (Hmax * Real.log L + Real.log (max 1 (kChild/kParent)) - Real.log rho) ≤
        Real.log (1+kParent*pooled) + (inherited + depth * Real.log 2) := by
  let ratio := max 1 (kChild/kParent)
  have hratio : 1 ≤ ratio := le_max_left _ _
  have hrate : kChild ≤ ratio*kParent := (div_le_iff₀ hp).mp (le_max_right _ _)
  have hterm : 1+kChild*mu ≤ ratio * (1+kParent*mu) := by
    calc
      _ ≤ ratio + (ratio*kParent)*mu :=
        add_le_add hratio (mul_le_mul_of_nonneg_right hrate hmu)
      _ = _ := by ring
  have hlog := Real.log_le_log (by positivity : 0 < 1+kChild*mu) hterm
  have hpos : 0 < ratio := zero_lt_one.trans_le hratio
  rw [Real.log_mul hpos.ne' (by positivity)] at hlog
  have hd := funded24_bonus_loss H depth hL hrho hrho1 hmu hp.le settle
  have hH' : (H : ℝ) ≤ Hmax := by exact_mod_cast hH
  have hbound := mul_le_mul_of_nonneg_right hH' (Real.log_nonneg hL)
  change _ - (↑Hmax * Real.log L + Real.log ratio - Real.log rho) ≤ _
  linarith only [hlog, hd, hbound]

/-- At a root the pooled mass is bounded by the market budget. Its
pointwise bonus can exceed the common setup ceiling by the depth loss. -/
theorem funded24_root_bonus_bound {rho L mu budget k : ℝ} (H Hmax depth : ℕ)
    (hH : H ≤ Hmax) (hL : 1 ≤ L) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hmu : 0 ≤ mu) (hk : 0 ≤ k)
    (hbudget : funded24Retention rho L H depth * mu ≤ budget) :
    Real.log (1+k*mu) ≤
      (Real.log (1+k*budget) + Hmax * Real.log L - Real.log rho) +
        depth * Real.log 2 := by
  have hbonus := funded24_bonus_loss H depth hL hrho hrho1 hmu hk hbudget
  have hH' : (H : ℝ) ≤ Hmax := by exact_mod_cast hH
  have hbound := mul_le_mul_of_nonneg_right hH' (Real.log_nonneg hL)
  linarith only [hbonus, hbound]

/-- A failed root exceeding its common setup ceiling spends the remaining
margin from its own window and the nested cross-block windows. -/
theorem funded24_root_failure_debit {E : Type*} (experts : Finset E)
    (weight bonus : E → ℝ) (rootDepth childDepth : E → ℕ) {setup threshold required : ℝ}
    (hw : ∀ e ∈ experts, 0 ≤ weight e)
    (hbonus : ∀ e ∈ experts, bonus e ≤ setup + (rootDepth e : ℝ) * Real.log 2)
    (hfail : required ≤ ∑ e ∈ experts, weight e * (bonus e + (childDepth e : ℝ)*Real.log 2))
    (margin : (∑ e ∈ experts, weight e) * setup + threshold * Real.log 2 ≤ required) :
    threshold ≤ ∑ e ∈ experts, weight e * ((rootDepth e + childDepth e : ℕ) : ℝ) := by
  have hupper : (∑ e ∈ experts, weight e * (bonus e + (childDepth e : ℝ)*Real.log 2)) ≤
      (∑ e ∈ experts, weight e) * setup +
      (∑ e ∈ experts, weight e * ((rootDepth e + childDepth e : ℕ) : ℝ)) * Real.log 2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    calc
      _ ≤ weight e * (setup + (rootDepth e : ℝ)*Real.log 2 + (childDepth e : ℝ)*Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ (hw e he)
        linarith only [hbonus e he]
      _ = _ := by push_cast; ring
  apply (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp
  linarith only [hupper, hfail, margin]

/-- A conditional analysis weight retains its density bound after discarding
successful pivots. Only the failed fraction pays the common prior loss.
Expert-dependent depth losses are paid under the fixed parent weights. -/
theorem funded24_failed_pivot_transfer {P E : Type*} (pivots : Finset P) (experts : Finset E)
    (failed : P → Prop) [DecidablePred failed] (pweight : P → ℝ)
    (childWeight : P → E → ℝ) (parentWeight ideal actual depthLoss : E → ℝ)
    {cap setup charge density : ℝ}
    (hq : ∀ p ∈ pivots, 0 ≤ pweight p)
    (hw : ∀ p ∈ pivots, ∀ e ∈ experts, 0 ≤ childWeight p e)
    (hsetup : 0 ≤ setup)
    (hactual : ∀ e ∈ experts, 0 ≤ actual e) (hdepth : ∀ e ∈ experts, 0 ≤ depthLoss e)
    (hmass : ∀ p ∈ pivots, ∑ e ∈ experts, childWeight p e ≤ cap)
    (hcharge : ∀ p ∈ pivots, failed p → charge ≤ ∑ e ∈ experts, childWeight p e * ideal e)
    (htail : ∀ e ∈ experts, ideal e ≤ actual e + (setup + depthLoss e))
    (hdensity : ∀ e ∈ experts,
      (∑ p ∈ pivots, pweight p * childWeight p e) ≤ density * parentWeight e) :
    (∑ p ∈ pivots.filter failed, pweight p) * (charge-cap*setup) ≤
      density * (∑ e ∈ experts, parentWeight e * actual e) +
        density * (∑ e ∈ experts, parentWeight e * depthLoss e) := by
  let bad := pivots.filter failed
  have hlocal (p : P) (hp : p ∈ bad) : charge-cap*setup ≤
      ∑ e ∈ experts, childWeight p e * (actual e + depthLoss e) := by
    obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hp
    have hterms := Finset.sum_le_sum (s := experts) fun e he =>
      mul_le_mul_of_nonneg_left (htail e he) (hw p hp e he)
    have hcap := mul_le_mul_of_nonneg_right (hmass p hp) hsetup
    have heq : (∑ e ∈ experts, childWeight p e * (actual e + (setup + depthLoss e))) =
        (∑ e ∈ experts, childWeight p e * (actual e + depthLoss e)) +
          (∑ e ∈ experts, childWeight p e) * setup := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq] at hterms
    linarith only [hcharge p hp hf, hterms, hcap]
  have hd (e : E) (he : e ∈ experts) : (∑ p ∈ bad, pweight p * childWeight p e) ≤
      density * parentWeight e :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
      mul_nonneg (hq p hp) (hw p hp e he)).trans (hdensity e he)
  calc
    _ = ∑ p ∈ bad, pweight p * (charge-cap*setup) := Finset.sum_mul ..
    _ ≤ ∑ p ∈ bad, pweight p * ∑ e ∈ experts, childWeight p e * (actual e + depthLoss e) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hlocal p hp)
        (hq p (Finset.mem_filter.mp hp).1)
    _ = ∑ e ∈ experts, (∑ p ∈ bad, pweight p * childWeight p e) * (actual e + depthLoss e) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ e ∈ experts, (density * parentWeight e) * (actual e + depthLoss e) :=
      Finset.sum_le_sum fun e he =>
        mul_le_mul_of_nonneg_right (hd e he) (add_nonneg (hactual e he) (hdepth e he))
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring


/-- A heavy probe can split into successful and failed hypothetical pivots.
An endpoint bound for each case suffices for the weighted mixture. -/
theorem funded24_partial_heavy {failedFraction eps goodGain badGain childCharge
    realizedGain bonus depthLoss : ℝ}
    (hfrac : 0 ≤ failedFraction) (hfrac1 : failedFraction ≤ 1)
    (hgood : eps ≤ goodGain) (hbad : eps ≤ badGain + childCharge)
    (hgain : (1-failedFraction)*goodGain + failedFraction*badGain ≤ realizedGain)
    (hbonus : failedFraction*childCharge ≤ bonus + depthLoss) :
    eps ≤ realizedGain + bonus + depthLoss := by
  have hg := mul_le_mul_of_nonneg_left hgood (sub_nonneg.mpr hfrac1)
  have hb := mul_le_mul_of_nonneg_left hbad hfrac
  linarith only [hg, hb, hgain, hbonus,
    show (1-failedFraction)*eps + failedFraction*eps = eps by ring,
    mul_add failedFraction badGain childCharge]

/-- Depth increments over chronologically disjoint windows telescope,
including idle time between one child return and the next child entry. -/
theorem funded24_interval_depth (depth beginTime endTime : ℕ → ℕ) (n first last : ℕ)
    (hmono : Monotone depth) (hfirst : first ≤ beginTime 0) (hlast : beginTime n ≤ last)
    (inside : ∀ t < n, beginTime t ≤ endTime t)
    (ordered : ∀ t < n, endTime t ≤ beginTime (t+1)) :
    (∑ t ∈ Finset.range n, (depth (endTime t) - depth (beginTime t))) ≤
      depth last - depth first := by
  have hs : depth (beginTime 0) + (∑ t ∈ Finset.range n,
      (depth (endTime t) - depth (beginTime t))) ≤ depth (beginTime n) := by
    clear hlast
    induction n with
    | zero => simp
    | succ n ih =>
      have ha := hmono (inside n (Nat.lt_succ_self n))
      have hb := hmono (ordered n (Nat.lt_succ_self n))
      have hc := ih (fun t ht => inside t (Nat.lt_succ_of_lt ht))
        (fun t ht => ordered t (Nat.lt_succ_of_lt ht))
      rw [Finset.sum_range_succ]
      omega
  have hstart := hmono hfirst
  have hend := hmono hlast
  omega

/-- Windows of different block layers can overlap. Each layer separately
spends at most the endpoint increment of each key. -/
theorem funded24_overlap_depth {B K : Type*} (layers : Finset B) (keys : Finset K)
    (depth : ℕ → K → ℕ) (beginTime endTime : B → ℕ → ℕ) (n : B → ℕ) (first last : ℕ)
    (hmono : ∀ k ∈ keys, Monotone (fun t => depth t k))
    (hfirst : ∀ layer ∈ layers, first ≤ beginTime layer 0)
    (hlast : ∀ layer ∈ layers, beginTime layer (n layer) ≤ last)
    (inside : ∀ layer ∈ layers, ∀ t < n layer, beginTime layer t ≤ endTime layer t)
    (ordered : ∀ layer ∈ layers, ∀ t < n layer, endTime layer t ≤ beginTime layer (t+1)) :
    (∑ layer ∈ layers, ∑ t ∈ Finset.range (n layer), ∑ k ∈ keys,
        (depth (endTime layer t) k - depth (beginTime layer t) k)) ≤
      layers.card * ∑ k ∈ keys, (depth last k - depth first k) := by
  calc
    _ ≤ ∑ _layer ∈ layers, ∑ k ∈ keys, (depth last k - depth first k) := by
      apply Finset.sum_le_sum
      intro layer hlayer
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k hk =>
        funded24_interval_depth (fun t => depth t k) (beginTime layer) (endTime layer)
          (n layer) first last (hmono k hk) (hfirst layer hlayer) (hlast layer hlayer)
          (inside layer hlayer) (ordered layer hlayer)
    _ = _ := by simp

/-- Fix the weights once, then exchange the episode and expert sums. The
cap may depend on an expert's fixed keys and its overlap multiplicity. -/
theorem funded24_fixed_depth_weights {E : Type*} (experts : Finset E) (weight : E → ℝ)
    (loss : ℕ → E → ℕ) (cap : E → ℕ) (n : ℕ)
    (hnonneg : ∀ e ∈ experts, 0 ≤ weight e)
    (hcap : ∀ e ∈ experts, (∑ t ∈ Finset.range n, loss t e) ≤ cap e) :
    (∑ t ∈ Finset.range n, ∑ e ∈ experts, weight e * (loss t e : ℝ)) ≤
      ∑ e ∈ experts, weight e * (cap e : ℝ) := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e he
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hnonneg e he)
  exact_mod_cast hcap e he

/-- Count failed roots by the depth they must pay. The proposition can
describe one target or its reflection, using that analysis's fixed weights.
An episode with a benign refinement makes no contribution to the count. -/
theorem funded24_failure_count {E : Type*} (experts : Finset E) (weight : E → ℝ)
    (loss : ℕ → E → ℕ) (cap : E → ℕ) (n bound : ℕ) (failed : ℕ → Prop)
    [DecidablePred failed] {threshold : ℝ}
    (hthreshold : 0 < threshold) (hnonneg : ∀ e ∈ experts, 0 ≤ weight e)
    (hcap : ∀ e ∈ experts, (∑ t ∈ Finset.range n, loss t e) ≤ cap e)
    (hbudget : (∑ e ∈ experts, weight e * (cap e : ℝ)) ≤ bound * threshold)
    (hbad : ∀ t < n, failed t → threshold ≤ ∑ e ∈ experts, weight e * (loss t e : ℝ)) :
    ((Finset.range n).filter failed).card ≤ bound := by
  let bad := (Finset.range n).filter failed
  let paid := fun t => ∑ e ∈ experts, weight e * (loss t e : ℝ)
  have hcount : ((bad.card : ℕ) : ℝ) * threshold ≤ (bound : ℝ) * threshold := by
    calc
      _ = ∑ _t ∈ bad, threshold := by simp
      _ ≤ ∑ t ∈ bad, paid t := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨hrange, hfail⟩ := Finset.mem_filter.mp ht
        exact hbad t (Finset.mem_range.mp hrange) hfail
      _ ≤ ∑ t ∈ Finset.range n, paid t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ =>
          Finset.sum_nonneg fun e he => mul_nonneg (hnonneg e he) (Nat.cast_nonneg _)
      _ ≤ _ := (funded24_fixed_depth_weights experts weight loss cap n hnonneg hcap).trans hbudget
  exact_mod_cast (mul_le_mul_iff_of_pos_right hthreshold).mp hcount

/-- If each expert uses at most `perDepth` key-window charges per unit depth,
the count grows linearly with the maximum depth `b`. The mass bound can
come from either the direct or the reflected analysis. -/
theorem funded24_linear_failure_count {E : Type*} (experts : Finset E) (weight : E → ℝ)
    (loss : ℕ → E → ℕ) (n perDepth b factor : ℕ) (failed : ℕ → Prop)
    [DecidablePred failed] {threshold mass : ℝ}
    (hthreshold : 0 < threshold) (hnonneg : ∀ e ∈ experts, 0 ≤ weight e)
    (hmass : (∑ e ∈ experts, weight e) ≤ mass)
    (hcap : ∀ e ∈ experts, (∑ t ∈ Finset.range n, loss t e) ≤ perDepth*b)
    (hfactor : (perDepth : ℝ)*mass ≤ (factor : ℝ)*threshold)
    (hbad : ∀ t < n, failed t → threshold ≤ ∑ e ∈ experts, weight e * (loss t e : ℝ)) :
    ((Finset.range n).filter failed).card ≤ factor*b := by
  apply funded24_failure_count experts weight loss (fun _ => perDepth*b) n (factor*b) failed
    hthreshold hnonneg hcap _ hbad
  calc
    _ = (perDepth : ℝ) * (∑ e ∈ experts, weight e) * b := by
      rw [← Finset.sum_mul]
      push_cast
      ring
    _ ≤ (perDepth : ℝ) * mass * b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg b : 0 ≤ (b : ℝ))
      push_cast
      nlinarith only [h]

/-- The chronological success count wins the vote for an odd budget. -/
theorem funded24_strict_majority (k : ℕ) (failed : ℕ → Prop) [DecidablePred failed]
    (few : ((Finset.range (2*k+1)).filter failed).card ≤ k) :
    ((Finset.range (2*k+1)).filter failed).card <
      ((Finset.range (2*k+1)).filter (fun t => ¬failed t)).card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2*k+1)) failed
  rw [Finset.card_range] at h
  omega

/-- The chronological bad sets are reindexed separately in the sorted order.
Each direction has its own budget, including when they fail at different roots. -/
theorem funded24_reflected_median (k : ℕ) (value : Fin (2*k+1) → ℤ)
    (sort : Fin (2*k+1) ≃ Fin (2*k+1)) (ordered : Monotone (value ∘ sort))
    (direct reflected : Finset (Fin (2*k+1))) (hd : direct.card ≤ k) (hr : reflected.card ≤ k)
    (lo hi : ℤ) (hlo : ∀ j, j ∉ direct → lo ≤ value j)
    (hhi : ∀ j, j ∉ reflected → -hi ≤ -value j) :
    lo ≤ value (sort ⟨k, by omega⟩) ∧ value (sort ⟨k, by omega⟩) ≤ hi := by
  classical
  have sorted_avoids (bad : Finset (Fin (2*k+1))) (j : Fin (2*k+1))
      (hj : j ∉ bad.image sort.symm) : sort j ∉ bad := by
    intro h
    exact hj (Finset.mem_image.mpr ⟨sort j, h, sort.symm_apply_apply j⟩)
  have card (bad : Finset (Fin (2*k+1))) (h : bad.card ≤ k) :
      (bad.image sort.symm).card ≤ k := by
    rwa [Finset.card_image_of_injective _ sort.symm.injective]
  refine ⟨(shared23_median_mem k (value ∘ sort) ordered (direct.image sort.symm)
    (card direct hd) lo (value (sort (Fin.last (2*k)))) ?_).1,
    (shared23_median_mem k (value ∘ sort) ordered (reflected.image sort.symm)
      (card reflected hr) (value (sort 0)) hi ?_).2⟩
  · intro j hj
    exact ⟨hlo _ (sorted_avoids direct j hj), ordered (Fin.le_last j)⟩
  · intro j hj
    exact ⟨ordered (Fin.zero_le j), neg_le_neg_iff.mp (hhi _ (sorted_avoids reflected j hj))⟩

end
end LPBounds
