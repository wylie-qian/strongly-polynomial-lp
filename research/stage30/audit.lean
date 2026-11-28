import LPBounds.FundedCharge24
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

namespace Stage30Audit

open Matrix

/-- At each distance the parked amount and the net transfer at a cut
partition the original stake, for independent choices of the two rates. -/
theorem distanceCash (w c f : ℚ) (hw : 0 < w) (hc : 0 < c) (hc' : c < 1)
    (hf : 0 ≤ f) (hf' : f < 1) :
    0 < w*(1-c+c*f) ∧ 0 < w*c*(1-f) ∧
    w*(1-c+c*f) + w*c*(1-f) = w := by
  constructor
  · exact mul_pos hw (add_pos_of_pos_of_nonneg (sub_pos.mpr hc') (mul_nonneg hc.le hf))
  constructor
  · exact mul_pos (mul_pos hw hc) (sub_pos.mpr hf')
  · ring

/-- The first dormant entry and the geometric tail carry different returns. -/
theorem splitDormantCharge (v ρ head tail : ℝ) (hρ : ρ ≠ 1) :
    v*head + v*ρ*tail + (v*ρ^2/(1-ρ))*tail
      = v*(head + ρ/(1-ρ)*tail) := by
  have h : 1-ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  field_simp
  ring

/-- Zero quadratic residual certifies every signed wide prefix separately. -/
theorem allPrefixClaims {ι : Type*} (s : Finset ι) (trueValue claim : ι → ℤ) :
    (∑ i ∈ s, (trueValue i - claim i)^2) = 0 ↔ ∀ i ∈ s, trueValue i = claim i := by
  simpa only [sub_eq_zero] using Finset.sum_sq_eq_zero_iff s (fun i => trueValue i - claim i)

theorem zeroGram {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (x : κ → ℤ) :
    dotProduct x ((A.transpose * A).mulVec x) = 0 ↔ A.mulVec x = 0 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_self_eq_zero]

/-- Once a certified high prefix dominates its possible tail the sign is fixed. -/
theorem prefixControlsSign (leading tail radix H : ℤ) (hr : 0 < radix)
    (hb : -(H*radix) ≤ tail ∧ tail ≤ H*radix) :
    (H < leading → 0 < leading*radix+tail) ∧
    (leading < -H → leading*radix+tail < 0) := by
  constructor
  · intro hp
    have := mul_lt_mul_of_pos_right hp hr
    omega
  · intro hp
    have hm := mul_lt_mul_of_pos_right hp hr
    rw [neg_mul] at hm
    omega

/-- A common coordinate translation preserves the observed difference of scores. -/
theorem translatedDifference (fu fv h pi pt ui ut : ℚ) :
    (fu-h*(pi+ui))-(fv-h*(pt+ut)) =
      (fu-fv-h*(ui-ut))-h*(pi-pt) := by ring

theorem cycleTranslation (p : ℕ → ℚ) (len : ℕ) (closed : p len = p 0) :
    ∑ j ∈ Finset.range len, (p (j+1)-p j) = 0 := by
  have telescope (k : ℕ) :
      ∑ j ∈ Finset.range k, (p (j+1)-p j) = p k-p 0 := by
    induction k with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; ring
  rw [telescope, closed, sub_self]

/-- Count all attempted root trees, including one unfinished tree per interruption. -/
theorem retainedRootBudget (kept revoked interrupted tries budget learns total : ℕ)
    (hkeep : kept ≤ tries*budget) (hinterrupt : interrupted ≤ learns)
    (hcount : total = kept+revoked+interrupted) :
    total ≤ tries*budget+revoked+learns := by omega

/-- The certified eight-direction output contains a long vector and a short last one.
The arguments are the exact floors of squared Gram-Schmidt lengths. -/
theorem rankGuard (second last : ℝ) (hs : 3504 ≤ second) (hl : last < 1168) :
    (36 : ℝ)^2 < second ∧ last < (36 : ℝ)^2 := by constructor <;> linarith

private def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: bs => 2*binaryValue bs + b.toNat

private def lowerPower (s z : ℕ) : List Bool → ℕ
  | [] => s
  | b :: bs =>
    let v := lowerPower s z bs
    let square := v*v/s
    if b then square*z/s else square

private theorem scaledProduct (s x y : ℕ) (a b : ℚ) (hs : 0 < s)
    (ha : 0 ≤ a) (hx : (x : ℚ) ≤ s*a) (hy : (y : ℚ) ≤ s*b) :
    ((x*y/s : ℕ) : ℚ) ≤ s*(a*b) := by
  have hpos : (0 : ℚ) < s := by exact_mod_cast hs
  have hd : ((x*y/s : ℕ) : ℚ)*s ≤ (x : ℚ)*y := by
    exact_mod_cast Nat.div_mul_le_self (x*y) s
  calc
    _ ≤ (x : ℚ)*y/s := (le_div_iff₀ hpos).mpr hd
    _ ≤ (s*a)*(s*b)/s := div_le_div_of_nonneg_right
      (mul_le_mul hx hy (by positivity) (mul_nonneg hpos.le ha)) hpos.le
    _ = _ := by field_simp

private theorem lowerPower_le (s z : ℕ) (a : ℚ) (hs : 0 < s) (ha : 0 ≤ a)
    (hz : (z : ℚ) ≤ s*a) (bits : List Bool) :
    (lowerPower s z bits : ℚ) ≤ s*a^(binaryValue bits) := by
  induction bits with
  | nil => simp [lowerPower, binaryValue]
  | cons b bs ih =>
    have hsquare := scaledProduct s _ _ _ _ hs (pow_nonneg ha _) ih ih
    cases b with
    | false =>
      simpa [binaryValue, lowerPower, two_mul, pow_add] using hsquare
    | true =>
      have h := scaledProduct s _ _ _ _ hs (by positivity) hsquare hz
      simpa [binaryValue, lowerPower, two_mul, pow_add] using h

private abbrev fanBits := [true,false,false,false,true,true,false,false,false,false,
                            false,true,false,false,true,true]

/-- All three dormant floors survive every one of the 51,249 ordinary
probes. The kernel computes only rounded integer products of bounded size. -/
theorem fundedFloors (f b : ℚ) (hcase :
    (f = 52123238335930611850484099087436315953240555 /
       95780971304118053647396689196894323976171195136475136 ∧
     b = 191482224237997430238425564162777503898211190074354433 /
       191561942608236107294793378393788647952342390272950272) ∨
    (f = 462062196933/549755813888 ∧
     b = 26959855252172308009857805481324454290022752941778039399668556788249 /
       26959946667150639794667015087019630673637144422540572481103610249216) ∨
    (f = 462062196933/549755813888 ∧
     b = 9671373763312738318388103/9671406556917033397649408)) :
    f < b^51249 := by
  let S : ℕ := 10^28
  have calcFloor (z : ℕ) (hb : 0 ≤ b) (hz : (z : ℚ) ≤ S*b)
      (hf : (S : ℚ)*f < (lowerPower S z fanBits : ℚ)) : f < b^51249 := by
    have hS : 0 < S := by decide
    have hn : binaryValue fanBits = 51249 := by decide
    have h := lowerPower_le S z b hS hb hz fanBits
    rw [hn] at h
    have hpos : (0 : ℚ) < S := by exact_mod_cast hS
    exact lt_of_mul_lt_mul_left (hf.trans_le h) hpos.le
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply calcFloor 9995838506899999999999999999 <;> decide +kernel
  · apply calcFloor 9999966092300010678643412168 <;> decide +kernel
  · apply calcFloor 9999966092207889218421639076 <;> decide +kernel

/-- The exponent of the general-price tree follows from an integer-power comparison. -/
theorem sixSlotRate :
    let z : ℝ := 12718977/6250000
    let δ : ℝ := 2578837/20000000
    let g := z/(1+(z^2-1)*δ)
    Real.log 51249 / Real.log g < 2664/91 := by
  dsimp
  set g : ℝ := (12718977/6250000)/(1+((12718977/6250000)^2-1)*(2578837/20000000))
  have hg : 1 < g := by norm_num [g]
  have hl : (2707 : ℝ)/1869 ≤ g := by norm_num [g]
  have hi : (51249 : ℕ)^91 * 1869^2664 < 2707^2664 := by decide +kernel
  have hr : (51249 : ℝ)^91 * 1869^2664 < 2707^2664 := by exact_mod_cast hi
  have hp : (51249 : ℝ)^91 < ((2707 : ℝ)/1869)^2664 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact hr
  have ha := hp.trans_le (pow_le_pow_left₀ (by positivity) hl 2664)
  have ht := Real.log_lt_log (by positivity : (0 : ℝ) < 51249^91) ha
  rw [Real.log_pow, Real.log_pow] at ht
  apply (div_lt_iff₀ (Real.log_pos hg)).mpr
  norm_num only [Nat.cast_ofNat] at ht
  linarith

theorem strictLocalQuota :
    let q : ℚ := 29274725275/1000000000
    let ell := q/204923077
    q/(2664/91) > 1 ∧ 7*ell ≤ 1/1000000 ∧ 4+q = 33274725275/1000000000 := by
  norm_num

theorem mixedSchedule :
    let q : ℚ := 29274725275/1000000000
    let T := max (89/4) (2+4+q+max (7+1/1000000) 8)
    T = 43274725275/1000000000 ∧
      43296000001/1000000000 - T = 21274726/1000000000 ∧ (81/4 : ℚ) < 23 := by
  norm_num

theorem explicitSchedule :
    let q : ℚ := 29274725275/1000000000
    let T := max (89/4) (2+4+q+max (8+1/1000000) 8)
    T = 43274726275/1000000000 ∧
      43296001001/1000000000 - T = 21274726/1000000000 ∧ (81/4 : ℚ) < 23 := by
  norm_num

theorem conditionalRootSchedule :
    let q : ℚ := 29274725275/1000000000
    max (89/4) (5+q+8) = 42274725275/1000000000 ∧
      max (89/4) (5+q+8+1/1000000) = 42274726275/1000000000 := by
  norm_num

#print axioms distanceCash
#print axioms splitDormantCharge
#print axioms allPrefixClaims
#print axioms zeroGram
#print axioms prefixControlsSign
#print axioms translatedDifference
#print axioms cycleTranslation
#print axioms retainedRootBudget
#print axioms rankGuard
#print axioms fundedFloors
#print axioms sixSlotRate
#print axioms strictLocalQuota
#print axioms mixedSchedule
#print axioms explicitSchedule
#print axioms conditionalRootSchedule

end Stage30Audit
