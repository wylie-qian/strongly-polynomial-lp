import LPBounds.Stage21
import LPBounds.GainIndex22
import LPBounds.GraphRebuild22
import LPBounds.ReachableCuts22
import LPBounds.CashSensitivity22
import LPBounds.LaggedPanels22
import LPBounds.Lookahead22
import LPBounds.ShortQuotes22
import LPBounds.WealthPanels22

/-! Finite resource certificates for root-history panels. All cost exponents
below are integer hundredths. The rate constants and leaf test come from the
same block types as Stage 21. The data-structure and machine cost estimates
to which these calculations apply are stated in research/stage22. -/

namespace LPBounds

inductive Panel22Arithmetic where
  | registers
  | exactLocalBits
  | roundedLocalBits

def panel22PriceBits : Panel22Arithmetic → ℕ
  | .registers => 0
  | _ => 400

def panel22Width (arithmetic : Panel22Arithmetic) (ordinary : ℕ) : ℕ :=
  match arithmetic with
  | .registers => 0
  | .exactLocalBits => max 400 ordinary
  | .roundedLocalBits => 400

def panel22TotalWithFlow (arithmetic : Panel22Arithmetic) (core : Bool) (prior : ℕ) :
    List (ℕ × ℕ) → ℕ
  | [] => max 2225 (max (700+prior) (1500+prior))
  | (k, x) :: rest =>
    let groups := 100*(k+1)
    let ordinary := x-400
    let width := panel22Width arithmetic ordinary
    let price := panel22PriceBits arithmetic
    let quotes := 200+prior+x
    let index := 200+prior+groups+400+k*ordinary+width
    let flow := quotes + if core then 100*(k+7) else 2*groups+price
    let scan := quotes+groups+width
    let ranks := quotes+groups+price
    max (max (max index flow) (max scan ranks)) (panel22TotalWithFlow arithmetic core (prior+x) rest)

abbrev panel22TotalCost (arithmetic : Panel22Arithmetic) :=
  panel22TotalWithFlow arithmetic false

/-- This is the maximum instantaneous charge, before any amortization. It
even includes the option to rescan all raw cuts of a merged interval. -/
def panel22PeakCost (arithmetic : Panel22Arithmetic) : List (ℕ × ℕ) → ℕ
  | [] => max 2025 (max 1300 (500+panel22PriceBits arithmetic))
  | (k,x) :: rest =>
    let groups := 100*(k+1)
    let ordinary := x-400
    let width := panel22Width arithmetic ordinary
    let price := panel22PriceBits arithmetic
    max (max (groups+k*ordinary+width) (groups+x+price))
      (max (max (2*groups+price) (groups+width)) (panel22PeakCost arithmetic rest))

def panel22MixedTotal : List (ℕ × ℕ) :=
  [(5,1554),(5,1243),(5,994),(4,919),(4,690)]

def panel22ExactTotal : List (ℕ × ℕ) :=
  [(5,1424),(5,1187),(5,989),(5,824),(4,756),(3,656)]

def panel22RoundedTotal : List (ℕ × ℕ) :=
  [(5,1532),(5,1227),(5,981),(5,785),(5,628),(3,614)]

def panel22CoreTotal : List (ℕ × ℕ) :=
  [(5,1528),(5,1223),(5,978),(5,783),(4,708),(4,524)]

def panel22MaskRate : ℕ → ℕ
  | 3 => 22
  | 4 => 28
  | 5 => 32
  | _ => 0

/-- If rᵈ bounds the number of local events then the number of local feedback
histories at a return is at most (rᵈ)^(rate/100). -/
theorem panel22_binary_feedback_rates :
    (2:ℕ)^300 < 15133^22 ∧ (2:ℕ)^400 < 22037^28 ∧ (2:ℕ)^500 < 51097^32 ∧
    (2:ℕ)^3 < 15133 ∧ (2:ℕ)^4 < 22037 ∧ (2:ℕ)^5 < 51097 := by decide +kernel

/-- Count all possible local feedback prefixes at run endings of every length.
There are r^(d-j) places with j levels to close, each with b^j branches. -/
def panel22ScenarioCounts (b r : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => r^(d+1) + b * panel22ScenarioCounts b r d

theorem panel22_scenarios_linear (b r d : ℕ) (hr : 2*b ≤ r) :
    panel22ScenarioCounts b r d ≤ 2*r^d := by
  induction d with
  | zero => simp [panel22ScenarioCounts]
  | succ d ih =>
    have h := Nat.mul_le_mul_right (r^d) hr
    calc
      panel22ScenarioCounts b r (d+1) ≤ r^(d+1)+b*(2*r^d) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left b ih) _
      _ ≤ 2*r^(d+1) := by rw [pow_succ]; nlinarith only [h]

/-- Peak of an ordinary settlement, with a backed-up panel and branch
speculation. Exponents are in ten-thousandths so no rounding is required.
The final block finishes synchronously. -/
def panel22DelayedWork (arithmetic : Panel22Arithmetic) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,x) :: rest =>
    let tailBudget := (rest.map Prod.snd).sum
    let group := 100*(k+1)
    let ordinary := x-400
    let width := panel22Width arithmetic ordinary
    let rate := if rest.isEmpty then 0 else panel22MaskRate k
    let thisWork := 100*(group+width) + (100*(k-1)+rate)*ordinary - 100*tailBudget
    max thisWork (panel22DelayedWork arithmetic rest)

/-- Reads, pricing, calibration, medians and a complete synchronous restart
are the foreground expenses between two physical label requests. -/
def panel22Foreground (arithmetic : Panel22Arithmetic) (core : Bool) : List (ℕ × ℕ) → ℕ
  | [] => max 2025 (max 1300 (500+panel22PriceBits arithmetic))
  | (k,x) :: rest =>
    let group := 100*(k+1)
    let width := panel22Width arithmetic (x-400)
    let price := panel22PriceBits arithmetic
    let flow := if core then 100*(k+7) else 2*group+price
    max (max (group+width) (max (group+price) flow)) (panel22Foreground arithmetic core rest)

def panel22CompletePeak (arithmetic : Panel22Arithmetic) (core : Bool)
    (rows : List (ℕ × ℕ)) : ℕ :=
  max (panel22DelayedWork arithmetic rows) (100 * panel22Foreground arithmetic core rows)

def panel22MixedCapped : List (ℕ × ℕ) :=
  [(5,740),(5,740),(5,740),(5,740),(5,740),(5,739),(5,740),(5,740),(5,740),(4,660)]

def panel22BitsCapped : List (ℕ × ℕ) :=
  [(4,750),(4,750),(4,750),(4,750),(4,750),(5,660),(5,660),(5,660),(5,660),
   (4,750),(4,750),(3,654)]

/-- The funded probes supply enough depth for the weighted leaf in each of
the four schedules, with the established three-, four- and five-slot rates. -/
theorem panel22_leaf_growth :
    1 < block21LeafCredit panel22MixedTotal ∧ 1 < block21LeafCredit panel22ExactTotal ∧
    1 < block21LeafCredit panel22MixedCapped ∧ 1 < block21LeafCredit panel22BitsCapped :=
  by decide +kernel

theorem panel22_total_witnesses :
    panel22TotalCost .registers 0 panel22MixedTotal = 6970 ∧
    panel22TotalCost .exactLocalBits 0 panel22ExactTotal = 7348 ∧
    panel22PeakCost .registers panel22MixedTotal = 6370 ∧
    panel22PeakCost .exactLocalBits panel22ExactTotal = 6744 := by decide +kernel

theorem panel22_directed_witness :
    1 < block21LeafCredit panel22RoundedTotal ∧
    panel22TotalCost .roundedLocalBits 0 panel22RoundedTotal = 7267 ∧
    panel22PeakCost .roundedLocalBits panel22RoundedTotal = 6660 ∧
    (panel22RoundedTotal.map Prod.snd).sum = 5767 := by decide +kernel

theorem panel22_mixed_simultaneous :
    1 < block21LeafCredit panel22MixedTotal ∧ panel22TotalCost .registers 0 panel22MixedTotal = 6970 ∧
    panel22DelayedWork .registers panel22MixedTotal = 173928 ∧
    panel22CompletePeak .registers false panel22MixedTotal = 202500 := by decide +kernel

theorem panel22_short_simultaneous :
    1 < block21LeafCredit panel22CoreTotal ∧
    (panel22CoreTotal.map Prod.snd).sum = 5744 ∧
    panel22TotalWithFlow .roundedLocalBits true 0 panel22CoreTotal = 7244 ∧
    panel22DelayedWork .roundedLocalBits panel22CoreTotal = 165696 ∧
    panel22CompletePeak .roundedLocalBits true panel22CoreTotal = 202500 := by decide +kernel

theorem panel22_exact_local_simultaneous :
    panel22TotalCost .exactLocalBits 0 panel22ExactTotal = 7348 ∧
    panel22DelayedWork .exactLocalBits panel22ExactTotal = 163568 ∧
    panel22CompletePeak .exactLocalBits false panel22ExactTotal = 202500 := by decide +kernel

/-- With wide coordinates paid separately, x is specified in thousandths.
All quantities produced by this ledger are exponents, as rational numbers. -/
def panel22FactorSchedule : List (ℕ × ℕ) :=
  [(5,15598),(5,12478),(5,9982),(4,9066),(3,8066)]

def panel22MilliCredit (rows : List (ℕ × ℕ)) : ℚ :=
  (rows.map fun (k,x) => ((x:ℚ)/1000-4)/block21RateCap k).sum

def panel22FactorTotal (prior : ℚ) : List (ℕ × ℕ) → ℚ
  | [] => max (89/4) (15+prior)
  | (k,quota) :: rest =>
    let x := (quota:ℚ)/1000
    let ordinary := x-4
    let a := (k:ℚ)+1
    let g := (k/2 : ℕ)
    let t := ((k+1)/2 : ℕ)
    let work := max ((k:ℚ)*ordinary+4/(t:ℚ)) (4+(1+(g:ℚ))*ordinary)
    let index := 2+prior+a+4+work
    let foreground := 2+prior+x+max ((k:ℚ)+7) (max (a+4) 5)
    max index (max foreground (panel22FactorTotal (prior+x) rest))

def panel22FactorWork : List (ℕ × ℕ) → ℚ
  | [] => 0
  | (k,quota) :: rest =>
    let ordinary := (quota:ℚ)/1000-4
    let a := (k:ℚ)+1
    let t := ((k+1)/2 : ℕ)
    let g := (k/2 : ℕ)
    let localWork := max (((k:ℚ)-1)*ordinary+4/(t:ℚ)) (4+(g:ℚ)*ordinary)
    let masks := if rest.isEmpty then 0 else (panel22MaskRate k:ℚ)/100
    let downstream := ((rest.map Prod.snd).sum:ℚ)/1000
    max (a+localWork+masks*ordinary-downstream) (panel22FactorWork rest)

def panel22FactorPeak (rows : List (ℕ × ℕ)) : ℚ :=
  max (panel22FactorWork rows)
    ((rows.map fun (k,_) => max ((k:ℚ)+7) ((k:ℚ)+5)).foldl max (max (81/4) 13))

theorem panel22_factor_simultaneous :
    panel22MilliCredit panel22FactorSchedule = 1652904829841/1652894939465 ∧
    1 < panel22MilliCredit panel22FactorSchedule ∧
    (panel22FactorSchedule.map Prod.snd).sum = 55190 ∧
    panel22FactorTotal 0 panel22FactorSchedule = 21397/300 ∧
    (21397/300:ℚ) < 7133/100 ∧
    panel22FactorWork panel22FactorSchedule = 167294/9375 ∧
    panel22FactorPeak panel22FactorSchedule = 81/4 := by decide +kernel

theorem panel22_capped_witnesses :
    panel22PeakCost .registers panel22MixedCapped = 2300 ∧
    panel22TotalCost .registers 0 panel22MixedCapped = 8819 ∧
    panel22PeakCost .exactLocalBits panel22BitsCapped = 2300 ∧
    panel22TotalCost .exactLocalBits 0 panel22BitsCapped = 10052 := by decide +kernel

/-- Per successful or aborted calibration epoch. The total-cost functions
include another 2 in the exponent for the number of epochs. -/
theorem panel22_quotes_per_epoch :
    (panel22MixedTotal.map Prod.snd).sum = 5400 ∧ (panel22ExactTotal.map Prod.snd).sum = 5836 ∧
    (panel22MixedCapped.map Prod.snd).sum = 7319 ∧ (panel22BitsCapped.map Prod.snd).sum = 8544 :=
  by decide +kernel

end LPBounds
