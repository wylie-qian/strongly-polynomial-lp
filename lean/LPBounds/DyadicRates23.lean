import LPBounds.Rates23

/-!
# Costs for repeated searches with frozen dyadic priors

Each entry distributes a fixed rational exponent over a constant number of
independent short roots. The foreground computations scan the local direction
boxes. The cost of the integer flow is charged at the cumulative depth of the
block that actually requests it.
-/

namespace LPBounds

/-- One complete leaf has unit raw mass regardless of its integer width. -/
theorem dyadic23_leaf_probability (w c : ℚ) (hw : 0 < w) (hc : 0 < c) :
    w * (1/(w*c)) = 1/c := by field_simp

/-- A fixed circuit's exceptional repetitions can be a strict minority. -/
theorem dyadic23_repetition_majority (bad bound : ℕ) (hb : bad ≤ bound) :
    bad < (2*bound+1)-bad := by omega

structure DyadicRate23 where
  slots : ℕ
  blocks : ℕ
  quota : ℚ

/-- The conservative local estimate even allows the square of the 36-direction
box enumeration, with spare powers for accessing the local event list. -/
def dyadic23Scan (g : DyadicRate23) (width : ℚ) : ℚ :=
  (g.slots:ℚ)+1+width+80*g.quota/g.blocks

def dyadic23Credit (gs : List DyadicRate23) : ℚ :=
  (gs.map fun g => g.quota/rates23TreeCap g.slots).sum

def dyadic23Queries (gs : List DyadicRate23) : ℚ :=
  6+(gs.map DyadicRate23.quota).sum

/-- The width exponent is four for the compressed ordered gaps. Eight also
allows a quadratic-in-width dictionary primitive on every local operation. -/
def dyadic23Costs (bits : Bool) (width prior : ℚ) : List DyadicRate23 → ℚ × ℚ
  | [] => (max (89/4) (2+prior+13), 81/4)
  | g :: gs =>
    let flow := (g.slots:ℚ) + (if bits then 7 else 3)
    let foreground := max flow (dyadic23Scan g width)
    let below := dyadic23Costs bits width (prior+g.quota) gs
    (max (2+prior+g.quota+foreground) below.1, max foreground below.2)

def dyadic23Seven : List DyadicRate23 := [⟨7,4096,30.528231⟩]
def dyadic23Tail : List DyadicRate23 := [⟨7,4096,29.538342⟩,⟨6,128,1⟩]

/-- Pure seven-slot schedule. Wide prices still enter the arithmetic model's
local geometry and only the goods graph uses wide integer registers. -/
theorem dyadic23_seven_schedule :
    1 < dyadic23Credit dyadic23Seven ∧ dyadic23Queries dyadic23Seven = 36.528231 ∧
    dyadic23Costs false 4 6 dyadic23Seven = (51.528231,81/4) ∧
    dyadic23Costs true 4 6 dyadic23Seven = (52.528231,81/4) := by decide +kernel

/-- One entire ordinary exponent of six-slot calls pays for the larger
seven-slot price in the preceding blocks. -/
theorem dyadic23_tail_schedule :
    dyadic23Credit dyadic23Tail = 5884331627171/5884331596615 ∧
    1 < dyadic23Credit dyadic23Tail ∧ dyadic23Queries dyadic23Tail = 36.538342 ∧
    dyadic23Costs true 4 6 dyadic23Tail = (51.538342,81/4) := by decide +kernel

/-- All charged local scans, including a double enumeration of the direction
intervals, fit under the calibration exponent in both time-optimal schedules. -/
theorem dyadic23_scan_headroom :
    dyadic23Scan ⟨7,4096,30.528231⟩ 4 < 13 ∧
    dyadic23Scan ⟨7,4096,29.538342⟩ 4 < 13 ∧
    dyadic23Scan ⟨6,128,1⟩ 4 < 13 := by decide +kernel

/-- Conservative alternative if all dictionary and geometry operations pay the
square of the length of their wide operands. -/
theorem dyadic23_quadratic_width :
    (dyadic23Costs true 8 6 dyadic23Tail).1 < 54.17 ∧
    (dyadic23Costs true 8 6 dyadic23Tail).2 = 81/4 := by decide +kernel

end LPBounds
