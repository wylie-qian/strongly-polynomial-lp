import LPBounds.Stage17
import LPBounds.Stage20
import LPBounds.BlockParameters21
import LPBounds.CalibrationDigits21
import LPBounds.MarketFlow21
import LPBounds.MarketSummary21
import LPBounds.PriceScale21
import LPBounds.RestartBlock21
import LPBounds.Tree21
import LPBounds.WeightedLeaf21

/-! Exact exponent arithmetic for the stage 21 ledger. Quotas are written
in hundredths. The geometric index, calibration and LP running-time
estimates supplying this ledger are derived in research/stage21. -/

namespace LPBounds

inductive BlockIndex21 where
  | everyCut | batch | summary

def block21Schedule : List (ℕ × ℕ) :=
  [(5,1435), (5,1148), (4,1173), (4,879), (3,913), (3,609)]

def block21RateCap : ℕ → ℚ
  | 3 => 55021/1000
  | 4 => 38465/1000
  | 5 => 32802/1000
  | _ => 0

def block21LeafCredit (rows : List (ℕ × ℕ)) : ℚ :=
  (rows.map fun (k,q) => ((q:ℚ)/100-4)/block21RateCap k).sum

def block21IndexOverhead : BlockIndex21 → ℕ → ℚ
  | .everyCut, _ => 5
  | .batch, k => 5/(k:ℚ)
  | .summary, _ => 0

/-- Prefix demand counts instances of the current block. Its accumulated
quota counts all physical quotes through the end of this block. -/
def block21Cost (kind : BlockIndex21) (calibration extra : ℚ) (acc : ℚ) :
    List (ℕ × ℕ) → ℚ
  | [] => max 28 (max (7 + acc) (2 + calibration + acc))
  | (k,q) :: rest =>
    let x := (q:ℚ)/100
    let s := acc+x
    let history := k+3+block21IndexOverhead kind k+acc+k*x
    let flow := 3*(k:ℚ)+7+s
    let scans := (k:ℚ)+8+s
    max (extra + max history (max flow scans)) (block21Cost kind calibration extra s rest)

/-- The caps used in the rational quota certificate bound the actual
logarithmic rates of the three different block types. -/
theorem stage21_actual_rates :
    block21_three.exponent < ((block21RateCap 3 : ℚ) : ℝ) ∧
    FourSlotCandidate.treeExponent < ((block21RateCap 4 : ℚ) : ℝ) ∧
    block21_five.exponent < ((block21RateCap 5 : ℚ) : ℝ) := by
  norm_num [block21RateCap]
  exact ⟨by linarith [block21_three_tree_exponent.2],
    by linarith [chartPrice_tree_exponent.2], by linarith [block21_five_tree_exponent.2]⟩

theorem stage21_leaf_schedule :
    block21LeafCredit block21Schedule = 992012415377/991736963679 ∧
    1 < block21LeafCredit block21Schedule ∧
    (block21Schedule.map Prod.snd).sum = 6157 := by decide +kernel

/-- Both accounting conventions include flow, representative scans, the
written prices, calibration in all epochs, and shared reconstruction. -/
theorem stage21_summary_ledger :
    block21Cost .summary 13 0 0 block21Schedule = 7975/100 ∧
    block21Cost .summary 13 4 0 block21Schedule = 8375/100 := by decide +kernel

/-- An exact-payment fallback using the old trial-cut index, without the
representative summary or the direct digit extraction algorithm. -/
theorem stage21_direct_index_fallback :
    let rows := [(5,1433), (5,1146), (5,918), (4,943), (4,707), (3,740), (3,494)]
    1 < block21LeafCredit rows ∧ block21Cost .everyCut 17 0 0 rows ≤ 8469/100 ∧
    block21Cost .everyCut 17 4 0 rows ≤ 8869/100 := by decide +kernel

theorem stage21_microblock_fallback :
    let rows := [(5,1441), (5,1152), (5,922), (4,941), (4,706), (3,725), (3,483)]
    1 < block21LeafCredit rows ∧ block21Cost .batch 13 0 0 rows ≤ 8105/100 ∧
    block21Cost .batch 13 4 0 rows ≤ 8505/100 := by decide +kernel

end LPBounds
