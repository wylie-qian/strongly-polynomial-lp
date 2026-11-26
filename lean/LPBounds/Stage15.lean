import LPBounds.BlockGluing
import LPBounds.CactusFactors
import LPBounds.PlanarRank
import LPBounds.EnvelopeStep
import LPBounds.VisibilityMass
import LPBounds.IntervalMessages
import LPBounds.BoxProjection
import LPBounds.MarketSeparation

namespace LPBounds

open Finset

/-- Aggregate per-block work when the blocks count shared cut vertices in
their sizes. The block-vertex forest gives the separate size bound `hs`. -/
theorem blockMessage_pass_cost {ι : Type*} [Fintype ι] (size work : ι → ℕ)
    (N C k : ℕ) (hs : ∑ i, size i ≤ 2 * N)
    (hw : ∀ i, work i ≤ C * size i ^ (k + 1)) :
    ∑ i, work i ≤ C * (2 * N) ^ (k + 1) := by
  have part (i : ι) : size i ≤ 2 * N :=
    (single_le_sum (fun j _ => Nat.zero_le (size j)) (mem_univ i)).trans hs
  calc
    ∑ i, work i ≤ ∑ i, (C * (2 * N) ^ k) * size i := by
      apply sum_le_sum
      intro i _
      calc
        work i ≤ C * size i ^ (k + 1) := hw i
        _ = (C * size i ^ k) * size i := by rw [pow_succ, mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (part i) k))
    _ = (C * (2 * N) ^ k) * ∑ i, size i := (mul_sum ..).symm
    _ ≤ (C * (2 * N) ^ k) * (2 * N) := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [pow_succ, mul_assoc]

/-- In rank three, linearly many cubic passes and quartic additional work
give a quartic certificate budget. The oracle cost is an explicit premise. -/
theorem blockMessage_cubic_passes {N C K passes per extra : ℕ}
    (hp : passes ≤ K * N) (hw : per ≤ C * (2 * N) ^ 3) (he : extra ≤ C * N ^ 4) :
    extra + passes * per ≤ (C + 8 * K * C) * N ^ 4 := by
  calc
    _ ≤ C * N ^ 4 + (K * N) * (C * (2 * N) ^ 3) := Nat.add_le_add he (Nat.mul_le_mul hp hw)
    _ = _ := by ring

end LPBounds
