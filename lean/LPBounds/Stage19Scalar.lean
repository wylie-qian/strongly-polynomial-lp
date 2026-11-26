import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Scalar-register operations for the Stage 19 market implementation

The arithmetic model charges ring operations and comparisons on scalar
registers, and charges explicit strings by their actual bit operations.
This file proves two concrete interfaces that keep those costs separate:

* a comparison-and-subtraction procedure serializes a bounded integer
  scalar into exactly `b` binary digits;
* Newton-basis sums over arbitrarily long integer intervals are obtained
  from endpoint values using only rational arithmetic with denominators
  depending on the polynomial degree.

No floor, numerator extraction, or scalar-to-string primitive is assumed.
These are local algorithmic correctness lemmas. They do not assert the
runtime or completeness of the whole LP solver or its dynamic index.
-/

namespace LPBounds

open scoped BigOperators
noncomputable section

/-- High-order-first binary words. -/
def stage19WordValue : List Bool → ℕ
  | [] => 0
  | bit :: tail => (if bit then 2 ^ tail.length else 0) + stage19WordValue tail

/-- An explicit trace records the output string, remaining scalar, and
the number of order comparisons made by the conversion procedure. -/
structure Stage19BitTrace where
  bits : List Bool
  residual : ℝ
  comparisons : ℕ

/-- Each step performs one scalar comparison, possibly subtracts the current
power of two, emits one bit, and halves its threshold. The initial threshold
is `2^b / 2`. Halving may equivalently read the preceding entry of a table
`1, 2, ..., 2^b` constructed by `b` doublings. -/
def stage19Binary : ℕ → ℝ → ℝ → Stage19BitTrace
  | 0, _, x => ⟨[], x, 0⟩
  | b + 1, scale, x =>
      if scale ≤ x then
        let next := stage19Binary b (scale / 2) (x - scale)
        ⟨true :: next.bits, next.residual, next.comparisons + 1⟩
      else
        let next := stage19Binary b (scale / 2) x
        ⟨false :: next.bits, next.residual, next.comparisons + 1⟩

/-- The explicit output has exactly one bit per scalar comparison. -/
theorem stage19_binary_work (b : ℕ) (scale x : ℝ) :
    (stage19Binary b scale x).bits.length = b ∧
      (stage19Binary b scale x).comparisons = b := by
  induction b generalizing scale x with
  | zero => simp [stage19Binary]
  | succ b ih =>
      simp only [stage19Binary]
      split <;> simp [ih]

private theorem stage19_threshold (b : ℕ) :
    (2 : ℝ) ^ (b + 1) / 2 = 2 ^ b := by
  rw [pow_succ]
  ring

/-- For a real input in the advertised box, the procedure leaves a residual
in `[0,1)` and its emitted integer plus that residual is exactly the input. -/
theorem stage19_binary_reconstruction (b : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hu : x < (2 : ℝ) ^ b) :
    let out := stage19Binary b ((2 : ℝ) ^ b / 2) x
    0 ≤ out.residual ∧ out.residual < 1 ∧
      (stage19WordValue out.bits : ℝ) + out.residual = x := by
  induction b generalizing x with
  | zero => simpa [stage19Binary, stage19WordValue] using ⟨hx, hu⟩
  | succ b ih =>
      rw [stage19_threshold]
      simp only [stage19Binary]
      split
      next h =>
        have lo : 0 ≤ x - (2 : ℝ) ^ b := sub_nonneg.mpr h
        have hi : x - (2 : ℝ) ^ b < (2 : ℝ) ^ b := by
          rw [pow_succ] at hu
          linarith
        have hrec := ih (x - (2 : ℝ) ^ b) lo hi
        have len := (stage19_binary_work b ((2 : ℝ) ^ b / 2) (x - (2 : ℝ) ^ b)).1
        dsimp only at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, ?_⟩
        simp only [stage19WordValue, ↓reduceIte, len,
          Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        linarith [hrec.2.2]
      next h =>
        have hrec := ih x hx (lt_of_not_ge h)
        dsimp only at hrec ⊢
        simpa only [stage19WordValue, Bool.false_eq_true, ↓reduceIte,
          zero_add] using hrec

/-- Integer-valued scalar registers are serialized exactly. The theorem
does not assume access to the input's numerator or binary representation. -/
theorem stage19_binary_integer (b z : ℕ) (hz : z < 2 ^ b) :
    let out := stage19Binary b ((2 : ℝ) ^ b / 2) (z : ℝ)
    stage19WordValue out.bits = z ∧ out.residual = 0 ∧
      out.bits.length = b ∧ out.comparisons = b := by
  have hu : (z : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast hz
  have hrec := stage19_binary_reconstruction b (z : ℝ) (by positivity) hu
  dsimp only at hrec ⊢
  let out := stage19Binary b ((2 : ℝ) ^ b / 2) (z : ℝ)
  have low : stage19WordValue out.bits ≤ z := by
    exact_mod_cast (show (stage19WordValue out.bits : ℝ) ≤ (z : ℝ) by
      dsimp [out]
      linarith [hrec.1, hrec.2.2])
  have high : z < stage19WordValue out.bits + 1 := by
    exact_mod_cast (show (z : ℝ) < (stage19WordValue out.bits : ℝ) + 1 by
      dsimp [out]
      linarith [hrec.2.1, hrec.2.2])
  have eq : stage19WordValue out.bits = z := by omega
  have zero : out.residual = 0 := by
    have hev := hrec.2.2
    change (stage19WordValue out.bits : ℝ) + out.residual = (z : ℝ) at hev
    rw [eq] at hev
    linarith
  exact ⟨eq, zero, (stage19_binary_work b _ _).1, (stage19_binary_work b _ _).2⟩

/-- The additional comparison selects a sign and then serializes the
magnitude by the same scalar-only procedure. -/
def stage19SignedBinary (b : ℕ) (x : ℝ) : Bool × Stage19BitTrace :=
  if x < 0 then (true, stage19Binary b ((2 : ℝ) ^ b / 2) (-x))
  else (false, stage19Binary b ((2 : ℝ) ^ b / 2) x)

def stage19SignedValue (out : Bool × Stage19BitTrace) : ℤ :=
  if out.1 then -(stage19WordValue out.2.bits : ℤ)
  else (stage19WordValue out.2.bits : ℤ)

/-- Signed integer prices require one sign bit and `b` magnitude bits. -/
theorem stage19_binary_signed (b : ℕ) (z : ℤ) (hz : z.natAbs < 2 ^ b) :
    stage19SignedValue (stage19SignedBinary b (z : ℝ)) = z := by
  have hword := (stage19_binary_integer b z.natAbs hz).1
  by_cases h : z < 0
  · have hreal : (z : ℝ) < 0 := by exact_mod_cast h
    have hmag : (z.natAbs : ℝ) = -(z : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_neg h, Int.cast_neg]
    rw [hmag] at hword
    simp only [stage19SignedBinary, hreal, ↓reduceIte, stage19SignedValue,
      hword]
    rw [Int.natCast_natAbs, abs_of_neg h, neg_neg]
  · have hreal : ¬ (z : ℝ) < 0 := by exact_mod_cast h
    have hmag : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_nonneg (le_of_not_gt h)]
    rw [hmag] at hword
    simp only [stage19SignedBinary, hreal, ↓reduceIte, stage19SignedValue,
      Bool.false_eq_true, hword]
    rw [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt h)]

/-- The sign test adds exactly one comparison. -/
theorem stage19_signed_binary_work (b : ℕ) (x : ℝ) :
    (stage19SignedBinary b x).2.bits.length + 1 = b + 1 ∧
      (stage19SignedBinary b x).2.comparisons + 1 = b + 1 := by
  unfold stage19SignedBinary
  split <;> simpa using stage19_binary_work b ((2 : ℝ) ^ b / 2) _

/-- Serializing an entire price vector pays the bit work once per price,
rather than once per visited history-index node. -/
theorem stage19_price_serialization_work {I : Type*} [Fintype I]
    (b : ℕ) (price : I → ℝ) :
    ∑ i, ((stage19SignedBinary b (price i)).2.comparisons + 1) =
      Fintype.card I * (b + 1) := by
  simp only [(stage19_signed_binary_work b _).2, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

/-- Strict comparisons on known integer scalar values need only a unit
translation. No rounding operation is needed for integer-price histories. -/
theorem stage19_integer_strict (x y : ℤ) :
    ((x : ℝ) < (y : ℝ)) ↔ (x : ℝ) ≤ (y : ℝ) - 1 := by
  have h : x < y ↔ x ≤ y - 1 := by omega
  exact_mod_cast h

/-- The opposite side of a closed integer difference cut is another
closed integer difference cut with a negated threshold minus one. -/
theorem stage19_difference_complement (x y bound : ℤ) :
    ¬ ((x : ℝ) - (y : ℝ) ≤ (bound : ℝ)) ↔
      (y : ℝ) - (x : ℝ) ≤ -(bound : ℝ) - 1 := by
  have h : ¬ (x - y ≤ bound) ↔ y - x ≤ -bound - 1 := by omega
  exact_mod_cast h

/-- Newton's polynomial basis. Its denominator is the degree factorial,
independent of the size or bit length of the evaluation point. -/
def stage19Newton (x : ℝ) (degree : ℕ) : ℝ :=
  (∏ i ∈ Finset.range degree, (x - (i : ℝ))) / degree.factorial

private theorem stage19_newton_product (x : ℝ) (degree : ℕ) :
    (∏ i ∈ Finset.range (degree + 1), (x + 1 - (i : ℝ))) =
      (x + 1) * ∏ i ∈ Finset.range degree, (x - (i : ℝ)) := by
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
  have eq : (fun i : ℕ => x + 1 - ((i : ℝ) + 1)) = fun i : ℕ => x - (i : ℝ) := by
    funext i
    ring
  rw [eq, mul_comm]

/-- The exact finite-difference identity behind fixed-degree endpoint
summation. Only multiplication and division by fixed integers occur. -/
theorem stage19_newton_difference (x : ℝ) (degree : ℕ) :
    stage19Newton (x + 1) (degree + 1) - stage19Newton x (degree + 1) =
      stage19Newton x degree := by
  have hfact : (degree.factorial : ℝ) ≠ 0 := by positivity
  have hdegree : ((degree : ℝ) + 1) ≠ 0 := by positivity
  unfold stage19Newton
  rw [stage19_newton_product, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Summation over an interval, including intervals starting at negative
integers, is replaced by two endpoint evaluations. The statement is even
valid for real translated arithmetic progressions. -/
theorem stage19_newton_sum (start : ℝ) (length degree : ℕ) :
    ∑ i ∈ Finset.range length, stage19Newton (start + (i : ℝ)) degree =
      stage19Newton (start + (length : ℝ)) (degree + 1) -
        stage19Newton start (degree + 1) := by
  induction length with
  | zero => simp
  | succ length ih =>
      rw [Finset.sum_range_succ, ih]
      have h := stage19_newton_difference (start + (length : ℝ)) degree
      push_cast
      rw [show start + ((length : ℝ) + 1) = (start + (length : ℝ)) + 1 by ring]
      linarith

/-- A polynomial supplied in Newton form can be summed by fixed-degree
arithmetic, with no traversal of the interval and no integer-part query. -/
theorem stage19_newton_polynomial_sum (start : ℝ) (length degree : ℕ)
    (coefficient : ℕ → ℝ) :
    (∑ i ∈ Finset.range length,
      ∑ k ∈ Finset.range (degree + 1),
        coefficient k * stage19Newton (start + (i : ℝ)) k) =
    ∑ k ∈ Finset.range (degree + 1), coefficient k *
      (stage19Newton (start + (length : ℝ)) (k + 1) -
        stage19Newton start (k + 1)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, stage19_newton_sum]

end
end LPBounds
