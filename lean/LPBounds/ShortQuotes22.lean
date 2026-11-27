import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Bounds for the quantized market on goods and its two-hop residual graph.
Each positive unit has one possible predecessor, and each negative unit has
one possible successor. Integral potentials on goods extend to these units. -/

namespace LPBounds

open scoped BigOperators

/-- With scale D, flooring approximate normalized masses adds at most
one unit of L1 error per representative before division by D. -/
theorem shortQuotes22_grid_error {I : Type*} (s : Finset I) (w ρ : I → ℝ)
    (D : ℝ) (hD : 0 < D) :
    (∑ i ∈ s, |w i - (⌊D * ρ i⌋ : ℝ) / D|) ≤
      (∑ i ∈ s, |w i - ρ i|) + s.card / D := by
  calc
    _ ≤ ∑ i ∈ s, (|w i - ρ i| + 1 / D) := by
      apply Finset.sum_le_sum
      intro i hi
      have hlo : (⌊D * ρ i⌋ : ℝ) / D ≤ ρ i :=
        (div_le_iff₀ hD).2 (by simpa [mul_comm] using Int.floor_le (D * ρ i))
      have hup : ρ i - (⌊D * ρ i⌋ : ℝ) / D ≤ 1 / D := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hD]
        simpa [mul_comm, add_comm] using (Int.lt_floor_add_one (D * ρ i)).le
      apply (abs_sub_le (w i) (ρ i) _).trans
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith only [hup]
    _ = _ := by simp [Finset.sum_add_distrib, div_eq_mul_inv]

/-- Any price clearing the grid market incurs at most the L1 weight error
against all gains with absolute value at most one, including worst ties. -/
theorem shortQuotes22_clearing_transfer {I : Type*} (s : Finset I) (w a g : I → ℝ)
    (hg : ∀ i ∈ s, |g i| ≤ 1) (hclear : ∑ i ∈ s, a i * g i ≤ 0) :
    ∑ i ∈ s, w i * g i ≤ ∑ i ∈ s, |w i - a i| := by
  have bound : (∑ i ∈ s, w i * g i) - (∑ i ∈ s, a i * g i) ≤
      ∑ i ∈ s, |w i - a i| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hg i hi) (abs_nonneg (w i - a i)))
  linarith only [bound, hclear]

/-- Combining the grid and clearing bounds allows zero integer capacities
for tiny positive experts without losing more than the displayed fee. -/
theorem shortQuotes22_quantized_clearing {I : Type*} (s : Finset I) (w ρ g : I → ℝ)
    (D : ℝ) (hD : 0 < D) (hg : ∀ i ∈ s, |g i| ≤ 1)
    (hclear : ∑ i ∈ s, ((⌊D * ρ i⌋ : ℝ) / D) * g i ≤ 0) :
    ∑ i ∈ s, w i * g i ≤ (∑ i ∈ s, |w i - ρ i|) + s.card / D :=
  (shortQuotes22_clearing_transfer s w _ g hg hclear).trans
    (shortQuotes22_grid_error s w ρ D hD)

/-- For each pair of an incoming and an outgoing residual arc, the cost of
the compressed arc is their sum. Its difference constraint holds for every
pair exactly when the integral core potential extends to the middle unit. -/
theorem shortQuotes22_two_hop_potential {I J : Type*} (ins : Finset I) (outs : Finset J)
    (hin : ins.Nonempty) (pin cin : I → ℤ) (pout cout : J → ℤ) :
    (∀ i ∈ ins, ∀ j ∈ outs, pout j ≤ pin i + cin i + cout j) ↔
      ∃ mid : ℤ, (∀ i ∈ ins, mid ≤ pin i + cin i) ∧
        ∀ j ∈ outs, pout j ≤ mid + cout j := by
  constructor
  · intro h
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hin (fun r => pin r + cin r)
    refine ⟨pin i + cin i, ?_, h i hi⟩
    intro r hr
    rw [← heq]
    exact Finset.inf'_le _ hr
  · rintro ⟨mid, h₁, h₂⟩ i hi j hj
    have := h₁ i hi
    have := h₂ j hj
    omega

/-- A positive unit is reached from the bank if free or its assigned good
if trading. Setting its potential to that unique incoming tight potential
extends the compressed constraints for every outgoing option. -/
theorem shortQuotes22_positive_star {I : Type*} (p c : ℤ) (q d : I → ℤ) :
    (∀ j, q j ≤ p + c + d j) ↔
      ∃ mid : ℤ, mid = p + c ∧ ∀ j, q j ≤ mid + d j := by
  constructor
  · exact fun h => ⟨p + c, rfl, h⟩
  · rintro ⟨mid, rfl, h⟩
    exact h

/-- A negative unit leaves through the bank if free or its assigned good if
trading. Taking its unique outgoing arc tight extends every incoming arc,
including the case that no incoming option exists. -/
theorem shortQuotes22_negative_star {I : Type*} (p c : I → ℤ) (q d : ℤ) :
    (∀ i, q ≤ p i + c i + d) ↔
      ∃ mid : ℤ, q = mid + d ∧ ∀ i, mid ≤ p i + c i := by
  constructor
  · intro h
    exact ⟨q - d, by omega, fun i => by have := h i; omega⟩
  · rintro ⟨mid, heq, h⟩ i
    have := h i
    omega

/-- Both expanded residual arcs on a tight augmentation have zero reduced
cost. Their new reversals still obey the same integer potential. -/
theorem shortQuotes22_tight_arc_reversal (p mid q a b : ℤ)
    (hi : mid ≤ p + a) (ho : q ≤ mid + b) (ht : q = p + a + b) :
    mid = p + a ∧ q = mid + b ∧ p ≤ mid - a ∧ mid ≤ q - b := by omega

/-- On a simple core path, each positive unit can be used at most once
because its predecessor is fixed; the same follows for a negative unit
from its fixed successor. Thus expanding heap minima cannot reuse a unit. -/
theorem shortQuotes22_simple_lift {T V E : Type*} (src dst : T → V) (owner : T → E)
    (hs : Function.Injective src) (ht : Function.Injective dst)
    (hstar : ∀ e, (∀ i j, owner i = e → owner j = e → src i = src j) ∨
      (∀ i j, owner i = e → owner j = e → dst i = dst j)) :
    Function.Injective owner := by
  intro i j he
  rcases hstar (owner j) with hp | hn
  · exact hs (hp i j he rfl)
  · exact ht (hn i j he rfl)

/-- A bidirectional zero-cost bypass identifies the two bank potentials. -/
theorem shortQuotes22_banks_agree (source sink : ℤ)
    (hf : 0 ≤ source - sink) (hr : 0 ≤ sink - source) : source = sink := by omega

/-- For signed prefix sums, the first large magnitude remains large when
one more digit is read, even with negative coefficients in the affine form. -/
theorem shortQuotes22_prefix_monotone (h u digit : ℤ)
    (hd : |digit| ≤ h) (hu : 2*h < |u|) : 2*h < |2*u+digit| := by
  rw [abs_le] at hd
  rw [lt_abs] at hu ⊢
  omega

/-- At the first crossing the actual signed prefix fits within five times
the coefficient budget, so a centered residue of greater width decodes it. -/
theorem shortQuotes22_prefix_first_bound (h u digit : ℤ)
    (hu : |u| ≤ 2*h) (hd : |digit| ≤ h) : |2*u+digit| ≤ 5*h := by
  rw [abs_le] at hu hd ⊢
  omega

/-- A separated truncated affine form and its true normalized value have
the same sign. The no-crossing case is decoded exactly at the units digit. -/
theorem shortQuotes22_prefix_sign (h u value : ℝ) (h₀ : 0 ≤ h)
    (hsep : 2*h < |u|) (htail : |value-u| ≤ h) :
    (0 < value ↔ 0 < u) ∧ (value < 0 ↔ u < 0) := by
  rw [lt_abs] at hsep
  rw [abs_le] at htail
  rcases hsep with hs | hs <;> constructor <;> constructor <;> intro hs' <;> linarith

end LPBounds
