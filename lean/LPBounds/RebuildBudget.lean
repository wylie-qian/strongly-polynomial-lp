import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Piecewise bit-length reduction for the online proxy compressor. -/

namespace LPBounds

/-- Scaling by 2^s and adding the protected-projection error costs at most
    one bit above the scaled input when the error fits under the same power. -/
theorem recode_scaled_bit_bound {d k h s : ℕ} {old projection next : ℝ}
    (hk : h + (d+1)*s ≤ k) (ho : old ≤ 2^k)
    (hp : projection ≤ 2^(h+d*s)) (hn : next ≤ old/2^s + projection) :
    next ≤ 2^(k-s+1) := by
  have hs : s ≤ k := by nlinarith
  have he : h+d*s ≤ k-s := by
    have aux : h+d*s+s ≤ k := by nlinarith
    omega
  have split : (2:ℝ)^k = 2^(k-s)*2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  have hold : old/2^s ≤ (2:ℝ)^(k-s) :=
    (div_le_iff₀ (by positivity)).2 (split ▸ ho)
  have hproj : projection ≤ (2:ℝ)^(k-s) :=
    hp.trans (pow_le_pow_right₀ (by norm_num) he)
  rw [pow_succ]
  linarith

/-- With p=d+1, the selected quotient saves at least a 1/(4p) fraction
    of the excess bits whenever the old excess is greater than 8p. -/
theorem recode_stride {p t u : ℕ} (hp : 0 < p) (ht : 8*p < t)
    (hu : u + t / (2*p) ≤ t+1) : 4*p*u + t ≤ 4*p*t := by
  let s := t / (2*p)
  have hnear : t < (s+1)*(2*p) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*p)).1 (Nat.lt_succ_self s)
  have hs : 4 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < 2*p)).2 (by omega)
  have hsp := Nat.mul_le_mul_left p hs
  have htu : u + s ≤ t+1 := hu
  have hp' := Nat.mul_le_mul_left (4*p) htu
  nlinarith

private theorem recode_stretch {C : ℕ} (hC : 0 < C) (f : ℕ → ℕ)
    (step : ∀ i, C*f (i+1) + f i ≤ C*f i) (a n : ℕ) :
    (C+n) * f (a+n) ≤ C*f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step (a+n)
    have mono : f (a+n+1) ≤ f (a+n) := (Nat.mul_le_mul_left_iff hC).1 (by omega)
    have hm := Nat.mul_le_mul_left n mono
    change (C+(n+1))*f (a+n+1) ≤ C*f a
    nlinarith

private theorem recode_blocks {C : ℕ} (hC : 0 < C) (f : ℕ → ℕ)
    (step : ∀ i, C*f (i+1) + f i ≤ C*f i) (k : ℕ) :
    2^k * f (k*C) ≤ f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := recode_stretch hC f step (k*C) C
    have hhalf : 2*f (k*C+C) ≤ f (k*C) := (Nat.mul_le_mul_left_iff hC).1 (by nlinarith)
    rw [Nat.succ_mul, pow_succ]
    calc
      _ = 2^k * (2*f (k*C+C)) := by ring
      _ ≤ 2^k * f (k*C) := Nat.mul_le_mul_left _ hhalf
      _ ≤ _ := ih

/-- Record the excess as zero after stopping. At most 4p(1+floor(log₂ t₀))
    outer passes suffice, including the final stopping test. -/
theorem recode_bounded_passes {p : ℕ} (hp : 0 < p) (f : ℕ → ℕ)
    (done : ∀ i, f i ≤ 8*p → f (i+1) = 0)
    (advance : ∀ i, 8*p < f i → f (i+1) + f i/(2*p) ≤ f i+1) :
    f ((Nat.log 2 (f 0)+1)*(4*p)) = 0 := by
  have hC : 0 < 4*p := by omega
  have step (i : ℕ) : 4*p*f (i+1) + f i ≤ 4*p*f i := by
    by_cases hi : f i ≤ 8*p
    · rw [done i hi, Nat.mul_zero, Nat.zero_add]
      exact Nat.le_mul_of_pos_left _ hC
    · exact recode_stride hp (by omega) (advance i (by omega))
  have bound := recode_blocks hC f step (Nat.log 2 (f 0)+1)
  have initial := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (f 0)
  by_contra hn
  have one : 1 ≤ f ((Nat.log 2 (f 0)+1)*(4*p)) := by omega
  have hm := Nat.mul_le_mul_left (2^(Nat.log 2 (f 0)+1)) one
  simp only [Nat.mul_one] at hm
  omega

/-- Multiply the shared rebuild count, all grid calls per rebuild, and the
    two bit budgets for a grid. The four prefactors can retain logarithms. -/
theorem recode_rebuild_costs {N epochs calls school fast e g u v : ℕ}
    (he : epochs ≤ e*N^2) (hg : calls ≤ g*N^4)
    (hs : school ≤ u*N^22) (hf : fast ≤ v*N^20) :
    epochs*calls*school ≤ (e*g*u)*N^28 ∧ epochs*calls*fast ≤ (e*g*v)*N^26 := by
  constructor
  · calc
      _ ≤ (e*N^2)*(g*N^4)*(u*N^22) := Nat.mul_le_mul (Nat.mul_le_mul he hg) hs
      _ = _ := by ring
  · calc
      _ ≤ (e*N^2)*(g*N^4)*(v*N^20) := Nat.mul_le_mul (Nat.mul_le_mul he hg) hf
      _ = _ := by ring

end LPBounds
