import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic certificates for re-encoding a sequence of minor proxies. -/

namespace LPBounds

open scoped BigOperators
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def recodeDot (a b : I → ℤ) : ℤ := ∑ i, a i * b i

def recodeNorm (a : I → ℤ) : ℤ := ∑ i, |a i|

private theorem recode_norm_nonneg (a : I → ℤ) : 0 ≤ recodeNorm a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- An integer test on all returned rows is a single integer test on the
    reduced base weights and their common denominator. -/
def recodePull (q : ℤ) (a : J → ℤ) (H : J → I → ℤ) (i : I) : ℤ :=
  q * ∑ j, a j * H j i

def recodeOffset (q a₀ : ℤ) (a residual : J → ℤ) : ℤ :=
  q * a₀ + recodeDot a residual

/-- With basis weights w/d and residuals r/q this numerator has denominator q*d. -/
def recodeNumerator (q d : ℤ) (w : I → ℤ) (h : I → ℤ) (r : ℤ) : ℤ :=
  q * recodeDot h w + d * r

theorem recode_clear_test (q d a₀ : ℤ) (a : J → ℤ) (H : J → I → ℤ)
    (r : J → ℤ) (w : I → ℤ) :
    q*d*a₀ + recodeDot a (fun j => recodeNumerator q d w (H j) (r j)) =
      d * recodeOffset q a₀ a r + recodeDot (recodePull q a H) w := by
  have hp : recodeDot (recodePull q a H) w =
      ∑ j, a j * (q * recodeDot (H j) w) := by
    simp only [recodeDot, recodePull, Finset.mul_sum]
    conv_lhs => enter [2, i]; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hp]
  simp only [recodeDot, recodeOffset, recodeNumerator, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have he : ∑ j, a j * (d * r j) = ∑ j, d * (a j * r j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  ring

/-- Coefficient norm after collecting an arbitrary (possibly long) history.
    It depends on the original test norm and the largest row, not the number of rows. -/
theorem recode_pull_budget {q K M a₀ : ℤ} (hq : 0 ≤ q) (hK : 0 ≤ K)
    (a : J → ℤ) (H : J → I → ℤ) (r : J → ℤ) (hH : ∀ j, recodeNorm (H j) ≤ K)
    (hr : ∀ j, |r j| ≤ q * K) (hm : |a₀| + recodeNorm a ≤ M) :
    |recodeOffset q a₀ a r| + recodeNorm (recodePull q a H) ≤ q * (1+2*K) * M := by
  have h₁ : recodeNorm (recodePull q a H) ≤ q * (K * recodeNorm a) := by
    unfold recodePull recodeNorm
    simp only [abs_mul, abs_of_nonneg hq, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hq
    calc
      (∑ i, |∑ j, a j * H j i|) ≤ ∑ i, ∑ j, |a j * H j i| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |a j| * recodeNorm (H j) := by
        rw [Finset.sum_comm]
        simp only [abs_mul, recodeNorm, Finset.mul_sum]
      _ ≤ ∑ j, K * |a j| := by
        apply Finset.sum_le_sum
        intro j _
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (hH j) (abs_nonneg (a j))
      _ = _ := (Finset.mul_sum ..).symm
  have h₂ : |recodeDot a r| ≤ q * K * recodeNorm a := by
    unfold recodeDot recodeNorm
    calc
      _ ≤ ∑ j, |a j * r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (q * K) * |a j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, mul_comm (q*K)]
        exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
      _ = _ := (Finset.mul_sum ..).symm
  have h₃ : |recodeOffset q a₀ a r| ≤ q * |a₀| + q * K * recodeNorm a := by
    apply (abs_add_le ..).trans
    simpa only [abs_mul, abs_of_nonneg hq] using add_le_add le_rfl h₂
  have hc : 0 ≤ q * (1 + 2*K) := by positivity
  calc
    _ ≤ q * |a₀| + q*K*recodeNorm a + q*(K*recodeNorm a) := add_le_add h₃ h₁
    _ ≤ q * (1+2*K) * (|a₀| + recodeNorm a) := by
      nlinarith [mul_nonneg (mul_nonneg hq hK) (abs_nonneg a₀),
        mul_nonneg hq (recode_norm_nonneg a)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hc

private theorem recode_denominator_test {d : ℤ} (hd : 0 < d) (a₀ : ℤ) (a z : J → ℤ) :
    (0 ≤ (a₀ : ℚ) + ∑ j, (a j : ℚ)*((z j : ℚ)/d)) ↔ 0 ≤ d*a₀ + recodeDot a z := by
  have h : ((a₀ : ℚ) + ∑ j, (a j : ℚ)*((z j : ℚ)/d)) * d =
      ((d*a₀ + recodeDot a z : ℤ) : ℚ) := by
    push_cast [recodeDot]
    rw [add_mul, Finset.sum_mul, mul_comm (a₀ : ℚ)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  have h' : (0:ℚ) < d := by exact_mod_cast hd
  have hc : (0 : ℚ) ≤ ((d*a₀ + recodeDot a z : ℤ) : ℚ) ↔ 0 ≤ d*a₀ + recodeDot a z := by
    exact_mod_cast Iff.rfl
  rw [← hc, ← h, mul_nonneg_iff_of_pos_right h']

/-- Transfer every bounded affine nonnegativity test through the same
    re-encoded denominator. Testing the negated form also preserves strictness and zero. -/
theorem recode_affine_agreement {q d e K M : ℤ} (hq : 0 < q) (hd : 0 < d) (he : 0 < e)
    (hK : 0 ≤ K) (w v : I → ℤ) (H : J → I → ℤ) (r : J → ℤ)
    (hH : ∀ j, recodeNorm (H j) ≤ K) (hr : ∀ j, |r j| ≤ q*K)
    (base : ∀ k₀ : ℤ, ∀ k : I → ℤ, |k₀| + recodeNorm k ≤ q*(1+2*K)*M →
      (0 ≤ d*k₀ + recodeDot k w ↔ 0 ≤ e*k₀ + recodeDot k v))
    (a₀ : ℤ) (a : J → ℤ) (ha : |a₀| + recodeNorm a ≤ M) :
    (0 ≤ (a₀ : ℚ) + ∑ j, (a j : ℚ) *
      ((recodeNumerator q d w (H j) (r j) : ℚ)/(q*d : ℤ))) ↔
    (0 ≤ (a₀ : ℚ) + ∑ j, (a j : ℚ) *
      ((recodeNumerator q e v (H j) (r j) : ℚ)/(q*e : ℤ))) := by
  rw [recode_denominator_test (mul_pos hq hd), recode_denominator_test (mul_pos hq he)]
  rw [recode_clear_test, recode_clear_test]
  exact base _ _ (recode_pull_budget hq.le hK a H r hH hr ha)

/-- A signed subset relation for the true values survives simultaneous
    approximation of its target and its generators to accuracy η. -/
theorem recode_relation_margin (v g : I → ℝ) (s : I → ℤ) {u w η : ℝ}
    (hs : ∀ i, |s i| ≤ 1)
    (he : ∀ i, |g i-v i| ≤ η) (hu : |w-u| ≤ η)
    (hh : |u-∑ i, (s i : ℝ)*v i| ≤ 2)
    (hb : ((Fintype.card I : ℝ)+1)*η ≤ 1) :
    |w - ∑ i, (s i : ℝ)*g i| ≤ 3 := by
  have err : |∑ i, (s i : ℝ)*(v i-g i)| ≤ (Fintype.card I : ℝ)*η := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : I, η := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_sub_comm]
        have hx : |(s i : ℝ)| ≤ 1 := by exact_mod_cast hs i
        simpa using mul_le_mul hx (he i) (abs_nonneg _) zero_le_one
      _ = _ := by simp
  have eq : w - ∑ i, (s i : ℝ)*g i =
      ((w-u) + (u - ∑ i, (s i : ℝ)*v i)) + ∑ i, (s i : ℝ)*(v i-g i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [eq]
  calc
    _ ≤ (|w-u| + |u-∑ i, (s i : ℝ)*v i|) + |∑ i, (s i : ℝ)*(v i-g i)| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ η + 2 + (Fintype.card I : ℝ)*η := add_le_add (add_le_add hu hh) err
    _ ≤ 3 := by linarith

/-- Only the two affine comparisons with constants ±3 are needed to pass
    the relation from the comparison assignment to the old rational answers. -/
theorem recode_relation_of_type (g f : I → ℝ) (s : I → ℤ) {v u : ℝ} {M : ℤ}
    (hs : ∀ i, |s i| ≤ 1) (hm : (Fintype.card I : ℤ)+4 ≤ M)
    (ht : ∀ a b : ℤ, ∀ c : I → ℤ, |a|+|b|+recodeNorm c ≤ M →
      ((0 ≤ (a : ℝ)+(b : ℝ)*u+∑ i, (c i : ℝ)*f i) ↔
       (0 ≤ (a : ℝ)+(b : ℝ)*v+∑ i, (c i : ℝ)*g i)))
    (hg : |v-∑ i, (s i : ℝ)*g i| ≤ 3) : |u-∑ i, (s i : ℝ)*f i| ≤ 3 := by
  have norms : recodeNorm s ≤ (Fintype.card I : ℤ) := by
    simpa [recodeNorm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  have hneg : recodeNorm (fun i => -s i) = recodeNorm s := by simp [recodeNorm]
  have low := (ht 3 1 (fun i => -s i) (by rw [hneg]; norm_num; omega)).2
  have high := (ht 3 (-1) s (by norm_num; omega)).2
  simp only [Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
    Finset.sum_neg_distrib] at low high
  rw [abs_le] at hg ⊢
  constructor
  · have := low (by linarith [hg.1]); linarith
  · have := high (by linarith [hg.2]); linarith

def recodeDistanceSq (c : I → ℤ) (r : ℝ) : ℝ := (∑ i, (c i : ℝ)^2) + r^2

/-- Cost of the graph-lattice comparison point furnished by an old short relation. -/
theorem recode_witness_distance (s : I → ℤ) (r : ℝ) (hs : ∀ i, |s i| ≤ 1)
    (hr : |r| ≤ 3) : recodeDistanceSq s r ≤ (Fintype.card I : ℝ)+9 := by
  unfold recodeDistanceSq
  have h : (∑ i, (s i : ℝ)^2) ≤ ∑ _ : I, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have t : |(s i : ℝ)| ≤ 1 := by exact_mod_cast hs i
    nlinarith [sq_abs (s i : ℝ), mul_self_le_mul_self (abs_nonneg (s i : ℝ)) t]
  have hr' : r^2 ≤ 9 := by nlinarith [sq_abs r, mul_self_le_mul_self (abs_nonneg r) hr]
  simpa using add_le_add h hr'

theorem recode_babai_threshold (m : ℕ) :
    (4 : ℝ)^m * ((m : ℝ)+9) ≤ ((2:ℝ)^(2*m+8)*((m:ℝ)+1))^2 := by
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hp : (2:ℝ)^m * 4 ≤ 2^(2*m+8) := by
    calc
      _ = (2:ℝ)^(m+2) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (2:ℝ)^m*((m:ℝ)+3) ≤ 2^(2*m+8)*((m:ℝ)+1) := by
    calc
      _ ≤ (2:ℝ)^m*(4*((m:ℝ)+1)) := by gcongr; linarith
      _ = ((2:ℝ)^m*4)*((m:ℝ)+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have hr : (4:ℝ)^m = ((2:ℝ)^m)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [hr]
  calc
    _ ≤ ((2:ℝ)^m)^2 * ((m:ℝ)+3)^2 := by gcongr; nlinarith
    _ = ((2:ℝ)^m*((m:ℝ)+3))^2 := by ring
    _ ≤ _ := by gcongr

/-- A graph-lattice answer satisfying the Babai comparison cannot fail
    the coordinate or residual guard if there is a signed subset witness. -/
theorem recode_babai_guard (c s : I → ℤ) {r e : ℝ}
    (hs : ∀ i, |s i| ≤ 1) (he : |e| ≤ 3)
    (near : recodeDistanceSq c r ≤ (4 : ℝ)^(Fintype.card I)*recodeDistanceSq s e) :
    let C := (2:ℝ)^(2*Fintype.card I+8)*((Fintype.card I:ℝ)+1)
    (∀ i, |(c i : ℝ)| ≤ C) ∧ |r| ≤ C := by
  dsimp only
  have hd := near.trans ((mul_le_mul_of_nonneg_left (recode_witness_distance s e hs he)
    (by positivity : (0:ℝ) ≤ 4^(Fintype.card I))).trans (recode_babai_threshold _))
  have sig := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (c i : ℝ))
  have hC : (0:ℝ) ≤ 2^(2*Fintype.card I+8)*((Fintype.card I:ℝ)+1) := by positivity
  unfold recodeDistanceSq at hd
  constructor
  · intro i
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => (c j : ℝ)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg r, sq_abs (c i : ℝ)]
  · nlinarith [sq_abs r]

/-- A chain of strict affine tests of norm an integer M at least two orders
    every next proxy above (M - 1) times the preceding one. -/
theorem recode_growth_obstruction {M : ℤ} (hM : 2 ≤ M) (f : ℕ → ℝ) {k : ℕ}
    (first : 1 < f 0) (step : ∀ i < k, ((M : ℝ)-1)*f i < f (i+1)) :
    ((M : ℝ)-1)^k < f k := by
  have h : 0 ≤ (M : ℝ)-1 := by exact_mod_cast (by omega : 0 ≤ M-1)
  induction k with
  | zero => simpa using first
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih fun i hi => step i (by omega)).le h).trans_lt
      (step k (by omega))

/-- Any proxy preserving all bounded affine tests inherits the exponential
    growth of a realizable chain of adjacent comparisons. -/
theorem recode_affine_growth {M : ℤ} (hM : 2 ≤ M) {k : ℕ} (v f : ℕ → ℝ)
    (first : 1 < v 0) (step : ∀ i < k, ((M : ℝ)-1)*v i < v (i+1))
    (type : ∀ a₀ : ℤ, ∀ a : Fin (k+1) → ℤ, |a₀| + recodeNorm a ≤ M →
      ((0 ≤ (a₀ : ℝ) + ∑ j, (a j : ℝ)*v j.val) ↔
       (0 ≤ (a₀ : ℝ) + ∑ j, (a j : ℝ)*f j.val))) : ((M : ℝ)-1)^k < f k := by
  have hcoef : 0 ≤ M-1 := by omega
  apply recode_growth_obstruction hM f
  · let z : Fin (k+1) := 0
    let a (j : Fin (k+1)) : ℤ := if j = z then -1 else 0
    have bud : |(1:ℤ)| + recodeNorm a ≤ M := by
      simpa [a, recodeNorm, apply_ite abs] using hM
    have ev (p : ℕ → ℝ) : (∑ j, (a j : ℝ)*p j.val) = -p 0 := by
      simp [a, z, ite_mul]
    have hn := (type 1 a bud).not
    simp only [Int.cast_one, ev, not_le] at hn
    have ht := hn.mp (by linarith)
    linarith
  · intro i hi
    let u : Fin (k+1) := ⟨i, by omega⟩
    let t : Fin (k+1) := ⟨i+1, by omega⟩
    let a (j : Fin (k+1)) : ℤ :=
      (if j = u then M-1 else 0) - (if j = t then 1 else 0)
    have bound : recodeNorm a ≤ M := by
      calc
        _ ≤ ∑ j : Fin (k+1), (|(if j = u then M-1 else 0)| + |(if j = t then (1:ℤ) else 0)|) :=
          Finset.sum_le_sum fun _ _ => abs_sub ..
        _ = M := by simp [Finset.sum_add_distrib, apply_ite abs, abs_of_nonneg hcoef]
    have ev (p : ℕ → ℝ) : (∑ j, (a j : ℝ)*p j.val) = ((M:ℝ)-1)*p i - p (i+1) := by
      simp [a, u, t, sub_mul, Finset.sum_sub_distrib, ite_mul]
    have hn := (type 0 a (by simpa using bound)).not
    simp only [Int.cast_zero, zero_add, ev, not_le] at hn
    have h := hn.mp (by linarith [step i hi]); linarith

/-- One rounding step preserves every bounded sign if it fixes small inner
    products and moves within B of one quarter of the old weights. -/
theorem recode_round_comparison {B L : ℤ} (hB : 0 ≤ B) (w v : I → ℤ)
    (close : ∀ i, |4*v i-w i| ≤ B)
    (protect : ∀ x, recodeNorm x ≤ L → |recodeDot x w| ≤ B*L →
      recodeDot x v = recodeDot x w) (x : I → ℤ) (hx : recodeNorm x ≤ L) :
    (0 ≤ recodeDot x w ↔ 0 ≤ recodeDot x v) := by
  by_cases hs : |recodeDot x w| ≤ B*L
  · rw [protect x hx hs]
  have e : |4*recodeDot x v - recodeDot x w| ≤ B*L := by
    have row : 4*recodeDot x v - recodeDot x w = ∑ i, x i*(4*v i-w i) := by
      simp only [recodeDot, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [row]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, B*|x i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (close i) (abs_nonneg _)
      _ = B*recodeNorm x := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hB
  rw [abs_le] at e
  by_cases hp : 0 ≤ recodeDot x w
  · rw [abs_of_nonneg hp] at hs
    omega
  · rw [abs_of_neg (lt_of_not_ge hp)] at hs
    omega

/-- Coordinates in the integral Euclidean lattice used by the protected rows. -/
def recodeEuclidean (u : I → ℤ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i => (u i : ℝ))

/-- The Gram determinant of any independent list of integral vectors is at
    least one, including lists shorter than the ambient dimension. -/
theorem recode_integer_gram [DecidableEq J] (u : J → I → ℤ)
    (ind : LinearIndependent ℝ (fun j => recodeEuclidean (u j))) :
    1 ≤ (Matrix.gram ℝ (fun j => recodeEuclidean (u j))).det := by
  let A : Matrix J J ℤ := fun i j => recodeDot (u j) (u i)
  have castA : Matrix.gram ℝ (fun j => recodeEuclidean (u j)) =
      A.map (fun a => (a : ℝ)) := by
    ext i j
    change inner ℝ (recodeEuclidean (u i)) (recodeEuclidean (u j)) =
      ((recodeDot (u j) (u i) : ℤ) : ℝ)
    simp [recodeEuclidean, EuclideanSpace.inner_toLp_toLp, recodeDot, dotProduct]
  have pos := (Matrix.posDef_gram_of_linearIndependent ind).det_pos
  rw [castA, ← Int.cast_det] at pos ⊢
  have : 0 < A.det := by exact_mod_cast pos
  exact_mod_cast (by omega : 1 ≤ A.det)

open InnerProductSpace
open scoped Matrix

/-- The last nonzero coefficient of an integer lattice vector forces its
    length to dominate the corresponding Gram-Schmidt length. -/
theorem recode_last_coefficient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : Fin n → E) (a : Fin n → ℤ) (j : Fin n) (last : a j ≠ 0)
    (later : ∀ i, j < i → a i = 0) :
    ‖gramSchmidt ℝ b j‖ ≤ ‖∑ i, (a i : ℝ) • b i‖ := by
  let g := gramSchmidt ℝ b
  let z := ∑ i, (a i : ℝ) • b i
  have diag : inner ℝ (g j) (b j) = ‖g j‖^2 := by
    rw [gramSchmidt_def'' ℝ b j]
    rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
    rw [add_eq_left]
    apply Finset.sum_eq_zero
    intro i hi
    rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hi).ne', mul_zero]
  have coord : inner ℝ (g j) z = (a j : ℝ)*‖g j‖^2 := by
    change inner ℝ (g j) (∑ i, (a i : ℝ) • b i) = _
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, diag]
    · intro i _ hij
      by_cases h : i < j
      · rw [real_inner_smul_right, gramSchmidt_inv_triangular ℝ b h, mul_zero]
      · simp [later i (lt_of_le_of_ne (le_of_not_gt h) hij.symm)]
    · simp
  have coeff : (1 : ℝ) ≤ |(a j : ℝ)| := by
    have : (1 : ℤ) ≤ |a j| := by have := abs_pos.mpr last; omega
    exact_mod_cast this
  have upper := abs_real_inner_le_norm (g j) z
  rw [coord, abs_mul, abs_of_nonneg (sq_nonneg ‖g j‖)] at upper
  have sq : ‖g j‖^2 ≤ ‖g j‖*‖z‖ := by
    have := mul_le_mul_of_nonneg_right coeff (sq_nonneg ‖g j‖)
    linarith
  change ‖g j‖ ≤ ‖z‖
  by_cases h : 0 < ‖g j‖
  · rw [pow_two] at sq
    exact le_of_mul_le_mul_left sq h
  · exact (le_of_not_gt h).trans (norm_nonneg _)

/-- A strict lower bound on every Gram-Schmidt length in a suffix forces
    the coefficients of every short lattice vector to vanish on that suffix. -/
theorem recode_short_prefix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : Fin n → E) (a : Fin n → ℤ) (cut : ℕ) {T : ℝ}
    (long : ∀ j : Fin n, cut ≤ j.val → T < ‖gramSchmidt ℝ b j‖)
    (short : ‖∑ i, (a i : ℝ) • b i‖ ≤ T) :
    ∀ j : Fin n, cut ≤ j.val → a j = 0 := by
  classical
  intro j hj
  by_contra hn
  let S := Finset.univ.filter fun i => a i ≠ 0
  have mem (i : Fin n) : i ∈ S ↔ a i ≠ 0 := by simp [S]
  have hne : S.Nonempty := ⟨j, (mem j).2 hn⟩
  let k := S.max' hne
  have hk : k ∈ S := Finset.max'_mem _ _
  have bound (i : Fin n) (hi : i ∈ S) : i ≤ k := Finset.le_max' _ _ hi
  have high : cut ≤ k.val := hj.trans (bound j ((mem j).2 hn))
  have zg : ∀ i, k < i → a i = 0 := by
    intro i hi
    by_contra ha
    exact hi.not_ge (bound i ((mem i).2 ha))
  exact (long k high).not_ge ((recode_last_coefficient b a k ((mem k).1 hk) zg).trans short)

/-- The product of the actual Gram-Schmidt residual lengths squared
    equals the Gram determinant for a rectangular family. -/
theorem recode_gram_schmidt_product {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (v : Fin n → E) :
    (Matrix.gram ℝ v).det = (∏ i, ‖gramSchmidt ℝ v i‖)^2 := by
  classical
  let g := gramSchmidt ℝ v
  let c (i j : Fin n) := inner ℝ (g j) (v i) / ‖g j‖ ^ 2
  let T : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (if j = i then 1 else 0) + (if j < i then c i j else 0)
  have rows (i : Fin n) : ∑ j, T i j • g j = v i := by
    calc
      _ = g i + ∑ j ∈ Finset.Iio i, c i j • g j := by
        simp only [T, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter,
          Finset.filter_gt_eq_Iio]
      _ = _ := (gramSchmidt_def'' ℝ v i).symm
  have tri : T.IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [T, h.ne', h.not_gt]
  have detT : T.det = 1 := by rw [Matrix.det_of_isLowerTriangular _ tri]; simp [T]
  have gram : Matrix.gram ℝ g = Matrix.diagonal (fun i => ‖g i‖^2) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h, g, gramSchmidt_orthogonal ℝ v h]
  have factor : Matrix.gram ℝ v = T * Matrix.gram ℝ g * T.transpose := by
    ext i j
    calc
      _ = inner ℝ (∑ k, T i k • g k) (∑ k, T j k • g k) := by rw [rows, rows]; rfl
      _ = star (T i) ⬝ᵥ (Matrix.gram ℝ g) *ᵥ (T j) := (Matrix.star_dotProduct_gram_mulVec g _ _).symm
      _ = _ := by rw [star_trivial, Matrix.dotProduct_mulVec]; rfl
  rw [factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, detT, one_mul, mul_one,
    gram, Matrix.det_diagonal, Finset.prod_pow]

/-- A local projected-length budget telescopes even when individual lengths
    are small. -/
theorem recode_weighted_growth (H γ : ℕ → ℝ) {G : ℝ} (hG : 0 ≤ G) {k : ℕ}
    (nonneg : ∀ i < k, 0 ≤ γ i) (step : ∀ i < k, H (i+1)*γ i ≤ G*H i) :
    H k*(∏ i ∈ Finset.range k, γ i) ≤ G^k*H 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ']
    have hk := ih (fun i hi => nonneg i (by omega)) (fun i hi => step i (by omega))
    have p : 0 ≤ ∏ i ∈ Finset.range k, γ i :=
      Finset.prod_nonneg fun i hi => nonneg i (by have := Finset.mem_range.mp hi; omega)
    calc
      _ = (H (k+1)*γ k)*(∏ i ∈ Finset.range k, γ i) := by ring
      _ ≤ (G*H k)*(∏ i ∈ Finset.range k, γ i) := mul_le_mul_of_nonneg_right (step k (by omega)) p
      _ = G*(H k*(∏ i ∈ Finset.range k, γ i)) := by ring
      _ ≤ G*(G^k*H 0) := mul_le_mul_of_nonneg_left hk hG
      _ = _ := by ring

/-- Independent integer rows and the local projection inequalities alone
    give the full H bound, with no lower bound on each individual residual. -/
theorem recode_gram_growth {k : ℕ} (u : Fin k → I → ℤ) (H γ : ℕ → ℝ) {G : ℝ}
    (ind : LinearIndependent ℝ (fun j => recodeEuclidean (u j)))
    (value : ∀ i : Fin k, γ i = ‖gramSchmidt ℝ (fun j => recodeEuclidean (u j)) i‖)
    (hG : 0 ≤ G) (hH : 0 ≤ H k) (step : ∀ i < k, H (i+1)*γ i ≤ G*H i) :
    H k ≤ G^k*H 0 := by
  have p : 1 ≤ (∏ i ∈ Finset.range k, γ i) := by
    have gram := recode_integer_gram u ind
    rw [← Fin.prod_univ_eq_prod_range]
    rw [recode_gram_schmidt_product] at gram
    simp only [value]
    have hp := Finset.prod_nonneg (s := Finset.univ) (fun i _ => norm_nonneg
      (gramSchmidt ℝ (fun j => recodeEuclidean (u j)) i))
    nlinarith
  calc
    H k ≤ H k*(∏ i ∈ Finset.range k, γ i) := by simpa using mul_le_mul_of_nonneg_left p hH
    _ ≤ _ := recode_weighted_growth H γ hG (fun i hi => by
      have z := value ⟨i,hi⟩
      change γ i = _ at z
      rw [z]
      exact norm_nonneg _) step

end
end LPBounds
