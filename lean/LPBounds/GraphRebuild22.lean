import Mathlib.Tactic

/-! Padding a rectangular integer graph lattice by one long vertical column.
NSV's square lattice reduction theorem supplies the reduced-vector bounds. -/

namespace LPBounds

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The separating integer linear form vanishes exactly on the real graph plane. -/
def graphRebuild22Normal (T : ℤ) (w : I → ℤ) : (ℤ × (I → ℤ)) →+ ℤ where
  toFun x := T*x.1 - ∑ i, w i*x.2 i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]; ring

/-- Integer coefficients `u` in the graph and `k` in the padding column. -/
def graphRebuild22Point (T P : ℤ) (w u : I → ℤ) (k : ℤ) : ℤ × (I → ℤ) :=
  (P*k + ∑ i, w i*u i, fun i => T*u i)

/-- The value of the separating form recovers the padding coefficient up to `P*T`. -/
theorem graphRebuild22_normal (T P : ℤ) (w u : I → ℤ) (k : ℤ) :
    graphRebuild22Normal T w (graphRebuild22Point T P w u k) = P*T*k := by
  change T*(P*k + ∑ i, w i*u i) - ∑ i, w i*(T*u i) = P*T*k
  have hs : ∑ i, w i*(T*u i) = T * ∑ i, w i*u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  ring

/-- The actual fixed NSV parameters put the GS slope below sqrt(2). -/
theorem graphRebuild22_slope {a : ℝ} (hroot : 6399*a^2 - 102*a - 10001 = 0) :
    a < 4/3 ∧ a^2 < 2 := by
  have halt : a < 4/3 := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 6399*(a+4/3) - 102 by linarith)
    nlinarith
  refine ⟨halt, ?_⟩
  nlinarith only [hroot, halt]

/-- With `L > T + sum |w|`, the integer cutoff `2^D L` separates the padding. -/
theorem graphRebuild22_padding (D : ℕ) {A L T : ℤ} (hA : A < L) (hL : 0 < L)
    (hT : 1 ≤ T) : A*(2^D*L) < (4^D*L^2)*T := by
  have hp : (2 : ℤ)^D ≤ 4^D := pow_le_pow_left₀ (by norm_num) (by norm_num) D
  calc
    _ < L*(2^D*L) := mul_lt_mul_of_pos_right hA (by positivity)
    _ = 2^D*L^2 := by ring
    _ ≤ 4^D*L^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ ≤ (4^D*L^2)*T := le_mul_of_one_le_right (by positivity) hT

/-- Every sufficiently short column of the padded lattice has zero padding coefficient. -/
theorem graphRebuild22_short (w u : I → ℤ) {T P k S : ℤ}
    (hT : 0 < T) (hP : 0 < P) (hgap : (T + ∑ i, |w i|)*S < P*T)
    (hhead : |(graphRebuild22Point T P w u k).1| ≤ S)
    (htail : ∀ i, |(graphRebuild22Point T P w u k).2 i| ≤ S) : k = 0 := by
  let x := graphRebuild22Point T P w u k
  have hs : |∑ i, w i*x.2 i| ≤ (∑ i, |w i|)*S := calc
    _ ≤ ∑ i, |w i*x.2 i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i| * S := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (htail i) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm
  have hb : |P*T*k| ≤ (T + ∑ i, |w i|)*S := calc
    _ = |T*x.1 - ∑ i, w i*x.2 i| := congrArg abs (graphRebuild22_normal T P w u k).symm
    _ ≤ |T*x.1| + |∑ i, w i*x.2 i| := by simpa using abs_sub_le (T*x.1) 0 (∑ i, w i*x.2 i)
    _ ≤ T*S + (∑ i, |w i|)*S := add_le_add (by
      rw [abs_mul, abs_of_pos hT]; exact mul_le_mul_of_nonneg_left hhead hT.le) hs
    _ = _ := by ring
  by_contra hk
  have hk' : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr hk; omega
  have hPT := mul_pos hP hT
  rw [abs_mul, abs_of_pos hPT] at hb
  nlinarith [mul_le_mul_of_nonneg_left hk' hPT.le]

/-- A generating prefix in the kernel and one final vector outside it generate
the entire integral kernel by the prefix alone, without a finite-index loss. -/
theorem graphRebuild22_prefix_generates {M : Type*} [AddCommGroup M]
    (f : M →+ ℤ) (b : J → M) (last x : M) (hprefix : ∀ j, f (b j) = 0)
    (hlast : f last ≠ 0) (hfull : ∃ (c : J → ℤ) (k : ℤ), x = (∑ j, c j • b j) + k • last) :
    f x = 0 ↔ ∃ c : J → ℤ, x = ∑ j, c j • b j := by
  have hsum (c : J → ℤ) : f (∑ j, c j • b j) = 0 := by simp [map_zsmul, hprefix]
  constructor
  · intro hx
    obtain ⟨c, k, hrep⟩ := hfull
    have hzero : k * f last = 0 := by simpa [hrep, hsum, map_zsmul] using hx
    have hk := (mul_eq_zero.mp hzero).resolve_right hlast
    exact ⟨c, by simpa [hk] using hrep⟩
  · rintro ⟨c, rfl⟩
    exact hsum c

/-- Applied to a square generating basis of the padded lattice, the short
columns generate every original graph point with integral coefficients. -/
theorem graphRebuild22_integral_prefix (w : I → ℤ) (a : J → I → ℤ) (k : J → ℤ)
    (last : ℤ × (I → ℤ)) {T P S : ℤ} (hT : 0 < T) (hP : 0 < P)
    (hgap : (T + ∑ i, |w i|)*S < P*T)
    (hhead : ∀ j, |(graphRebuild22Point T P w (a j) (k j)).1| ≤ S)
    (htail : ∀ j i, |(graphRebuild22Point T P w (a j) (k j)).2 i| ≤ S)
    (hlast : graphRebuild22Normal T w last ≠ 0)
    (hfull : ∀ u : I → ℤ, ∃ (c : J → ℤ) (z : ℤ),
      graphRebuild22Point T P w u 0 = (∑ j, c j • graphRebuild22Point T P w (a j) (k j)) + z • last)
    (u : I → ℤ) : ∃ c : J → ℤ,
      graphRebuild22Point T P w u 0 = ∑ j, c j • graphRebuild22Point T P w (a j) (k j) := by
  have inside (j : J) : graphRebuild22Normal T w (graphRebuild22Point T P w (a j) (k j)) = 0 := by
    rw [graphRebuild22_normal, graphRebuild22_short w (a j) hT hP hgap (hhead j) (htail j), mul_zero]
  exact (graphRebuild22_prefix_generates _ _ _ _ inside hlast (hfull u)).1
    (by rw [graphRebuild22_normal, mul_zero])

/-- The square reduction and old peeling exponents in the dimension parameter N. -/
theorem graphRebuild22_exponents :
    max (2*(5+1/8)+6) (2*(4+1/8)+6*(1+1/8)) = (65/4 : ℚ) ∧
    max (4+65/4) 18 = (81/4 : ℚ) ∧ 2 + 81/4 = (89/4 : ℚ) ∧ (81/4 : ℚ) < 23 := by
  norm_num

/-- On the integer scale `t ≈ N^(1/4)`, multiply the call and epoch budgets.
The factors outside the powers of `t` may include logarithms. -/
theorem graphRebuild22_costs {t calls lattice old epochs A B C E : ℕ} (ht : 1 ≤ t)
    (hc : calls ≤ A*t^16) (hl : lattice ≤ B*t^65) (ho : old ≤ C*t^72)
    (he : epochs ≤ E*t^8) : calls*lattice+old ≤ (A*B+C)*t^81 ∧
    epochs*(calls*lattice+old) ≤ E*(A*B+C)*t^89 := by
  have hp : t^72 ≤ t^81 := pow_le_pow_right₀ ht (by decide)
  have hone : calls*lattice+old ≤ (A*B+C)*t^81 := calc
    _ ≤ (A*t^16)*(B*t^65) + C*t^81 := Nat.add_le_add (Nat.mul_le_mul hc hl)
      (ho.trans (Nat.mul_le_mul_left _ hp))
    _ = _ := by ring
  refine ⟨hone, ?_⟩
  calc
    _ ≤ (E*t^8)*((A*B+C)*t^81) := Nat.mul_le_mul he hone
    _ = _ := by ring

end LPBounds
