import Mathlib.Tactic

/-! Phase-dependent masses in the price tree. The terms U and W denote
nonnegative contributions of the current class and all future classes. -/
namespace LPBounds

theorem reserve47_heavy (C P r a b U W B : ℝ)
    (hu : 0 ≤ U) (hw : 0 ≤ W) (hr : 0 ≤ r)
    (h : r * (a*U + b*W) ≤ C*P) (hB : B ≤ U+W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    r * (min a b * B) ≤ C*P := by
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hr
  apply le_trans (mul_le_mul_of_nonneg_left hB (le_min ha hb))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hu)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hw)

theorem reserve47_light (C D r t U W P Q : ℝ)
    (hp : U ≤ D*P) (hq : W ≤ C*Q)
    (ht : 0 < t) (hr : 0 ≤ Q) (h : C*t ≤ D*r) :
    U + t*W ≤ D*(P+r*Q) := by
  rw [mul_add]
  refine add_le_add hp ?_
  calc
    t*W ≤ t*(C*Q) := mul_le_mul_of_nonneg_left hq ht.le
    _ = C*t*Q := by ring
    _ ≤ D*r*Q := mul_le_mul_of_nonneg_right h hr
    _ = D*(r*Q) := by ring

theorem reserve47_balance (C D r t W Q : ℝ) (hW : W ≤ C*Q)
    (ht : 0 ≤ t) (hq : 0 ≤ Q) (h : C*t ≤ D*r) :
    t*W ≤ D*(r*Q) := by
  nlinarith [mul_le_mul_of_nonneg_left hW ht, mul_le_mul_of_nonneg_right h hq]

theorem reserve47_first (a r : ℝ) (ha : a < 1)
    (hr : 1-a ≤ r) : min (1/(1-a)) (1/r) = 1/r := by
  have ht : 0 < 1-a := by linarith
  exact min_eq_right (one_div_le_one_div_of_le ht hr)

theorem reserve47_chord (a b c d w : ℝ) (ha : 0 ≤ w) (hb : w ≤ 1) :
    (1-w)*min a c+w*min b d ≤ min ((1-w)*a+w*b) ((1-w)*c+w*d) := by
  have hw := sub_nonneg.mpr hb
  exact le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hw)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) ha))
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hw)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ha))

theorem reserve47_clip (C L q m v z : ℝ)
    (hq : 0 < q) (hv : 0 ≤ v) (h : m ≤ q*L*C) :
    min z (m*v) / q ≤ L*C*v := by
  rw [div_le_iff₀ hq]
  apply le_trans (min_le_right _ _)
  nlinarith [mul_le_mul_of_nonneg_right h hv]

theorem reserve47_cap (T x w : ℝ) (hw : 0 ≤ w) (hx : T ≤ x) :
    w * x - w * min T x = w * (x-T) ∧ 0 ≤ w*(x-T) := by
  rw [min_eq_left hx, mul_sub]
  exact ⟨rfl, sub_nonneg.mpr (mul_le_mul_of_nonneg_left hx hw)⟩

theorem reserve47_credit :
    (1 : ℚ) < (27687232546 / 10^9) / (28617968475 / 10^9) +
      1 / (30747677812 / 10^9) := by norm_num

theorem reserve47_clocks :
    let q : ℚ := 27687232546 / 10^9
    let slack : ℚ := 1 / 10^6
    let total := fun c : ℚ => max (89/4) (max (6+q+c+slack) (6+q+1+(c-1)+slack))
    6+q+1 = 34687232546/10^9 ∧
    total 7 = 40687233546/10^9 ∧ total 8 = 41687233546/10^9 ∧
    40786040188/10^9 - total 7 = 98806642/10^9 ∧
    41786040188/10^9 - total 8 = 98806642/10^9 := by
  norm_num [max_def]

private abbrev State47 := ℕ × ℕ × ℕ
private def scale47 : ℕ := 10^30

private def next47 (a b r : ℕ) (s : State47) (e : ℕ × ℕ) : State47 :=
  (2*s.1 + e.1, 2*s.2.1 + e.2,
    s.2.2 * s.2.2 * a^e.2 / (scale47 * b^e.2 * r^e.1))

private def good47 (a b r : ℕ) (s : State47) : Prop :=
  s.2.2 * (b^s.2.1 * r^s.1) ≤ scale47 * a^s.2.1

private theorem step47 (a b r : ℕ) (s : State47) (e : ℕ × ℕ)
    (h : good47 a b r s) : good47 a b r (next47 a b r s e) := by
  obtain ⟨k,l,m⟩ := s
  obtain ⟨i,j⟩ := e
  simp only [good47, next47] at *
  have h1 := Nat.div_mul_le_self (m*m*a^j) (scale47*b^j*r^i)
  have h2 := Nat.mul_le_mul h h
  have hs : 0 < scale47 := by decide
  apply le_of_mul_le_mul_left _ hs
  rw [pow_add b, pow_add r, pow_add a, pow_mul b, pow_mul r, pow_mul a]
  calc
    _ = (m*m*a^j / (scale47*b^j*r^i) * (scale47*b^j*r^i)) *
          ((b^l*r^k)*(b^l*r^k)) := by ring
    _ ≤ m*m*a^j * ((b^l*r^k)*(b^l*r^k)) := Nat.mul_le_mul_right _ h1
    _ = (m*(b^l*r^k)*(m*(b^l*r^k))) * a^j := by ring
    _ ≤ (scale47*a^l*(scale47*a^l))*a^j := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

private theorem finish47 (a b r k l : ℕ) (data : List (ℕ × ℕ))
    (ha : 0 < a)
    (h : let s := data.foldl (next47 a b r) (0,0,scale47)
         s.1 = k ∧ s.2.1 = l ∧ scale47 < s.2.2) :
    b^l*r^k < a^l := by
  have aux : ∀ (ds : List (ℕ × ℕ)) (u : State47), good47 a b r u →
      good47 a b r (ds.foldl (next47 a b r) u) := by
    intro ds
    induction ds with
    | nil => intro u hu; exact hu
    | cons e rest ih =>
      intro u hu
      exact ih _ (step47 a b r u e hu)
  have H := aux data (0,0,scale47) (by simp [good47])
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold good47 at H
  rw [h₁,h₂] at H
  by_contra! hn
  exact (not_lt.mpr ((Nat.mul_le_mul_left _ hn).trans H))
    (Nat.mul_lt_mul_of_pos_right h₃ (pow_pos ha l))

theorem reserve47_six :
    (2805024775242942372739212490837601 : ℕ)^28617968475 * 40835^1000000000 <
    (4064998477460000000000000000000000 : ℕ)^28617968475 := by
  exact finish47 _ _ _ _ _
    [(1,28),(1,29),(1,30),(0,0),(1,29),(1,30),
     (1,29),(0,1),(0,0),(1,28),(1,30),(0,0),
     (1,30),(0,0),(1,30),(1,29),(0,1),(0,0),
     (1,30),(0,0),(1,29),(0,1),(0,0),(0,1),
     (0,0),(0,1),(0,1),(0,0),(0,1),(0,1)] (by decide) (by decide +kernel)

theorem reserve47_five :
    (15154595674472909020339982615695263411947 : ℕ)^30747677812 * 16067^1000000000 <
    (20765053346913750000000000000000000000000 : ℕ)^30747677812 := by
  exact finish47 _ _ _ _ _
    [(1,30),(1,32),(1,31),(0,0),(1,31),(1,32),
     (1,30),(0,1),(0,1),(1,32),(1,31),(0,1),
     (1,32),(0,0),(1,30),(1,32),(0,1),(0,0),
     (1,30),(0,1),(1,32),(0,0),(0,0),(0,1),
     (0,1),(0,1),(0,0),(0,1),(0,0),(0,0)] (by decide) (by decide +kernel)

end LPBounds
