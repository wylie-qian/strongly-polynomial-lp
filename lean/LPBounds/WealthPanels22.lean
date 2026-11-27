import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! Wealth multipliers and lower history summaries on a fixed realized sequence
of prices, returns and feedback. Rows of nonnegative matrices represent the
ordinary child's transfers between its current and parked wealth accounts. -/

namespace LPBounds
noncomputable section
open scoped BigOperators

/-- On a fixed trace all accounts scale with the original investment. A unit
    investment therefore gives the multiplier for the actual funded child. -/
theorem panel22_unit_investment {I : Type*} [Fintype I]
    (a : ℕ → I → I → ℝ) (unit funded : ℕ → I → ℝ) (stake : ℝ)
    (hunit : ∀ t i, unit (t+1) i = ∑ j, a t i j * unit t j)
    (hfunded : ∀ t i, funded (t+1) i = ∑ j, a t i j * funded t j)
    (hinit : ∀ i, funded 0 i = stake * unit 0 i) (n : ℕ) :
    ∀ i, funded n i = stake * unit n i := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
    intro i
    rw [hfunded, hunit, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ih j]; ring

/-- With the learning rates used by the block schedules, two possible feedback
    multipliers differ by a factor at most two, including a common market fee. -/
theorem panel22_gain_ratio {η fee a b : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/8)
    (hf : 0 ≤ fee) (hf' : fee ≤ 1) (ha : a ≤ 1) (hb : -1 ≤ b) :
    0 < 1 + η*(b-fee) ∧ 1 + η*(a-fee) ≤ 2 * (1 + η*(b-fee)) := by
  have hlo : 1 - 2*η ≤ 1 + η*(b-fee) := by
    nlinarith [mul_nonneg hη (show 0 ≤ b-fee+2 by linarith)]
  have hhi : 1 + η*(a-fee) ≤ 1+η := by
    nlinarith [mul_nonneg hη (show 0 ≤ 1-a+fee by linarith)]
  constructor <;> linarith

/-- Rowwise coefficient distortion and preexisting account distortion multiply
    under a nonnegative settlement, including a parked-plus-returned sum. -/
theorem panel22_row_envelope {I : Type*} [Fintype I] (a b x y : I → ℝ)
    {h k : ℝ} (ha : ∀ i, 0 ≤ a i) (hy : ∀ i, 0 ≤ y i) (hk : 0 ≤ k)
    (hab : ∀ i, a i ≤ h * b i) (hxy : ∀ i, x i ≤ k * y i) :
    ∑ i, a i * x i ≤ (h*k) * ∑ i, b i * y i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    a i * x i ≤ a i * (k*y i) := mul_le_mul_of_nonneg_left (hxy i) (ha i)
    _ ≤ (h*b i) * (k*y i) := mul_le_mul_of_nonneg_right (hab i) (mul_nonneg hk (hy i))
    _ = _ := by ring

/-- Number of realized events with different gain tests for the two experts. -/
def panel22MismatchCount (different : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => panel22MismatchCount different t + if different t then 1 else 0

private theorem panel22_count_filter (different : ℕ → Bool) (n : ℕ) :
    panel22MismatchCount different n =
      ((Finset.range n).filter fun t => different t = true).card := by
  induction n with
  | zero => simp [panel22MismatchCount]
  | succ n ih =>
    cases h : different n <;>
      simp [panel22MismatchCount, ih, Finset.range_add_one, Finset.filter_insert, h]

/-- If equal gain tests can fail only at cuts lying between the two experts,
    each direction can pay for all such events in its bucket, with repetitions
    counted. -/
theorem panel22_directional_test_count {D : Type*} (dirs : Finset D) (n : ℕ)
    (different : ℕ → Bool) (crossed : D → Finset ℕ)
    (h : ∀ t < n, different t = true → ∃ j ∈ dirs, t ∈ crossed j) :
    panel22MismatchCount different n ≤ ∑ j ∈ dirs, (crossed j).card := by
  classical
  rw [panel22_count_filter]
  apply (Finset.card_le_card (t := dirs.biUnion crossed) ?_).trans Finset.card_biUnion_le
  intro t ht
  obtain ⟨hr, hd⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_biUnion.mpr (h t (Finset.mem_range.mp hr) hd)

/-- An arbitrary number of transfers at equal coefficients has no effect on
    the comparison. Only marked times enter the exponent. -/
theorem panel22_trace_envelope {I : Type*} [Fintype I]
    (a b : ℕ → I → I → ℝ) (x y : ℕ → I → ℝ) (different : ℕ → Bool)
    {c : ℝ} (hc : 0 ≤ c) (ha : ∀ t i j, 0 ≤ a t i j) (hb : ∀ t i j, 0 ≤ b t i j)
    (hab : ∀ t i j, a t i j ≤ (if different t then c else 1) * b t i j)
    (hx : ∀ t i, x (t+1) i = ∑ j, a t i j * x t j)
    (hy : ∀ t i, y (t+1) i = ∑ j, b t i j * y t j)
    (hinit : ∀ i, x 0 i ≤ y 0 i) (h0 : ∀ i, 0 ≤ y 0 i) (n : ℕ) :
    ∀ i, x n i ≤ c^(panel22MismatchCount different n) * y n i := by
  have hn (t : ℕ) : ∀ i, 0 ≤ y t i := by
    induction t with
    | zero => exact h0
    | succ t ih =>
      intro i
      rw [hy]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hb t i j) (ih j)
  induction n with
  | zero => simpa [panel22MismatchCount] using hinit
  | succ t ih =>
    intro i
    rw [hx, hy]
    have h := panel22_row_envelope (a t i) (b t i) (x t) (y t)
      (ha t i) (hn t) (pow_nonneg hc _) (hab t i) ih
    cases hd : different t <;>
      simpa [panel22MismatchCount, hd, pow_succ, mul_comm] using h

/-- A uniform relative rounding allowance can be charged at every physical
    step, separately from the factor charged only for differing gain tests. -/
theorem panel22_rounded_trace {I : Type*} [Fintype I]
    (a b : ℕ → I → I → ℝ) (x y : ℕ → I → ℝ) (different : ℕ → Bool)
    {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (ha : ∀ t i j, 0 ≤ a t i j) (hb : ∀ t i j, 0 ≤ b t i j)
    (hab : ∀ t i j, a t i j ≤ (if different t then c else 1) * (ρ*b t i j))
    (hx : ∀ t i, x (t+1) i = ∑ j, a t i j*x t j)
    (hy : ∀ t i, y (t+1) i = ∑ j, b t i j*y t j)
    (hinit : ∀ i, x 0 i ≤ y 0 i) (h0 : ∀ i, 0 ≤ y 0 i) (n : ℕ) :
    ∀ i, x n i ≤ c^(panel22MismatchCount different n) * (ρ^n*y n i) := by
  have hry (t : ℕ) (i : I) :
      ρ^(t+1)*y (t+1) i = ∑ j, (ρ*b t i j) * (ρ^t*y t j) := by
    rw [hy, Finset.mul_sum, pow_succ]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact panel22_trace_envelope a (fun t i j => ρ*b t i j) x (fun t i => ρ^t*y t i)
    different hc ha (fun t i j => mul_nonneg hρ (hb t i j)) hab hx hry
    (by simpa using hinit) (by simpa using h0) n

/-- Applying the trace envelope in both directions gives additive oscillation
    of the log return on a pair differing on at most `m` realized tests. -/
theorem panel22_log_oscillation {x y c : ℝ} {m : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hxy : x ≤ c^m*y) (hyx : y ≤ c^m*x) :
    |Real.log x - Real.log y| ≤ (m : ℝ)*Real.log c := by
  have h₁ := Real.log_le_log hx hxy
  have h₂ := Real.log_le_log hy hyx
  rw [Real.log_mul (pow_pos hc _).ne' hy.ne', Real.log_pow] at h₁
  rw [Real.log_mul (pow_pos hc _).ne' hx.ne', Real.log_pow] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The logarithmic variation of a whole panel uses the sum of the physical
    mismatch counts over its complete root probes. -/
theorem panel22_panel_oscillation {T : Type*} (s : Finset T) (x y : T → ℝ)
    (m : T → ℕ) {c : ℝ} (hc : 0 < c) (hx : ∀ t ∈ s, 0 < x t)
    (hy : ∀ t ∈ s, 0 < y t) (hxy : ∀ t ∈ s, x t ≤ c^(m t)*y t)
    (hyx : ∀ t ∈ s, y t ≤ c^(m t)*x t) :
    |(∑ t ∈ s, Real.log (x t)) - ∑ t ∈ s, Real.log (y t)| ≤
      (∑ t ∈ s, (m t : ℝ)) * Real.log c := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht =>
    panel22_log_oscillation (hx t ht) (hy t ht) hc (hxy t ht) (hyx t ht))

/-- Minimum over a new cell of the sum of two stored log panels. The cell
    can cross any number of old cells. -/
def panel22CellMin {E : Type*} (cell : Finset E) (hn : cell.Nonempty)
    (left right : E → ℝ) : ℝ := cell.inf' hn fun y => left y + right y

/-- A merge can only discard wealth at the supplied expert. -/
theorem panel22_merge_decreases {E : Type*} (cell : Finset E) {x : E}
    (hx : x ∈ cell) (left right : E → ℝ) :
    panel22CellMin cell ⟨x, hx⟩ left right ≤ left x + right x := by
  exact Finset.inf'_le (fun y => left y + right y) hx

/-- The oscillation is measured on the exact sum. Thus one merge adds only
    one cell oscillation to the sum of its two incoming error budgets. -/
theorem panel22_merge_error {E : Type*} (cell : Finset E) {x : E} (hx : x ∈ cell)
    (l r lhat rhat : E → ℝ) {el er δ : ℝ}
    (hl : ∀ y ∈ cell, l y - el ≤ lhat y ∧ lhat y ≤ l y)
    (hr : ∀ y ∈ cell, r y - er ≤ rhat y ∧ rhat y ≤ r y)
    (hosc : ∀ y ∈ cell, l x + r x ≤ l y + r y + δ) :
    l x + r x - (el + er + δ) ≤ panel22CellMin cell ⟨x,hx⟩ lhat rhat ∧
    panel22CellMin cell ⟨x,hx⟩ lhat rhat ≤ l x + r x := by
  constructor
  · apply Finset.le_inf'
    intro y hy
    have h₁ := (hl y hy).1
    have h₂ := (hr y hy).1
    linarith [hosc y hy]
  · exact (panel22_merge_decreases cell hx lhat rhat).trans
      (add_le_add (hl x hx).2 (hr x hx).2)

/-- Leaves are the measured unit returns of complete root probes. Each merge
    stores a possibly different finite cell around every expert. -/
inductive WealthPanel22 (E : Type*) where
  | probe (logReturn : E → ℝ)
  | merge (left right : WealthPanel22 E) (cell : E → Finset E)
      (covers : ∀ x, x ∈ cell x)

namespace WealthPanel22

def probes {E : Type*} : WealthPanel22 E → ℕ
  | .probe _ => 1
  | .merge l r _ _ => l.probes + r.probes

def height {E : Type*} : WealthPanel22 E → ℕ
  | .probe _ => 0
  | .merge l r _ _ => max l.height r.height + 1

/-- Binary carries combine only panels of equal height. -/
def balanced {E : Type*} : WealthPanel22 E → Prop
  | .probe _ => True
  | .merge l r _ _ => l.balanced ∧ r.balanced ∧ l.height = r.height

def trueLog {E : Type*} : WealthPanel22 E → E → ℝ
  | .probe f => f
  | .merge l r _ _ => fun x => l.trueLog x + r.trueLog x

def storedLog {E : Type*} : WealthPanel22 E → E → ℝ
  | .probe f => f
  | .merge l r cell covers => fun x =>
      panel22CellMin (cell x) ⟨x,covers x⟩ l.storedLog r.storedLog

/-- One downward rounding operation at each stored leaf or merged minimum.
    The argument acts on log wealth and can be induced by rounding a positive
    multiplier to a fixed-length binary mantissa. -/
def roundedLog {E : Type*} (round : ℝ → ℝ) : WealthPanel22 E → E → ℝ
  | .probe f => fun x => round (f x)
  | .merge l r cell covers => fun x => round (panel22CellMin (cell x) ⟨x,covers x⟩
      (l.roundedLog round) (r.roundedLog round))

/-- The bucketing allowance is proportional to completed root probes in each
    panel. Every cell may use the entire allowance. -/
def oscillationBound {E : Type*} (ε : ℝ) : WealthPanel22 E → Prop
  | .probe _ => True
  | .merge l r cell _ => l.oscillationBound ε ∧ r.oscillationBound ε ∧
      ∀ x y, y ∈ cell x →
        l.trueLog x + r.trueLog x ≤
          l.trueLog y + r.trueLog y + ε * ((l.probes : ℝ) + r.probes)

end WealthPanel22

/-- A balanced panel of height `h` comprises exactly `2^h` complete probes. -/
theorem panel22_balanced_size {E : Type*} (p : WealthPanel22 E) (h : p.balanced) :
    2^p.height = p.probes := by
  induction p with
  | probe f => simp [WealthPanel22.height, WealthPanel22.probes]
  | merge l r cell covers ihl ihr =>
    obtain ⟨hl, hr, he⟩ := h
    simp only [WealthPanel22.height, WealthPanel22.probes, he, max_self, pow_succ,
      ← ihl hl, ← ihr hr]
    omega

/-- For any merge tree the log deficit is at most the number of probes times
    its height times the allowance per probe and level. -/
theorem panel22_tree_error {E : Type*} (p : WealthPanel22 E) {ε : ℝ}
    (hε : 0 ≤ ε) (h : p.oscillationBound ε) (x : E) :
    p.trueLog x - ε * p.probes * p.height ≤ p.storedLog x ∧
    p.storedLog x ≤ p.trueLog x := by
  induction p generalizing x with
  | probe f => simp [WealthPanel22.trueLog, WealthPanel22.storedLog, WealthPanel22.height]
  | merge l r cell covers ihl ihr =>
    obtain ⟨hl, hr, hosc⟩ := h
    have hm := panel22_merge_error (cell x) (covers x) l.trueLog r.trueLog
      l.storedLog r.storedLog (fun y _ => ihl hl y) (fun y _ => ihr hr y)
      (fun y hy => hosc x y hy)
    have hleft : (l.height : ℝ) ≤ (max l.height r.height : ℕ) := by
      exact_mod_cast le_max_left l.height r.height
    have hright : (r.height : ℝ) ≤ (max l.height r.height : ℕ) := by
      exact_mod_cast le_max_right l.height r.height
    have h₁ := mul_le_mul_of_nonneg_left hleft (mul_nonneg hε (Nat.cast_nonneg l.probes))
    have h₂ := mul_le_mul_of_nonneg_left hright (mul_nonneg hε (Nat.cast_nonneg r.probes))
    change l.trueLog x + r.trueLog x -
      ε * ((l.probes + r.probes : ℕ) : ℝ) * ((max l.height r.height + 1 : ℕ) : ℝ) ≤
        panel22CellMin (cell x) ⟨x, covers x⟩ l.storedLog r.storedLog ∧ _
    push_cast at h₁ h₂ ⊢
    exact ⟨(by linarith only [hm.1, h₁, h₂] : _), hm.2⟩

/-- At every nonempty binary-counter history, all live panels together lose
    at most `ε * total * log₂ total` in log wealth for any particular expert.
    This bounds every prefix, including histories with partially filled levels. -/
theorem panel22_forest_error {E J : Type*} (s : Finset J) (p : J → WealthPanel22 E)
    (x : E) {ε : ℝ} (hε : 0 ≤ ε) {total : ℕ} (h0 : total ≠ 0)
    (ht : ∑ j ∈ s, (p j).probes = total) (hb : ∀ j ∈ s, (p j).balanced)
    (ho : ∀ j ∈ s, (p j).oscillationBound ε) :
    (∑ j ∈ s, (p j).trueLog x) - ε * total * total.log2 ≤
      ∑ j ∈ s, (p j).storedLog x ∧
      (∑ j ∈ s, (p j).storedLog x) ≤ ∑ j ∈ s, (p j).trueLog x := by
  have bounds (j : J) (hj : j ∈ s) := panel22_tree_error (p j) hε (ho j hj) x
  have height (j : J) (hj : j ∈ s) : (p j).height ≤ total.log2 := by
    apply (Nat.le_log2 h0).mpr
    rw [panel22_balanced_size _ (hb j hj), ← ht]
    exact Finset.single_le_sum (f := fun j => (p j).probes) (fun _ _ => Nat.zero_le _) hj
  constructor
  · have heach (j : J) (hj : j ∈ s) :
        (p j).trueLog x - ε * (p j).probes * total.log2 ≤ (p j).storedLog x := by
      have hh : ((p j).height : ℝ) ≤ total.log2 := by exact_mod_cast height j hj
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hh
        (mul_nonneg hε (Nat.cast_nonneg _))) _).trans (bounds j hj).1
    have he := Finset.sum_le_sum heach
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at he
    have hcast : (∑ j ∈ s, ((p j).probes : ℝ)) = total := by exact_mod_cast ht
    simpa only [hcast] using he
  · exact Finset.sum_le_sum fun j hj => (bounds j hj).2

/-- Each of the `2t−1` nodes of a panel with `t` probes can spend one
    mantissa error. Different minimizing experts in the two tables pose no
    problem since the comparison holds pointwise on every contributing cell. -/
theorem panel22_rounding_error {E : Type*} (p : WealthPanel22 E) (round : ℝ → ℝ)
    {δ : ℝ} (hr : ∀ v, v-δ ≤ round v ∧ round v ≤ v) (x : E) :
    p.storedLog x - δ*(2*(p.probes:ℝ)-1) ≤ p.roundedLog round x ∧
    p.roundedLog round x ≤ p.storedLog x := by
  induction p generalizing x with
  | probe f =>
    simpa [WealthPanel22.probes, WealthPanel22.storedLog, WealthPanel22.roundedLog,
      show (2:ℝ)-1 = 1 by norm_num] using hr (f x)
  | merge l r cell covers ihl ihr =>
    let raw := panel22CellMin (cell x) ⟨x,covers x⟩ l.storedLog r.storedLog
    let low := panel22CellMin (cell x) ⟨x,covers x⟩ (l.roundedLog round) (r.roundedLog round)
    have h₁ : raw - (δ*(2*l.probes-1) + δ*(2*r.probes-1)) ≤ low := by
      apply Finset.le_inf'
      intro y hy
      have hraw : raw ≤ l.storedLog y + r.storedLog y :=
        Finset.inf'_le (fun e => l.storedLog e + r.storedLog e) hy
      linarith only [hraw, (ihl y).1, (ihr y).1]
    have h₂ : low ≤ raw := by
      apply Finset.le_inf'
      intro y hy
      have hlow : low ≤ l.roundedLog round y + r.roundedLog round y :=
        Finset.inf'_le (fun e => l.roundedLog round e + r.roundedLog round e) hy
      exact hlow.trans (add_le_add (ihl y).2 (ihr y).2)
    change raw - δ * (2*((l.probes+r.probes : ℕ):ℝ) - 1) ≤ round low ∧ round low ≤ raw
    push_cast
    exact ⟨by linarith only [h₁, (hr low).1], (hr low).2.trans h₂⟩

/-- For binary panels, downward mantissa rounding adds at most twice the
    per-node allowance per probe to the spatial coarsening budget. -/
theorem panel22_forest_rounded_error {E J : Type*} (s : Finset J) (p : J → WealthPanel22 E)
    (x : E) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {total : ℕ} (h0 : total ≠ 0)
    (ht : ∑ j ∈ s, (p j).probes = total) (hb : ∀ j ∈ s, (p j).balanced)
    (ho : ∀ j ∈ s, (p j).oscillationBound ε)
    (round : ℝ → ℝ) (hr : ∀ v, v-δ ≤ round v ∧ round v ≤ v) :
    (∑ j ∈ s, (p j).trueLog x) - ε*total*total.log2 - 2*δ*total ≤
      ∑ j ∈ s, (p j).roundedLog round x ∧
      (∑ j ∈ s, (p j).roundedLog round x) ≤ ∑ j ∈ s, (p j).trueLog x := by
  have hf := panel22_forest_error s p x hε h0 ht hb ho
  have each (j : J) := panel22_rounding_error (p j) round hr x
  have hsingle (j : J) (_ : j ∈ s) :
      (p j).storedLog x - (2*δ)*(p j).probes ≤ (p j).roundedLog round x := by
    linarith only [(each j).1, hδ]
  have hs := Finset.sum_le_sum hsingle
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hcast : (∑ j ∈ s, ((p j).probes:ℝ)) = total := by exact_mod_cast ht
  rw [hcast] at hs
  exact ⟨(sub_le_sub_right hf.1 _).trans hs,
    (Finset.sum_le_sum fun j _ => (each j).2).trans hf.2⟩

/-- The terminal bonus used in the recursive payment loses at most the same
    log budget as raw wealth, even for an expert with a large child return. -/
theorem panel22_bonus_budget {κ err raw stored : ℝ} (hκ : 0 ≤ κ) (he : 0 ≤ err)
    (hr : 0 < raw) (hs : 0 < stored) (hd : Real.log raw - err ≤ Real.log stored) :
    Real.log (1+κ*raw) - err ≤ Real.log (1+κ*stored) := by
  have scale := Real.exp_le_exp.mpr (show Real.log raw ≤ err + Real.log stored by linarith)
  rw [Real.exp_log hr, Real.exp_add, Real.exp_log hs] at scale
  have hcap : 1+κ*raw ≤ Real.exp err * (1+κ*stored) := by
    nlinarith only [mul_le_mul_of_nonneg_left scale hκ, Real.one_le_exp he]
  have hlog := Real.log_le_log (by positivity : 0 < 1+κ*raw) hcap
  rw [Real.log_mul (Real.exp_pos err).ne' (by positivity), Real.log_exp] at hlog
  linarith

/-- Paying a pointwise log deficit against the analysis distribution loses at
    most its total mass times the common deficit. -/
theorem panel22_weighted_budget {E : Type*} (s : Finset E) (π trueLog storedLog : E → ℝ)
    {err M : ℝ} (he : 0 ≤ err) (hπ : ∀ x ∈ s, 0 ≤ π x) (hM : ∑ x ∈ s, π x ≤ M)
    (h : ∀ x ∈ s, trueLog x - err ≤ storedLog x) :
    (∑ x ∈ s, π x * trueLog x) - M*err ≤ ∑ x ∈ s, π x * storedLog x := by
  calc
    _ ≤ (∑ x ∈ s, π x * trueLog x) - (∑ x ∈ s, π x)*err :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hM he) _
    _ = ∑ x ∈ s, π x * (trueLog x - err) := by
      simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hπ x hx)

end
end LPBounds
