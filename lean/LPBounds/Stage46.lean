import Mathlib.Tactic

/-! Pair elimination in a homogeneous skew system. -/
namespace LPBounds

variable {ι : Type} [Fintype ι]

theorem skew46_cross (a b p q : ι → ℝ)
    (h : (∑ i, a i * q i) = ∑ i, p i * b i) :
    (∑ i, (a i * (-q i) + b i * p i)) = 0 := by
  simp only [Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, h]
  simp [mul_comm]

theorem skew46_pair (a b p q : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : (∑ i, (a i * q i + b i * p i)) = 0) (j : ι) (hj : 0 < a j) :
    q j = 0 := by
  have t := Finset.single_le_sum
    (fun i (_ : i ∈ Finset.univ) => add_nonneg (mul_nonneg (ha i) (hq i))
      (mul_nonneg (hb i) (hp i))) (Finset.mem_univ j)
  by_contra hn
  have e := mul_pos hj (lt_of_le_of_ne (hq j) (Ne.symm hn))
  linarith [mul_nonneg (hb j) (hp j)]

theorem skew46_join (u v d M : ℝ) (hu : d ≤ u) (hd : 0 < d)
    (hv : -M ≤ v) (hM : 0 ≤ M) : 0 < (1 + M / d) * u + v := by
  have h := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1 + M / d)
  rw [add_mul, div_mul_cancel₀ _ hd.ne'] at h
  linarith

theorem skew46_projection (s u : ℝ) (hu : u ≠ 0)
    (h : s + u^2 = 1) (ht : s = 1) : False := by
  nlinarith [sq_pos_of_ne_zero hu]

theorem skew46_graph (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a = -b) :
    a = 0 ∧ b = 0 := by constructor <;> linarith

theorem skew46_gap (c b r : ℝ) (hr : 0 < r) (hb : 0 ≤ b)
    (h : r = -c-b) : c < 0 := by linarith

theorem skew46_chart (c b t : ℝ) (ht : 0 < t) (h : -c-b = 0) :
    c / t = -(b / t) ∧ 0 < 1 / t := by
  rw [show c = -b by linarith, neg_div]
  exact ⟨rfl, by positivity⟩

theorem skew46_minor (m k r l : ℕ) (hm : m = 2*k+2*r) (hl : l ≤ k)
    : m/2 - l - (k-l) = r := by omega

theorem skew46_rank_one (d a c u i j : ℝ) (h : d ≠ 0) (h' : d+a*c ≠ 0) :
    ((d+a*c)*u-a*i*j)/d/(d+a*c) = u/d - a*(i/d)*(j/d)/(1+a*(c/d)) := by
  have e : 1+a*(c/d) ≠ 0 := by
    rw [show 1+a*(c/d) = (d+a*c)/d by field_simp]
    exact div_ne_zero h' h
  field_simp

theorem skew46_tail (lead tail h bound : ℝ) (hl : 1 ≤ |lead|)
    (ht : |tail| ≤ bound) (hh : 0 ≤ h) (hb : h*bound < 1) :
    0 < lead * (lead+h*tail) := by
  have small : |h*tail| < 1 := by
    rw [abs_mul, abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left ht hh).trans_lt hb
  rw [abs_lt] at small
  rcases le_total 0 lead with ha|ha
  · rw [abs_of_nonneg ha] at hl
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_nonpos ha] at hl
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem skew46_budget (n cells : ℕ) (hn : 1 ≤ n) (hc : cells ≤ n^27) :
    n^4 + cells*n^2 ≤ 2*n^29 := by
  have h : n^4 ≤ n^29 := Nat.pow_le_pow_right hn (by decide)
  have t := Nat.mul_le_mul_right (n^2) hc
  rw [← pow_add] at t
  change cells*n^2 ≤ n^29 at t
  omega

end LPBounds
