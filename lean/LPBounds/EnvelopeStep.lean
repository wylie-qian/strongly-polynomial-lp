import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! A bounded integer search for the two one-sign classes of LP witnesses.
Prices below are doubled, so that every comparison uses integers. -/
namespace LPBounds

open scoped BigOperators

variable {ι : Type*}

/-- Zero denotes a coordinate excluded from that side's support. -/
def envelopeDoubledPrice (R : ℕ) (U V : ι → ℕ) (i : ι) : ℤ :=
  if U i = 0 then -4 * (R : ℤ)
  else if V i = 0 then 4 * (R : ℤ)
  else (U i : ℤ) - (V i : ℤ)

/-- The two possible signs are used separately. For the negative side take
the negated doubled price and the predicate saying that the label is negative. -/
def envelopeCorrectAtMax (S : Finset ι) (a : ι → ℕ) (q : ι → ℤ)
    (labelMatches : ι → Prop) : Prop :=
  ∀ i ∈ S, (∀ k ∈ S, 2 * (a k : ℤ) - q k ≤ 2 * (a i : ℤ) - q i) →
    labelMatches i

def envelopeLower [DecidableEq ι] (U : ι → ℕ) (j i : ι) : ℕ :=
  if i = j then U i - 1 else U i

/-- At a common coordinate both capped surpluses equal the same integer. -/
theorem envelope_common_price (R : ℕ) (U V : ι → ℕ) {j : ι}
    (hu : 0 < U j) (hv : 0 < V j) :
    2 * (U j : ℤ) - envelopeDoubledPrice R U V j = (U j : ℤ) + V j ∧
    2 * (V j : ℤ) + envelopeDoubledPrice R U V j = (U j : ℤ) + V j := by
  simp only [envelopeDoubledPrice, Nat.ne_of_gt hu, Nat.ne_of_gt hv, ite_false]
  omega

theorem envelope_positive_ceiling (R : ℕ) (U V : ι → ℕ) {i j : ι}
    (hub : ∀ k, U k ≤ R)
    (hmax : ∀ k, 0 < U k → 0 < V k → U k + V k ≤ U j + V j)
    (hi : 0 < U i) :
    2 * (U i : ℤ) - envelopeDoubledPrice R U V i ≤ (U j : ℤ) + V j := by
  unfold envelopeDoubledPrice
  by_cases hv : V i = 0
  · simp only [Nat.ne_of_gt hi, hv, ite_false, ite_true]
    have := hub i
    omega
  · simp only [Nat.ne_of_gt hi, hv, ite_false]
    have := hmax i hi (Nat.pos_of_ne_zero hv)
    omega

theorem envelope_negative_ceiling (R : ℕ) (U V : ι → ℕ) {i j : ι}
    (hvb : ∀ k, V k ≤ R)
    (hmax : ∀ k, 0 < U k → 0 < V k → U k + V k ≤ U j + V j)
    (hi : 0 < V i) :
    2 * (V i : ℤ) + envelopeDoubledPrice R U V i ≤ (U j : ℤ) + V j := by
  unfold envelopeDoubledPrice
  by_cases hu : U i = 0
  · simp only [hu, ite_true]
    have := hvb i
    omega
  · simp only [hu, Nat.ne_of_gt hi, ite_false]
    have := hmax i (Nat.pos_of_ne_zero hu) hi
    omega

/-- If a witness attained the cap at j, the upper bounds on every other
supported surplus would force the observed label there to match its sign. -/
theorem envelope_lower_safe [DecidableEq ι] (S : Finset ι) (a U : ι → ℕ)
    (q : ι → ℤ) (labelMatches : ι → Prop) (j : ι)
    (ha : ∀ i ∈ S, a i ≤ U i)
    (hceil : ∀ i ∈ S, 2 * (U i : ℤ) - q i ≤ 2 * (U j : ℤ) - q j)
    (hz : envelopeCorrectAtMax S a q labelMatches) (hj : ¬ labelMatches j) :
    ∀ i ∈ S, a i ≤ envelopeLower U j i := by
  intro i hi
  by_cases hij : i = j
  · subst i
    have hne : a j ≠ U j := by
      intro heq
      apply hj
      apply hz j hi
      intro k hk
      have h1 := ha k hk
      have h2 := hceil k hk
      rw [heq]
      omega
    simp only [envelopeLower, ite_true]
    have := ha j hi
    omega
  · simpa only [envelopeLower, hij, ite_false] using ha i hi

/-- The positive cap update preserves every positive witness consistent with
the current response, including witnesses whose support omits j. -/
theorem envelope_positive_step [DecidableEq ι] (R : ℕ) (U V a : ι → ℕ)
    (S : Finset ι) (labelPos : ι → Prop) {j : ι}
    (hub : ∀ i, U i ≤ R) (hu : 0 < U j) (hv : 0 < V j)
    (hmax : ∀ k, 0 < U k → 0 < V k → U k + V k ≤ U j + V j)
    (hpos : ∀ i ∈ S, 0 < a i) (ha : ∀ i ∈ S, a i ≤ U i)
    (hz : envelopeCorrectAtMax S a (envelopeDoubledPrice R U V) labelPos)
    (hj : ¬ labelPos j) : ∀ i ∈ S, a i ≤ envelopeLower U j i := by
  apply envelope_lower_safe S a U _ labelPos j ha _ hz hj
  intro i hi
  rw [(envelope_common_price R U V hu hv).1]
  exact envelope_positive_ceiling R U V hub hmax (lt_of_lt_of_le (hpos i hi) (ha i hi))

theorem envelope_negative_step [DecidableEq ι] (R : ℕ) (U V a : ι → ℕ)
    (S : Finset ι) (labelNeg : ι → Prop) {j : ι}
    (hvb : ∀ i, V i ≤ R) (hu : 0 < U j) (hv : 0 < V j)
    (hmax : ∀ k, 0 < U k → 0 < V k → U k + V k ≤ U j + V j)
    (hpos : ∀ i ∈ S, 0 < a i) (ha : ∀ i ∈ S, a i ≤ V i)
    (hz : envelopeCorrectAtMax S a (fun i => -envelopeDoubledPrice R U V i) labelNeg)
    (hj : ¬ labelNeg j) : ∀ i ∈ S, a i ≤ envelopeLower V j i := by
  apply envelope_lower_safe S a V _ labelNeg j ha _ hz hj
  intro i hi
  simp only [sub_neg_eq_add]
  rw [(envelope_common_price R U V hu hv).2]
  exact envelope_negative_ceiling R U V hvb hmax (lt_of_lt_of_le (hpos i hi) (ha i hi))

theorem envelope_lower_mass [Fintype ι] [DecidableEq ι] (U : ι → ℕ) (j : ι)
    (hj : 0 < U j) :
    (∑ i, envelopeLower U j i) + 1 = ∑ i, U i := by
  have hmem : j ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have he : ∑ i ∈ Finset.univ.erase j, envelopeLower U j i =
      ∑ i ∈ Finset.univ.erase j, U i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [envelopeLower, (Finset.mem_erase.mp hi).1]
  have h1 := Finset.sum_erase_add _ (envelopeLower U j) hmem
  have h2 := Finset.sum_erase_add _ U hmem
  have hjj : envelopeLower U j j = U j - 1 := by simp [envelopeLower]
  rw [he, hjj] at h1
  omega

theorem envelope_initial_mass [Fintype ι] (R : ℕ) :
    (∑ _i : ι, R) + (∑ _i : ι, R) = 2 * Fintype.card ι * R := by
  simp
  ring

/-- A finite scan can choose the next ambiguous coordinate of largest total cap. -/
theorem envelope_exists_pivot [Fintype ι] (U V : ι → ℕ)
    (h : ∃ i, 0 < U i ∧ 0 < V i) :
    ∃ j, 0 < U j ∧ 0 < V j ∧
      ∀ k, 0 < U k → 0 < V k → U k + V k ≤ U j + V j := by
  classical
  let s := Finset.univ.filter (fun i => 0 < U i ∧ 0 < V i)
  have hs (i : ι) : i ∈ s ↔ 0 < U i ∧ 0 < V i := by simp [s]
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i => U i + V i) ⟨i, (hs i).2 hi⟩
  exact ⟨j, ((hs j).1 hj).1, ((hs j).1 hj).2, fun k hu hv => hmax k ((hs k).2 ⟨hu,hv⟩)⟩

/-- A legal execution may choose any maximizing pivot and any permitted
response at each step. Its index is the number of label queries. -/
inductive EnvelopeRun [DecidableEq ι] (R : ℕ) (allow : (ι → ℤ) → (ι → Bool) → Prop) :
    (ι → ℕ) → (ι → ℕ) → ℕ → (ι → ℕ) → (ι → ℕ) → Prop where
  | done (U V : ι → ℕ) (hstop : ∀ i, U i = 0 ∨ V i = 0) :
      EnvelopeRun R allow U V 0 U V
  | lowerPositive {U V U' V' : ι → ℕ} {j : ι} {z : ι → Bool} {t : ℕ}
      (hu : 0 < U j) (hv : 0 < V j)
      (hmax : ∀ k, 0 < U k → 0 < V k → U k + V k ≤ U j + V j)
      (ha : allow (envelopeDoubledPrice R U V) z) (hz : z j = false)
      (rest : EnvelopeRun R allow (envelopeLower U j) V t U' V') :
      EnvelopeRun R allow U V (t + 1) U' V'
  | lowerNegative {U V U' V' : ι → ℕ} {j : ι} {z : ι → Bool} {t : ℕ}
      (hu : 0 < U j) (hv : 0 < V j)
      (hmax : ∀ k, 0 < U k → 0 < V k → U k + V k ≤ U j + V j)
      (ha : allow (envelopeDoubledPrice R U V) z) (hz : z j = true)
      (rest : EnvelopeRun R allow U (envelopeLower V j) t U' V') :
      EnvelopeRun R allow U V (t + 1) U' V'

theorem envelope_run_exists [Fintype ι] [DecidableEq ι] (R : ℕ)
    (allow : (ι → ℤ) → (ι → Bool) → Prop) (ha : ∀ q, ∃ z, allow q z) (U V : ι → ℕ) :
    ∃ t U' V', EnvelopeRun R allow U V t U' V' := by
  classical
  by_cases hc : ∃ i, 0 < U i ∧ 0 < V i
  · obtain ⟨j, hu, hv, hmax⟩ := envelope_exists_pivot U V hc
    obtain ⟨z, hz⟩ := ha (envelopeDoubledPrice R U V)
    cases hr : z j with
    | false =>
      have hd := envelope_lower_mass U j hu
      obtain ⟨t,U',V',h⟩ := envelope_run_exists R allow ha (envelopeLower U j) V
      exact ⟨t + 1, U', V', .lowerPositive hu hv hmax hz hr h⟩
    | true =>
      have hd := envelope_lower_mass V j hv
      obtain ⟨t,U',V',h⟩ := envelope_run_exists R allow ha U (envelopeLower V j)
      exact ⟨t + 1, U', V', .lowerNegative hu hv hmax hz hr h⟩
  · refine ⟨0,U,V,.done U V ?_⟩
    intro i
    by_contra! h
    exact hc ⟨i, by omega, by omega⟩
termination_by (∑ i, U i) + ∑ i, V i
decreasing_by all_goals omega

/-- Each response spends exactly one unit of the initial integer budget. -/
theorem envelope_run_budget [Fintype ι] [DecidableEq ι] {R : ℕ}
    {allow : (ι → ℤ) → (ι → Bool) → Prop} {U V U' V' : ι → ℕ} {t : ℕ}
    (h : EnvelopeRun R allow U V t U' V') :
    t + (∑ i, U' i) + (∑ i, V' i) = (∑ i, U i) + (∑ i, V i) := by
  induction h with
  | done _ _ _ => simp
  | lowerPositive hu _ _ _ _ _ ih =>
    have hd := envelope_lower_mass _ _ hu
    omega
  | lowerNegative _ hv _ _ _ _ ih =>
    have hd := envelope_lower_mass _ _ hv
    omega

theorem envelope_run_query_bound [Fintype ι] [DecidableEq ι] {R : ℕ}
    {allow : (ι → ℤ) → (ι → Bool) → Prop} {U' V' : ι → ℕ} {t : ℕ}
    (h : EnvelopeRun R allow (fun _ => R) (fun _ => R) t U' V') :
    t ≤ 2 * Fintype.card ι * R := by
  have hb := envelope_run_budget h
  have hi := envelope_initial_mass (ι := ι) R
  omega

theorem envelope_run_disjoint [DecidableEq ι] {R : ℕ}
    {allow : (ι → ℤ) → (ι → Bool) → Prop} {U V U' V' : ι → ℕ} {t : ℕ}
    (h : EnvelopeRun R allow U V t U' V') : ∀ i, U' i = 0 ∨ V' i = 0 := by
  induction h with
  | done _ _ hs => exact hs
  | lowerPositive _ _ _ _ _ _ ih => exact ih
  | lowerNegative _ _ _ _ _ _ ih => exact ih

private theorem envelope_lower_le [DecidableEq ι] (U : ι → ℕ) (j i : ι) :
    envelopeLower U j i ≤ U i := by
  by_cases h : i = j <;> simp [envelopeLower, h]

/-- Any positive witness consistent with all legal replies survives an entire
execution. This quantifies over all pivot and response choices in the run. -/
theorem envelope_run_positive [DecidableEq ι] {R : ℕ}
    {allow : (ι → ℤ) → (ι → Bool) → Prop} {U V U' V' : ι → ℕ} {t : ℕ}
    (h : EnvelopeRun R allow U V t U' V') (S : Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ S, 0 < a i)
    (hcorrect : ∀ q z, allow q z → envelopeCorrectAtMax S a q (fun i => z i = true))
    (hub : ∀ i, U i ≤ R) (hcap : ∀ i ∈ S, a i ≤ U i) :
    ∀ i ∈ S, a i ≤ U' i := by
  induction h with
  | done _ _ _ => exact hcap
  | lowerPositive hu hv hmax ha hz _ ih =>
    apply ih (fun i => le_trans (envelope_lower_le _ _ i) (hub i))
    exact envelope_positive_step R _ _ a S _ hub hu hv hmax hpos hcap
      (hcorrect _ _ ha) (by simp [hz])
  | lowerNegative _ _ _ _ _ _ ih => exact ih hub hcap

theorem envelope_run_negative [DecidableEq ι] {R : ℕ}
    {allow : (ι → ℤ) → (ι → Bool) → Prop} {U V U' V' : ι → ℕ} {t : ℕ}
    (h : EnvelopeRun R allow U V t U' V') (S : Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ S, 0 < a i)
    (hcorrect : ∀ q z, allow q z →
      envelopeCorrectAtMax S a (fun i => -q i) (fun i => z i = false))
    (hvb : ∀ i, V i ≤ R) (hcap : ∀ i ∈ S, a i ≤ V i) :
    ∀ i ∈ S, a i ≤ V' i := by
  induction h with
  | done _ _ _ => exact hcap
  | lowerPositive _ _ _ _ _ _ ih => exact ih hvb hcap
  | lowerNegative hu hv hmax ha hz _ ih =>
    apply ih (fun i => le_trans (envelope_lower_le _ _ i) (hvb i))
    exact envelope_negative_step R _ _ a S _ hvb hu hv hmax hpos hcap
      (hcorrect _ _ ha) (by simp [hz])

/-- In a covered coordinate, the sign of its surviving cap identifies its
true side. Lower bounds for positive witness demands supply hP and hN. -/
theorem envelope_readout {U V : ι → ℕ} (P N : ι → Prop)
    (hs : ∀ i, U i = 0 ∨ V i = 0) (hc : ∀ i, P i ∨ N i)
    (hP : ∀ i, P i → 0 < U i) (hN : ∀ i, N i → 0 < V i) (i : ι) :
    (0 < U i ↔ P i) ∧ (0 < V i ↔ N i) := by
  constructor
  · refine ⟨?_, hP i⟩
    intro hu
    rcases hc i with hp | hn
    · exact hp
    · have hv := hN i hn
      have := hs i
      omega
  · refine ⟨?_, hN i⟩
    intro hv
    rcases hc i with hp | hn
    · have hu := hP i hp
      have := hs i
      omega
    · exact hn

/-- A transcript of k constant (+,−) replies to prices with successive
differences 0,...,k−1. The first entry is on the good coordinate for this
sign, and a zero entry omits that coordinate. The other sign uses the same
formula with the coordinates interchanged. -/
def envelopePairHistory (R k good bad : ℕ) : Prop :=
  good ≤ R ∧ bad ≤ R ∧ (0 < good ∨ 0 < bad) ∧
    ∀ t < k, 0 < bad → 0 < good ∧ bad + t < good

def envelopePairDemand (good bad : ℕ) (i : Bool) : ℕ := if i then bad else good

def envelopePairSupport (good bad : ℕ) : Finset Bool :=
  Finset.univ.filter (fun i => 0 < envelopePairDemand good bad i)

def envelopePairDoubledPrice (t : ℕ) (i : Bool) : ℤ :=
  if i then -(t : ℤ) else (t : ℤ)

/-- For the literal two-coordinate response (+,−), a positive demand on
the negatively labelled coordinate must be strictly beaten. This connects
the scalar inequalities of the example to the general maximum-label contract. -/
theorem envelope_pair_reply_iff (good bad t : ℕ) :
    envelopeCorrectAtMax (envelopePairSupport good bad) (envelopePairDemand good bad)
      (envelopePairDoubledPrice t) (fun i => i = false) ↔
    (0 < bad → 0 < good ∧ bad + t < good) := by
  constructor
  · intro h hb
    have hstrict : bad + t < good := by
      by_contra! hn
      have ht : true ∈ envelopePairSupport good bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      have hbad := h true ht (by
        intro x _
        cases x with
        | false => simp [envelopePairDemand, envelopePairDoubledPrice]; omega
        | true => exact le_rfl)
      cases hbad
    exact ⟨by omega, hstrict⟩
  · intro hh i hi hmax
    cases i with
    | false => rfl
    | true =>
      have hb : 0 < bad := (Finset.mem_filter.mp hi).2
      obtain ⟨hg, hstrict⟩ := hh hb
      have hf : false ∈ envelopePairSupport good bad :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩
      have hbad := hmax false hf
      simp [envelopePairDemand, envelopePairDoubledPrice] at hbad
      omega

theorem envelope_pair_history_labels (R k good bad : ℕ) :
    envelopePairHistory R k good bad ↔
    good ≤ R ∧ bad ≤ R ∧ (0 < good ∨ 0 < bad) ∧
    ∀ t < k, envelopeCorrectAtMax (envelopePairSupport good bad)
      (envelopePairDemand good bad) (envelopePairDoubledPrice t) (fun i => i = false) := by
  simp only [envelopePairHistory, envelope_pair_reply_iff]

/-- The coordinatewise largest profile consistent with the whole transcript
is itself admissible. Both singleton and two-coordinate supports are allowed. -/
theorem envelope_pair_exact_caps (R k : ℕ) (hR : 0 < R) :
    envelopePairHistory R k R (R - k) ∧
    ∀ good bad, envelopePairHistory R k good bad → good ≤ R ∧ bad ≤ R - k := by
  constructor
  · refine ⟨le_rfl, Nat.sub_le _ _, Or.inl hR, ?_⟩
    intro t ht hb
    exact ⟨hR, by omega⟩
  · rintro good bad ⟨hg, hb, _, ht⟩
    refine ⟨hg, ?_⟩
    by_cases hk : k = 0
    · simpa [hk] using hb
    by_cases hb0 : bad = 0
    · simp [hb0]
    have := (ht (k - 1) (by omega) (by omega)).2
    omega

/-- The half-difference query for both exact profiles has price difference k
after k replies for k<R. Thus appending the same reply gives precisely the
next history used above. -/
theorem envelope_pair_next_price (R k : ℕ) (hk : k < R) :
    let U := fun i : Bool => if i then R - k else R
    let V := fun i : Bool => if i then R else R - k
    envelopeDoubledPrice R U V false = (k : ℤ) ∧
    envelopeDoubledPrice R U V true = -(k : ℤ) := by
  have hR : R ≠ 0 := by omega
  have hdiff : R - k ≠ 0 := by omega
  simp [envelopeDoubledPrice, hR, hdiff]
  omega

theorem envelope_pair_separates_iff (R k : ℕ) :
    R - k = 0 ↔ R ≤ k := Nat.sub_eq_zero_iff_le

end LPBounds
