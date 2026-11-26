import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact real-valued messages across a single shared column or row.
Optional bounds represent rays and the whole line; reversed finite bounds
represent the empty set. Independent subtree witnesses are explicit. -/
namespace LPBounds

open scoped BigOperators
noncomputable section

private def lowerAllows : Option ℝ → ℝ → Prop
  | none, _ => True
  | some a, x => a ≤ x

private def upperAllows : Option ℝ → ℝ → Prop
  | none, _ => True
  | some b, x => x ≤ b

/-- An endpoint is present exactly when the corresponding bound is finite;
all finite bounds are inclusive. -/
def messageInterval (lo hi : Option ℝ) : Set ℝ :=
  {x | lowerAllows lo x ∧ upperAllows hi x}

def messageCompatible : Option ℝ → Option ℝ → Prop
  | some a, some b => a ≤ b
  | _, _ => True

def messageIntersectionLower : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => some (max a b)
  | none, b => b
  | a, none => a

def messageIntersectionUpper : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => some (min a b)
  | none, b => b
  | a, none => a

def messageSumEndpoint : Option ℝ → Option ℝ → Option ℝ
  | some a, some b => some (a + b)
  | _, _ => none

def messageIsInterval (S : Set ℝ) : Prop := ∃ l u, S = messageInterval l u

theorem message_interval_nonempty (l u : Option ℝ) :
    (messageInterval l u).Nonempty ↔ messageCompatible l u := by
  cases l with
  | none =>
    cases u with
    | none => exact ⟨fun _ => trivial, fun _ => ⟨0, trivial, trivial⟩⟩
    | some u => exact ⟨fun _ => trivial, fun _ => ⟨u, trivial, le_rfl⟩⟩
  | some l =>
    cases u with
    | none => exact ⟨fun _ => trivial, fun _ => ⟨l, le_rfl, trivial⟩⟩
    | some u =>
      exact ⟨fun ⟨_,hs⟩ => le_trans hs.1 hs.2, fun h => ⟨l, le_rfl, h⟩⟩

theorem message_empty_interval : messageIsInterval ∅ := by
  refine ⟨some 1, some 0, ?_⟩
  ext x
  change False ↔ 1 ≤ x ∧ x ≤ 0
  constructor
  · exact False.elim
  · rintro ⟨h₁,h₂⟩
    linarith

theorem message_interval_inter (l u v w : Option ℝ) :
    messageInterval l u ∩ messageInterval v w =
      messageInterval (messageIntersectionLower l v) (messageIntersectionUpper u w) := by
  ext x
  cases l <;> cases u <;> cases v <;> cases w <;>
    simp [messageInterval, lowerAllows, upperAllows, messageIntersectionLower,
      messageIntersectionUpper] <;> tauto

private theorem intersect_nonempty (l u v w : Option ℝ) :
    (messageInterval l u ∩ messageInterval v w).Nonempty ↔
      messageCompatible l u ∧ messageCompatible v w ∧
      messageCompatible l w ∧ messageCompatible v u := by
  rw [message_interval_inter, message_interval_nonempty]
  cases l <;> cases u <;> cases v <;> cases w <;>
    simp [messageIntersectionLower, messageIntersectionUpper, messageCompatible] <;> tauto

/-- Subtracting a contribution from a fixed right-hand side exchanges its
two endpoints, including the infinite endpoints. -/
theorem message_interval_reflect (b : ℝ) (l u : Option ℝ) :
    {x | b - x ∈ messageInterval l u} =
      messageInterval (u.map (b - ·)) (l.map (b - ·)) := by
  ext x
  cases l <;> cases u <;>
    simp [messageInterval, lowerAllows, upperAllows] <;>
    constructor <;> intro h <;> (try rcases h with ⟨h₁,h₂⟩) <;>
    (try constructor) <;> linarith

def messageMinkowski (S T : Set ℝ) : Set ℝ :=
  {c | ∃ x ∈ S, ∃ y ∈ T, x + y = c}

private theorem minkowski_mem_inter (S T : Set ℝ) (z : ℝ) :
    z ∈ messageMinkowski S T ↔ (S ∩ {x | z - x ∈ T}).Nonempty := by
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    refine ⟨x,hx, ?_⟩
    change z - x ∈ T
    rwa [show z - x = y by linarith]
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,hx,z-x,hy, by linarith⟩

/-- If both child intervals are feasible, the sum of their bounds is exact:
every value in the displayed interval is attained by two actual contributions. -/
theorem message_interval_sum (l u v w : Option ℝ)
    (h₁ : messageCompatible l u) (h₂ : messageCompatible v w) :
    messageMinkowski (messageInterval l u) (messageInterval v w) =
      messageInterval (messageSumEndpoint l v) (messageSumEndpoint u w) := by
  ext z
  rw [minkowski_mem_inter, message_interval_reflect, intersect_nonempty]
  cases l <;> cases u <;> cases v <;> cases w <;>
    simp [messageInterval, lowerAllows, upperAllows, messageCompatible, messageSumEndpoint] at * <;>
    grind

theorem message_sum_is_interval {S T : Set ℝ} (hs : messageIsInterval S)
    (ht : messageIsInterval T) : messageIsInterval (messageMinkowski S T) := by
  obtain ⟨l,u,rfl⟩ := hs
  obtain ⟨v,w,rfl⟩ := ht
  by_cases h₁ : messageCompatible l u
  · by_cases h₂ : messageCompatible v w
    · exact ⟨_,_,message_interval_sum l u v w h₁ h₂⟩
    · have he : messageInterval v w = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (fun hn => h₂ ((message_interval_nonempty v w).1 hn))
      simpa [he, messageMinkowski] using message_empty_interval
  · have he : messageInterval l u = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun hn => h₁ ((message_interval_nonempty l u).1 hn))
    simpa [he, messageMinkowski] using message_empty_interval

variable {ι : Type*}

/-- At a shared column every incident child sees the same scalar. -/
def columnIntervalMessage (J : Finset ι) (S : ι → Set ℝ) : Set ℝ :=
  {x | ∀ i ∈ J, x ∈ S i}

/-- Children of a shared row contribute independently to its residual. -/
def intervalContributionSum (J : Finset ι) (S : ι → Set ℝ) : Set ℝ :=
  {z | ∃ f : ι → ℝ, (∀ i ∈ J, f i ∈ S i) ∧ (∑ i ∈ J, f i) = z}

def rowIntervalMessage (b : ℝ) (J : Finset ι) (S : ι → Set ℝ) : Set ℝ :=
  {r | b - r ∈ intervalContributionSum J S}

theorem interval_contribution_empty (S : ι → Set ℝ) :
    intervalContributionSum ∅ S = messageInterval (some 0) (some 0) := by
  ext x
  change (∃ f : ι → ℝ, (∀ i ∈ (∅ : Finset ι), f i ∈ S i) ∧
    (∑ i ∈ (∅ : Finset ι), f i) = x) ↔ 0 ≤ x ∧ x ≤ 0
  constructor
  · rintro ⟨_, _, he⟩
    have hx : 0 = x := by simpa using he
    exact ⟨le_of_eq hx, le_of_eq hx.symm⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨fun _ => 0, by simp, by simp [le_antisymm hx' hx]⟩

theorem column_message_is_interval (J : Finset ι) (S : ι → Set ℝ)
    (h : ∀ i ∈ J, messageIsInterval (S i)) : messageIsInterval (columnIntervalMessage J S) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨none,none, Set.ext (by simp [columnIntervalMessage,messageInterval,lowerAllows,upperAllows])⟩
  | @insert j J hj ih =>
    obtain ⟨l,u,hj'⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨v,w,hJ⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have eqn : columnIntervalMessage (insert j J) S = S j ∩ columnIntervalMessage J S := by
      ext x
      simp [columnIntervalMessage]
    exact ⟨_,_, by rw [eqn, hj', hJ, message_interval_inter]⟩

theorem interval_contribution_insert [DecidableEq ι] (J : Finset ι) (j : ι)
    (hj : j ∉ J) (S : ι → Set ℝ) :
    intervalContributionSum (insert j J) S =
      messageMinkowski (S j) (intervalContributionSum J S) := by
  ext z
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨f j, hf j (Finset.mem_insert_self _ _), ∑ i ∈ J, f i,
      ⟨f,fun i hi => hf i (Finset.mem_insert_of_mem hi),rfl⟩, ?_⟩
    simpa [Finset.sum_insert hj] using he
  · rintro ⟨a,ha,z',⟨f,hf,he⟩,hz⟩
    let g (i : ι) := if i = j then a else f i
    have hg : ∀ i ∈ J, g i = f i := by
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [g,hij]
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [g] using ha
      · rw [hg i hi]
        exact hf i hi
    · rw [Finset.sum_insert hj, Finset.sum_congr rfl hg, he]
      simpa [g] using hz

theorem row_message_is_interval (b : ℝ) (J : Finset ι) (S : ι → Set ℝ)
    (h : ∀ i ∈ J, messageIsInterval (S i)) : messageIsInterval (rowIntervalMessage b J S) := by
  classical
  have aux (K : Finset ι) (hk : ∀ i ∈ K, messageIsInterval (S i)) :
      messageIsInterval (intervalContributionSum K S) := by
    induction K using Finset.induction_on with
    | empty =>
      exact ⟨_,_, interval_contribution_empty S⟩
    | @insert j K hj ih =>
      rw [interval_contribution_insert K j hj S]
      exact message_sum_is_interval (hk j (Finset.mem_insert_self _ _))
        (ih (fun i hi => hk i (Finset.mem_insert_of_mem hi)))
  obtain ⟨l,u,hs⟩ := aux J h
  refine ⟨u.map (b - ·), l.map (b - ·), ?_⟩
  unfold rowIntervalMessage
  rw [hs, message_interval_reflect]

/-- The entire range of the sum of finitely many nonempty closed intervals
is the closed interval between the sums of the corresponding endpoints. -/
theorem interval_contribution_closed (J : Finset ι) (lo hi : ι → ℝ)
    (h : ∀ i ∈ J, lo i ≤ hi i) :
    intervalContributionSum J (fun i => Set.Icc (lo i) (hi i)) =
      Set.Icc (∑ i ∈ J, lo i) (∑ i ∈ J, hi i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [interval_contribution_empty]
    simp only [Finset.sum_empty]
    rfl
  | @insert j J hj ih =>
    have hJ (i : ι) (hiJ : i ∈ J) := h i (Finset.mem_insert_of_mem hiJ)
    rw [interval_contribution_insert J j hj, ih hJ, Finset.sum_insert hj, Finset.sum_insert hj]
    exact message_interval_sum (some (lo j)) (some (hi j))
      (some (∑ i ∈ J, lo i)) (some (∑ i ∈ J, hi i))
      (h j (Finset.mem_insert_self _ _)) (Finset.sum_le_sum hJ)

theorem row_message_closed (b : ℝ) (J : Finset ι) (lo hi : ι → ℝ)
    (h : ∀ i ∈ J, lo i ≤ hi i) :
    rowIntervalMessage b J (fun i => Set.Icc (lo i) (hi i)) =
      Set.Icc (b - ∑ i ∈ J, hi i) (b - ∑ i ∈ J, lo i) := by
  unfold rowIntervalMessage
  rw [interval_contribution_closed J lo hi h]
  exact message_interval_reflect b (some _) (some _)

theorem interval_split_closed_sum (J : Finset ι) (lo hi : ι → ℝ)
    (h : ∀ i ∈ J, lo i ≤ hi i) {z : ℝ}
    (hz : (∑ i ∈ J, lo i) ≤ z ∧ z ≤ ∑ i ∈ J, hi i) :
    ∃ f : ι → ℝ, (∀ i ∈ J, lo i ≤ f i ∧ f i ≤ hi i) ∧ (∑ i ∈ J, f i) = z := by
  have hm : z ∈ intervalContributionSum J (fun i => Set.Icc (lo i) (hi i)) := by
    rw [interval_contribution_closed J lo hi h]
    exact hz
  exact hm

def intervalSubtreeValues {α : Type*} (feasible : α → Prop) (value : α → ℝ) : Set ℝ :=
  {x | ∃ w, feasible w ∧ value w = x}

/-- Agreement on the shared column is exactly what permits separate subtree
witnesses to be chosen simultaneously. -/
theorem column_message_witnesses [Fintype ι] {A : ι → Type*}
    (F : ∀ i, A i → Prop) (v : ∀ i, A i → ℝ) (x : ℝ) :
    x ∈ columnIntervalMessage Finset.univ (fun i => intervalSubtreeValues (F i) (v i)) ↔
      ∃ w : ∀ i, A i, ∀ i, F i (w i) ∧ v i (w i) = x := by
  constructor
  · intro h
    have hw (i : ι) : ∃ w, F i w ∧ v i w = x := h i (Finset.mem_univ _)
    exact ⟨fun i => (hw i).choose, fun i => (hw i).choose_spec⟩
  · rintro ⟨w,hw⟩ i _
    exact ⟨w i,hw i⟩

/-- At a row, recovering witnesses for every child with the recorded sum
recovers a joint feasible assignment across the shared row equation. -/
theorem row_message_witnesses [Fintype ι] {A : ι → Type*}
    (F : ∀ i, A i → Prop) (v : ∀ i, A i → ℝ) (b r : ℝ) :
    r ∈ rowIntervalMessage b Finset.univ (fun i => intervalSubtreeValues (F i) (v i)) ↔
      ∃ w : ∀ i, A i, (∀ i, F i (w i)) ∧ r + (∑ i, v i (w i)) = b := by
  constructor
  · rintro ⟨f,hf,he⟩
    have hw (i : ι) : ∃ w, F i w ∧ v i w = f i := hf i (Finset.mem_univ _)
    refine ⟨fun i => (hw i).choose, fun i => (hw i).choose_spec.1, ?_⟩
    have hv : (∑ i, v i (hw i).choose) = ∑ i, f i :=
      Finset.sum_congr rfl (fun i _ => (hw i).choose_spec.2)
    rw [hv]
    linarith
  · rintro ⟨w,hw,he⟩
    exact ⟨fun i => v i (w i), fun i _ => ⟨w i,hw i,rfl⟩, by linarith⟩

end
end LPBounds
