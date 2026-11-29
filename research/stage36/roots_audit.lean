import Mathlib.Tactic

/-! A finite strictly feasible homogeneous observation system admits a
positive perturbation on all coordinates not already pinned to zero.  This
is an obstruction for observation-only support recovery, not for original
linear equations or exact original-space certificate tests. -/

namespace Stage36RootsAudit

open scoped BigOperators
noncomputable section

theorem finitePositiveStep {R : Type*} (rows : Finset R)
    (slack growth : R → ℝ) (hs : ∀ r ∈ rows, 0 < slack r) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ r ∈ rows, epsilon * growth r < slack r := by
  classical
  by_cases hn : rows.Nonempty
  · obtain ⟨k, hk, hmin⟩ := rows.exists_min_image
      (fun r => slack r / (|growth r| + 1)) hn
    have hp : 0 < slack k / (|growth k| + 1) := div_pos (hs k hk) (by positivity)
    let epsilon := (slack k / (|growth k| + 1)) / 2
    have he : 0 < epsilon := half_pos hp
    refine ⟨epsilon, he, ?_⟩
    intro r hr
    have hsmall : epsilon < slack r / (|growth r| + 1) :=
      (half_lt_self hp).trans_le (hmin r hr)
    have hprod : epsilon * (|growth r| + 1) < slack r :=
      (lt_div_iff₀ (by positivity : 0 < |growth r| + 1)).mp hsmall
    calc
      epsilon * growth r ≤ epsilon * (|growth r| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (growth r)]) (le_of_lt he)
      _ < slack r := hprod
  · refine ⟨1, by norm_num, ?_⟩
    intro r hr
    exact (hn ⟨r, hr⟩).elim

theorem strictRowsRemainStrict {I R : Type*} (ground : Finset I) (rows : Finset R)
    (index : R → I) (diagonal : R → ℝ) (A : R → I → ℝ) (x direction : I → ℝ)
    (hrow : ∀ r ∈ rows, diagonal r * x (index r) <
      ∑ j ∈ ground, A r j * x j) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ r ∈ rows,
      diagonal r * (x (index r) + epsilon * direction (index r)) <
        ∑ j ∈ ground, A r j * (x j + epsilon * direction j) := by
  classical
  let slack := fun r => (∑ j ∈ ground, A r j * x j) - diagonal r * x (index r)
  let growth := fun r => diagonal r * direction (index r) -
    ∑ j ∈ ground, A r j * direction j
  obtain ⟨epsilon, he, hstep⟩ := finitePositiveStep rows slack growth
    (by intro r hr; exact sub_pos.mpr (hrow r hr))
  refine ⟨epsilon, he, ?_⟩
  intro r hr
  have hsum : (∑ j ∈ ground, A r j * (x j + epsilon * direction j)) =
      (∑ j ∈ ground, A r j * x j) +
        epsilon * ∑ j ∈ ground, A r j * direction j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  rw [hsum]
  have h := hstep r hr
  dsimp [slack, growth] at h
  nlinarith

theorem positiveOnRemainingCoordinates {I R : Type*}
    (ground zeros : Finset I) (rows : Finset R)
    (index : R → I) (diagonal : R → ℝ) (A : R → I → ℝ) (x : I → ℝ)
    (hx : ∀ j ∈ ground, 0 ≤ x j) (hz : ∀ j ∈ zeros, x j = 0)
    (hrow : ∀ r ∈ rows, diagonal r * x (index r) <
      ∑ j ∈ ground, A r j * x j) :
    ∃ y : I → ℝ,
      (∀ j ∈ ground, 0 ≤ y j) ∧ (∀ j ∈ zeros, y j = 0) ∧
      (∀ j ∈ ground, j ∉ zeros → 0 < y j) ∧
      (∀ r ∈ rows, diagonal r * y (index r) < ∑ j ∈ ground, A r j * y j) := by
  classical
  let direction := fun j => if j ∈ zeros then (0 : ℝ) else 1
  obtain ⟨epsilon, he, hnew⟩ := strictRowsRemainStrict ground rows index diagonal A x
    direction hrow
  let y := fun j => x j + epsilon * direction j
  refine ⟨y, ?_, ?_, ?_, hnew⟩
  · intro j hj
    by_cases hjz : j ∈ zeros
    · simp [y, direction, hjz, hz j hjz]
    · simp only [y, direction, ite_eq_right hjz, mul_one]
      linarith [hx j hj]
  · intro j hj
    simp [y, direction, hj, hz j hj]
  · intro j hj hjz
    simp only [y, direction, ite_eq_right hjz, mul_one]
    linarith [hx j hj]

theorem noFurtherForcedZero {I R : Type*}
    (ground zeros : Finset I) (rows : Finset R)
    (index : R → I) (diagonal : R → ℝ) (A : R → I → ℝ) (x : I → ℝ)
    (hx : ∀ j ∈ ground, 0 ≤ x j) (hz : ∀ j ∈ zeros, x j = 0)
    (hrow : ∀ r ∈ rows, diagonal r * x (index r) <
      ∑ j ∈ ground, A r j * x j)
    (target : I) (ht : target ∈ ground) (htz : target ∉ zeros) :
    ¬ (∀ y : I → ℝ, (∀ j ∈ ground, 0 ≤ y j) →
      (∀ j ∈ zeros, y j = 0) →
      (∀ r ∈ rows, diagonal r * y (index r) ≤ ∑ j ∈ ground, A r j * y j) →
      y target = 0) := by
  obtain ⟨y, hy, hyz, hypos, hyrow⟩ := positiveOnRemainingCoordinates
    ground zeros rows index diagonal A x hx hz hrow
  intro hforced
  have hz' := hforced y hy hyz (fun r hr => le_of_lt (hyrow r hr))
  have hp := hypos target ht htz
  rw [hz'] at hp
  exact (lt_irrefl _ hp)

end
end Stage36RootsAudit

#print axioms Stage36RootsAudit.finitePositiveStep
#print axioms Stage36RootsAudit.strictRowsRemainStrict
#print axioms Stage36RootsAudit.positiveOnRemainingCoordinates
#print axioms Stage36RootsAudit.noFurtherForcedZero
