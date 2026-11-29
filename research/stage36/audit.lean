import LPBounds.FundedCharge24
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
Stage36: a single capped-coverage linear objective saturates all sufficiently
strong coordinates. The candidate set is convex; improved feasibility and
strict objective gain are constructed in the proof. These statements do not
assume that the capped LP has already identified the strong coordinates.
-/

namespace Stage36Audit

open scoped BigOperators
noncomputable section

def CoverageFeasible {I : Type*} (K : Set (I → ℝ)) (ε τ : ℝ)
    (y v : I → ℝ) : Prop :=
  y ∈ K ∧ ∀ j, 0 ≤ v j ∧ v j ≤ 1 ∧ τ * v j ≤ y j + ε

/-- If a strong coordinate is not saturated, a concrete convex interpolation
with its witness yields another feasible pair with a strictly larger objective. -/
theorem coverageStrictImprovement {I : Type*} [Fintype I]
    (K : Set (I → ℝ)) (ε τ : ℝ) (hK : Convex ℝ K)
    (hfloor : ∀ z ∈ K, ∀ j, -ε ≤ z j)
    (y v w : I → ℝ) (i : I) (hcurrent : CoverageFeasible K ε τ y v)
    (hw : w ∈ K)
    (hstrong : τ * ((Fintype.card I : ℝ) + 1) ≤ w i + ε)
    (hunsat : v i < 1) :
    ∃ y' v', CoverageFeasible K ε τ y' v' ∧ v' i = 1 ∧
      (∑ j, v j) < ∑ j, v' j := by
  classical
  rcases hcurrent with ⟨hy, hv⟩
  let α : ℝ := (Fintype.card I : ℝ) + 1
  have hα : 1 ≤ α := by
    dsimp [α]
    have hcard : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
    linarith
  have hden : 0 < α - v i := by linarith
  let lam : ℝ := (1 - v i) / (α - v i)
  have hlampos : 0 < lam := div_pos (sub_pos.mpr hunsat) hden
  have hlam : 0 ≤ lam := le_of_lt hlampos
  have hlamone : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hleft : 0 ≤ 1 - lam := sub_nonneg.mpr hlamone
  have hlameq : lam * (α - v i) = 1 - v i := by
    dsimp [lam]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hblend : (1 - lam) * v i + lam * α = 1 := by nlinarith [hlameq]
  let y' : I → ℝ := fun j => (1 - lam) * y j + lam * w j
  let v' : I → ℝ := fun j => if j = i then 1 else (1 - lam) * v j
  have hy' : y' ∈ K := by
    have hmem := hK hy hw hleft hlam (by ring : (1 - lam) + lam = 1)
    have heq : (1 - lam) • y + lam • w = y' := by
      ext j
      simp [y', Pi.smul_apply, smul_eq_mul]
    exact heq ▸ hmem
  have hfeasible : CoverageFeasible K ε τ y' v' := by
    refine ⟨hy', ?_⟩
    intro j
    have hbase := mul_le_mul_of_nonneg_left (hv j).2.2 hleft
    by_cases hji : j = i
    · subst j
      have hwit := mul_le_mul_of_nonneg_left hstrong hlam
      refine ⟨by simp [v'], by simp [v'], ?_⟩
      have hscaled : (1 - lam) * (τ * v i) + lam * (τ * α) = τ := by
        calc
          _ = τ * ((1 - lam) * v i + lam * α) := by ring
          _ = τ := by rw [hblend, mul_one]
      dsimp [α] at hscaled
      rw [show v' i = 1 by simp [v'], mul_one]
      change τ ≤ (1 - lam) * y i + lam * w i + ε
      nlinarith [hscaled]
    · have hwfloor : 0 ≤ w j + ε := by linarith [hfloor w hw j]
      have hadded := mul_nonneg hlam hwfloor
      simp only [v', hji, ite_false]
      refine ⟨mul_nonneg hleft (hv j).1, ?_, ?_⟩
      · calc
          (1 - lam) * v j ≤ (1 - lam) * 1 :=
            mul_le_mul_of_nonneg_left (hv j).2.1 hleft
          _ ≤ 1 := by nlinarith
      · dsimp [y']
        nlinarith
  have hsum : (∑ j, v j) ≤ (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ _j : I, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hv j).2.1
      _ = _ := by simp
  have hsum' : (∑ j, v' j) = (1 - lam) * (∑ j, v j) + lam * α := by
    calc
      _ = ∑ j, ((1 - lam) * v j + if j = i then lam * α else 0) := by
        apply Finset.sum_congr rfl
        intro j _hj
        by_cases hji : j = i
        · subst j
          simpa [v'] using hblend.symm
        · simp [v', hji]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have hgain : 0 < lam * (α - ∑ j, v j) := by
    apply mul_pos hlampos
    dsimp [α]
    linarith
  refine ⟨y', v', hfeasible, by simp [v'], ?_⟩
  rw [hsum']
  nlinarith

/-- Every exact maximizer of the capped-coverage LP saturates every coordinate
with a witness above the common threshold. Optimality applies to all actually
feasible pairs, and the contradictory feasible pair is constructed above. -/
theorem coverageOptimumSaturates {I : Type*} [Fintype I]
    (K : Set (I → ℝ)) (ε τ : ℝ) (hK : Convex ℝ K)
    (hfloor : ∀ z ∈ K, ∀ j, -ε ≤ z j)
    (y v : I → ℝ) (hcurrent : CoverageFeasible K ε τ y v)
    (hoptimal : ∀ y' v', CoverageFeasible K ε τ y' v' →
      (∑ j, v' j) ≤ ∑ j, v j)
    (i : I) (w : I → ℝ) (hw : w ∈ K)
    (hstrong : τ * ((Fintype.card I : ℝ) + 1) ≤ w i + ε) :
    v i = 1 := by
  by_contra hne
  have hunsat : v i < 1 := lt_of_le_of_ne (hcurrent.2 i).2.1 hne
  obtain ⟨y', v', hf, _hi, hgain⟩ :=
    coverageStrictImprovement K ε τ hK hfloor y v w i hcurrent hw hstrong hunsat
  exact (not_lt_of_ge (hoptimal y' v' hf)) hgain

end
end Stage36Audit

#print axioms Stage36Audit.coverageStrictImprovement
#print axioms Stage36Audit.coverageOptimumSaturates
