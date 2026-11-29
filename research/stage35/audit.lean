import LPBounds.FundedCharge24
import Mathlib.Tactic

/-!
Stage35: actual finite nonnegative row certificates and joint miss events.

The weighted-maximum argument is carried out inside the proof. The interface
assumes only the displayed rows and a positive, strictly contracting test
vector; it does not assume a maximum-ratio contraction or a zero conclusion.
These are soundness theorems for supplied certificates, not a bound on when
the LP algorithm discovers such certificates or a new general cost exponent.
The final finite-sum result proves the whole-band miss bound for one common
menu distribution. It does not provide the failed-subprefix hit guarantee
needed by the recursive payment proof.
-/

namespace Stage35Audit

open scoped BigOperators
noncomputable section

/-- A positive test vector with strict slack certifies that a finite system
of nonnegative rows has only the zero nonnegative solution on its ground set.
The diagonal form directly accommodates unnormalized squared observations. -/
theorem weightedRowsForceZero {I : Type*} (S : Finset I)
    (A : I → I → ℝ) (diagonal x w : I → ℝ)
    (hA : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ A i j)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hw : ∀ i ∈ S, 0 < w i)
    (hrow : ∀ i ∈ S, diagonal i * x i ≤ ∑ j ∈ S, A i j * x j)
    (hcontract : ∀ i ∈ S, (∑ j ∈ S, A i j * w j) < diagonal i * w i) :
    ∀ i ∈ S, x i = 0 := by
  classical
  intro i hi
  by_contra hne
  have hxi : 0 < x i := lt_of_le_of_ne (hx i hi) (Ne.symm hne)
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image (fun j => x j / w j) ⟨i, hi⟩
  let ratio := x k / w k
  have hratio : 0 < ratio := (div_pos hxi (hw i hi)).trans_le (hmax i hi)
  have hdom (j : I) (hj : j ∈ S) : x j ≤ ratio * w j :=
    (div_le_iff₀ (hw j hj)).mp (hmax j hj)
  have hpeak : ratio * w k = x k := div_mul_cancel₀ _ (ne_of_gt (hw k hk))
  have hbad : diagonal k * x k < diagonal k * x k := by
    calc
      _ ≤ ∑ j ∈ S, A k j * x j := hrow k hk
      _ ≤ ∑ j ∈ S, A k j * (ratio * w j) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hdom j hj) (hA k hk j hj)
      _ = ratio * ∑ j ∈ S, A k j * w j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _hj
        ring
      _ < ratio * (diagonal k * w k) :=
        mul_lt_mul_of_pos_left (hcontract k hk) hratio
      _ = diagonal k * x k := by rw [← hpeak]; ring
  exact (lt_irrefl _ hbad)

/-- In particular, A >= 0, w > 0 and Aw < w rule out any nonzero
nonnegative x satisfying x <= Ax. No spectral-radius premise is needed. -/
theorem nonnegativeMatrixForcesZero {I : Type*} (S : Finset I)
    (A : I → I → ℝ) (x w : I → ℝ)
    (hA : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ A i j)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hw : ∀ i ∈ S, 0 < w i)
    (hrow : ∀ i ∈ S, x i ≤ ∑ j ∈ S, A i j * x j)
    (hcontract : ∀ i ∈ S, (∑ j ∈ S, A i j * w j) < w i) :
    ∀ i ∈ S, x i = 0 := by
  exact weightedRowsForceZero S A (fun _ => 1) x w hA hx hw
    (by simpa using hrow) (by simpa using hcontract)

/-- A full observed row can be restricted to the target set when every
omitted term has a zero coefficient or an already certified zero variable. -/
theorem removeCertifiedZeroTerms {I : Type*} (V T : Finset I) (hTV : T ⊆ V)
    (a x : I → ℝ)
    (hboundary : ∀ j ∈ V, j ∉ T → a j = 0 ∨ x j = 0) :
    (∑ j ∈ V, a j * x j) = ∑ j ∈ T, a j * x j := by
  classical
  symm
  apply Finset.sum_subset hTV
  intro j hj hjT
  rcases hboundary j hj hjT with ha | hx
  · simp [ha]
  · simp [hx]

/-- Closed target rows, allowing previously certified zero terms outside
the target, imply zero on the target by the explicit weighted-max proof. -/
theorem closedRowsForceZero {I : Type*} (V T : Finset I) (hTV : T ⊆ V)
    (A : I → I → ℝ) (diagonal x w : I → ℝ)
    (hA : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ A i j)
    (hx : ∀ i ∈ T, 0 ≤ x i) (hw : ∀ i ∈ T, 0 < w i)
    (hrow : ∀ i ∈ T, diagonal i * x i ≤ ∑ j ∈ V, A i j * x j)
    (hboundary : ∀ i ∈ T, ∀ j ∈ V, j ∉ T → A i j = 0 ∨ x j = 0)
    (hcontract : ∀ i ∈ T, (∑ j ∈ T, A i j * w j) < diagonal i * w i) :
    ∀ i ∈ T, x i = 0 := by
  apply weightedRowsForceZero T A diagonal x w hA hx hw _ hcontract
  intro i hi
  rw [← removeCertifiedZeroTerms V T hTV (A i) x (hboundary i hi)]
  exact hrow i hi

/-- The concrete deletion interface: after dropping a certified zero set
Z, every nonzero right-hand coefficient of a selected row stays in T.
The certificate is checked only on the remaining coordinates in T. -/
theorem afterCertifiedZeros {I : Type*} (V T Z : Finset I) (hTV : T ⊆ V)
    (A : I → I → ℝ) (diagonal x w : I → ℝ)
    (hA : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ A i j)
    (hx : ∀ i ∈ T, 0 ≤ x i) (hw : ∀ i ∈ T, 0 < w i)
    (hzero : ∀ j ∈ Z, x j = 0)
    (hrow : ∀ i ∈ T, diagonal i * x i ≤ ∑ j ∈ V, A i j * x j)
    (hclosed : ∀ i ∈ T, ∀ j ∈ V, A i j ≠ 0 → j ∈ T ∨ j ∈ Z)
    (hcontract : ∀ i ∈ T, (∑ j ∈ T, A i j * w j) < diagonal i * w i) :
    ∀ i ∈ T, x i = 0 := by
  apply closedRowsForceZero V T hTV A diagonal x w hA hx hw hrow _ hcontract
  intro i hi j hj hjT
  by_cases ha : A i j = 0
  · exact Or.inl ha
  · rcases hclosed i hi j hj ha with hjT' | hjZ
    · exact (hjT hjT').elim
    · exact Or.inr (hzero j hjZ)

/-- Applying the actual row certificate to squared coordinates proves the
original coordinates vanish, with no sign assumption on those coordinates.
The earlier-zero and closure hypotheses refer to the original coordinates. -/
theorem squaredRowsForceZero {I : Type*} (V T Z : Finset I) (hTV : T ⊆ V)
    (A : I → I → ℝ) (scale c w : I → ℝ)
    (hA : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ A i j)
    (hw : ∀ i ∈ T, 0 < w i) (hzero : ∀ j ∈ Z, c j = 0)
    (hrow : ∀ i ∈ T, scale i ^ 2 * c i ^ 2 ≤ ∑ j ∈ V, A i j * c j ^ 2)
    (hclosed : ∀ i ∈ T, ∀ j ∈ V, A i j ≠ 0 → j ∈ T ∨ j ∈ Z)
    (hcontract : ∀ i ∈ T, (∑ j ∈ T, A i j * w j) < scale i ^ 2 * w i) :
    ∀ i ∈ T, c i = 0 := by
  have h := afterCertifiedZeros V T Z hTV A (fun i => scale i ^ 2)
    (fun i => c i ^ 2) w hA (fun i _ => sq_nonneg (c i)) hw
    (by intro j hj; simp [hzero j hj]) hrow hclosed hcontract
  intro i hi
  exact sq_eq_zero_iff.mp (h i hi)

/-- The mass of menus missing a finite test set. The same family and mass
function will be used for every pivot, expressing independence from it. -/
def menuMiss {I : Type*} [DecidableEq I] (M : Finset (Finset I))
    (v : Finset I → ℝ) (F : Finset I) : ℝ :=
  ∑ m ∈ M.filter (fun m => Disjoint m F), v m

/-- Missing a larger test set implies missing its subset. -/
theorem missEventSubset {I : Type*} [DecidableEq I]
    (M : Finset (Finset I)) (Fstar F : Finset I) (hsub : Fstar ⊆ F) :
    M.filter (fun m => Disjoint m F) ⊆
      M.filter (fun m => Disjoint m Fstar) := by
  intro m hm
  rcases Finset.mem_filter.mp hm with ⟨hmM, hmiss⟩
  exact Finset.mem_filter.mpr
    ⟨hmM, Finset.disjoint_of_subset_right hsub hmiss⟩

/-- Nonnegative menu weights give nonnegative miss mass. -/
theorem menuMissNonnegative {I : Type*} [DecidableEq I]
    (M : Finset (Finset I)) (v : Finset I → ℝ) (F : Finset I)
    (hv : ∀ m ∈ M, 0 ≤ v m) :
    0 ≤ menuMiss M v F := by
  unfold menuMiss
  exact Finset.sum_nonneg fun m hm => hv m (Finset.mem_filter.mp hm).1

/-- The miss mass is antitone in the test set; the event inclusion and
the nonnegative sum comparison are proved rather than assumed. -/
theorem menuMissAntitone {I : Type*} [DecidableEq I]
    (M : Finset (Finset I)) (v : Finset I → ℝ) (Fstar F : Finset I)
    (hv : ∀ m ∈ M, 0 ≤ v m) (hsub : Fstar ⊆ F) :
    menuMiss M v F ≤ menuMiss M v Fstar := by
  unfold menuMiss
  apply Finset.sum_le_sum_of_subset_of_nonneg (missEventSubset M Fstar F hsub)
  intro m hm _hnot
  exact hv m (Finset.mem_filter.mp hm).1

/-- Whole-band joint miss bound. A pivot missing its own test set also
misses the common subset, and its independent menu miss mass is no larger
than that of the common subset. No probability normalization is needed.

This does not assert the extra hit bound after conditioning the pivot on
a failed subprefix while keeping the original menu distribution. -/
theorem wholeBandJointMissBound {I : Type*} [DecidableEq I]
    (A : Finset I) (M : Finset (Finset I))
    (w : I → ℝ) (v : Finset I → ℝ) (Fstar : Finset I) (F : I → Finset I)
    (hw : ∀ b ∈ A, 0 ≤ w b) (hv : ∀ m ∈ M, 0 ≤ v m)
    (hsub : ∀ b ∈ A, Fstar ⊆ F b) :
    (∑ b ∈ A.filter (fun b => b ∉ F b), w b * menuMiss M v (F b)) ≤
      (∑ b ∈ A \ Fstar, w b) * menuMiss M v Fstar := by
  have hmiss_nonneg := menuMissNonnegative M v Fstar hv
  have hpivots : A.filter (fun b => b ∉ F b) ⊆ A \ Fstar := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbA, hbmiss⟩
    exact Finset.mem_sdiff.mpr ⟨hbA, fun hbStar => hbmiss (hsub b hbA hbStar)⟩
  calc
    _ ≤ ∑ b ∈ A.filter (fun b => b ∉ F b), w b * menuMiss M v Fstar := by
      apply Finset.sum_le_sum
      intro b hb
      have hbA := (Finset.mem_filter.mp hb).1
      exact mul_le_mul_of_nonneg_left
        (menuMissAntitone M v Fstar (F b) hv (hsub b hbA)) (hw b hbA)
    _ ≤ ∑ b ∈ A \ Fstar, w b * menuMiss M v Fstar := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hpivots
      intro b hb _hnot
      exact mul_nonneg (hw b (Finset.mem_sdiff.mp hb).1) hmiss_nonneg
    _ = (∑ b ∈ A \ Fstar, w b) * menuMiss M v Fstar := by
      rw [Finset.sum_mul]

end
end Stage35Audit

#print axioms Stage35Audit.weightedRowsForceZero
#print axioms Stage35Audit.nonnegativeMatrixForcesZero
#print axioms Stage35Audit.removeCertifiedZeroTerms
#print axioms Stage35Audit.closedRowsForceZero
#print axioms Stage35Audit.afterCertifiedZeros
#print axioms Stage35Audit.squaredRowsForceZero
#print axioms Stage35Audit.missEventSubset
#print axioms Stage35Audit.menuMissNonnegative
#print axioms Stage35Audit.menuMissAntitone
#print axioms Stage35Audit.wholeBandJointMissBound
