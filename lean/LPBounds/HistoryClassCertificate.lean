import LPBounds.PriceSymmetry

/-! Complete class-union certificates for unit-set price directions.

The finite partition is arbitrary. Submodularity and invariance under
within-class transpositions force an inclusion-least minimizer to be a
union of whole classes. Thus checking whole classes covers observations
that split those classes. No assumption on the unknown reply is made.
-/

namespace LPBounds

open Classical
open scoped BigOperators
noncomputable section

variable {I G A B : Type*}

/-- A submodular function on a finite Boolean lattice has an
inclusion-least minimizer. Choose a smallest-cardinality minimizer and
use the submodular intersection inequality. -/
theorem historyClass_least_minimum [Fintype I] [DecidableEq I]
    (E : Finset I → ℤ)
    (submod : ∀ s t, E (s ∩ t) + E (s ∪ t) ≤ E s + E t) :
    ∃ s : Finset I, (∀ t, E s ≤ E t) ∧ (∀ t, E t = E s → s ⊆ t) := by
  obtain ⟨w, _, best⟩ := (Finset.univ : Finset (Finset I)).exists_min_image E
    ⟨∅, Finset.mem_univ _⟩
  let M := (Finset.univ : Finset (Finset I)).filter (fun s => E s = E w)
  have hw : w ∈ M := by simp [M]
  obtain ⟨s, hsM, small⟩ := M.exists_min_image Finset.card ⟨w, hw⟩
  have hs : E s = E w := (Finset.mem_filter.mp hsM).2
  have low : ∀ t, E s ≤ E t := fun t => hs.trans_le (best t (Finset.mem_univ _))
  refine ⟨s, low, ?_⟩
  intro t ht
  have hcap := low (s ∩ t)
  have hcup := low (s ∪ t)
  have hsub := submod s t
  have he : E (s ∩ t) = E w := by omega
  have hcard := small (s ∩ t) (by simp [M, he])
  exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le
    Finset.inter_subset_left hcard)

/-- Invariance under exchanges inside a partition forces the least
minimizer to be a union of complete classes. -/
theorem historyClass_union_minimum [Fintype I] [DecidableEq I]
    (group : I → G) (E : Finset I → ℤ)
    (submod : ∀ s t, E (s ∩ t) + E (s ∪ t) ≤ E s + E t)
    (symm : ∀ i j, group i = group j → ∀ s,
      E (s.image (Equiv.swap i j)) = E s) :
    ∃ s : Finset I, (∀ t, E s ≤ E t) ∧
      (∀ i j, group i = group j → (i ∈ s ↔ j ∈ s)) := by
  obtain ⟨s, best, least⟩ := historyClass_least_minimum E submod
  refine ⟨s, best, ?_⟩
  have closed (i j : I) (hij : group i = group j) (hi : i ∈ s) : j ∈ s := by
    have ht := least (s.image (Equiv.swap i j)) (symm i j hij s)
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (ht hi)
    have eq : u = j := by
      have hh := congrArg (Equiv.swap i j) he
      simpa using hh
    simpa [eq] using hu
  intro i j hij
  exact ⟨closed i j hij, closed j i hij.symm⟩

/-- Testing a common lower bound on class unions is complete for every
subset, including subsets that split previously indistinguishable classes. -/
theorem historyClass_lower_complete [Fintype I] [DecidableEq I]
    (group : I → G) (E : Finset I → ℤ) (lower : ℤ)
    (submod : ∀ s t, E (s ∩ t) + E (s ∪ t) ≤ E s + E t)
    (symm : ∀ i j, group i = group j → ∀ s,
      E (s.image (Equiv.swap i j)) = E s)
    (certificate : ∀ s, (∀ i j, group i = group j → (i ∈ s ↔ j ∈ s)) → lower ≤ E s) :
    ∀ s, lower ≤ E s := by
  obtain ⟨s, best, whole⟩ := historyClass_union_minimum group E submod symm
  intro t
  exact (certificate s whole).trans (best t)

/-- A union of classes is exactly the inverse image of its selected
class names. This is the bridge to enumerating subsets of the class set. -/
theorem historyClass_union_representation [Fintype I] [DecidableEq I] [DecidableEq G]
    (group : I → G) (s : Finset I)
    (whole : ∀ i j, group i = group j → (i ∈ s ↔ j ∈ s)) :
    s = Finset.univ.filter (fun i => group i ∈ s.image group) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hi
    exact ⟨i, hi, rfl⟩
  · rintro ⟨j, hj, hji⟩
    exact (whole j i hji).mp hj

/-- Unit-set price raises inherit lattice submodularity from the actual
two-pool survivor energy. -/
theorem historyClass_unit_submodular [DecidableEq I]
    (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I) (p : I → ℤ) :
    let E := fun s : Finset I => survivorEnergy pos neg rp rm (survivorRaise p (s : Set I))
    ∀ s t, E (s ∩ t) + E (s ∪ t) ≤ E s + E t := by
  dsimp only
  intro s t
  have meet : survivorRaise p ((s ∩ t : Finset I) : Set I) =
      survivorRaise p (s : Set I) ⊓ survivorRaise p (t : Set I) := by
    funext i
    change p i + survivorMark (i ∈ ((s ∩ t : Finset I) : Set I)) =
      min (p i + survivorMark (i ∈ (s : Set I))) (p i + survivorMark (i ∈ (t : Set I)))
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [survivorMark, hs, ht]
  have join : survivorRaise p ((s ∪ t : Finset I) : Set I) =
      survivorRaise p (s : Set I) ⊔ survivorRaise p (t : Set I) := by
    funext i
    change p i + survivorMark (i ∈ ((s ∪ t : Finset I) : Set I)) =
      max (p i + survivorMark (i ∈ (s : Set I))) (p i + survivorMark (i ∈ (t : Set I)))
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [survivorMark, hs, ht]
  rw [meet, join]
  exact priceSymmetry_energy_submodular pos neg rp rm _ _

/-- Transport a unit-set raise through a transposition that preserves
the base price. -/
theorem historyClass_raise_swap [DecidableEq I] (p : I → ℤ) (i j : I)
    (fixed : p ∘ Equiv.swap i j = p) (s : Finset I) :
    survivorRaise p ((s.image (Equiv.swap i j) : Finset I) : Set I) =
      (survivorRaise p (s : Set I)) ∘ Equiv.swap i j := by
  funext x
  have hp : p (Equiv.swap i j x) = p x := congrFun fixed x
  have hm : x ∈ s.image (Equiv.swap i j) ↔ Equiv.swap i j x ∈ s := by
    constructor
    · rintro hx
      obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hx
      rw [← hu', Equiv.swap_apply_self]
      exact hu
    · intro hx
      exact Finset.mem_image.mpr ⟨Equiv.swap i j x, hx, Equiv.swap_apply_self i j x⟩
  simp only [survivorRaise, Function.comp_apply, hp, Finset.mem_coe]
  rw [hm]

/-- Price and energy invariance give the precise set-function symmetry
needed for the complete class-union certificate. -/
theorem historyClass_unit_symmetry [DecidableEq I]
    (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (group : I → G) (p : I → ℤ)
    (fixed : ∀ i j, group i = group j → p ∘ Equiv.swap i j = p)
    (invariant : ∀ i j, group i = group j → ∀ q,
      survivorEnergy pos neg rp rm (q ∘ Equiv.swap i j) = survivorEnergy pos neg rp rm q) :
    ∀ i j, group i = group j → ∀ s : Finset I,
      survivorEnergy pos neg rp rm (survivorRaise p (s.image (Equiv.swap i j) : Set I)) =
      survivorEnergy pos neg rp rm (survivorRaise p (s : Set I)) := by
  intro i j hij s
  rw [historyClass_raise_swap p i j (fixed i j hij) s]
  exact invariant i j hij _

/-- A uniform price shift cancels between the two normalized pool sums. -/
theorem historyClass_energy_shift (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (q : I → ℤ) (c : ℤ) (t : I) :
    survivorEnergy pos neg rp rm (fun i => q i + c) = survivorEnergy pos neg rp rm q := by
  have first := survivor_energy_center pos neg rp rm (fun i => q i + c) t
  have second := survivor_energy_center pos neg rp rm q t
  have eq : (fun i => q i + c - (q t + c)) = (fun i => q i - q t) := by
    funext i
    ring
  rw [eq] at first
  exact first.symm.trans second

/-- Raising a set has the same energy as lowering its complement. Thus a
direction containing the anchor is represented by an anchor-free decrease. -/
theorem historyClass_complement_move (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (p : I → ℤ) (good : Set I) (t : I) :
    survivorEnergy pos neg rp rm (survivorRaise p good) =
      survivorEnergy pos neg rp rm (fun i => p i - survivorMark (i ∈ goodᶜ)) := by
  have eq : survivorRaise p good =
      fun i => (p i - survivorMark (i ∈ goodᶜ)) + 1 := by
    funext i
    by_cases hi : i ∈ good <;> simp [survivorRaise, survivorMark, hi]
  rw [eq]
  exact historyClass_energy_shift pos neg rp rm _ 1 t

/-- Anchor-free raises and decreases on whole classes certify the same
energy lower bound on every unit-set raise. Arbitrary replies may split
the old classes. The empty direction is permitted and has zero change. -/
theorem historyClass_anchored_lower [Fintype I] [DecidableEq I]
    (pos : Finset A) (neg : Finset B)
    (rp : A → SurvivorMenu I) (rm : B → SurvivorMenu I)
    (group : I → G) (p : I → ℤ) (t : I) (lower : ℤ)
    (fixed : ∀ i j, group i = group j → p ∘ Equiv.swap i j = p)
    (invariant : ∀ i j, group i = group j → ∀ q,
      survivorEnergy pos neg rp rm (q ∘ Equiv.swap i j) = survivorEnergy pos neg rp rm q)
    (check : ∀ s : Finset I,
      (∀ i j, group i = group j → (i ∈ s ↔ j ∈ s)) → t ∉ s →
      lower ≤ survivorEnergy pos neg rp rm (survivorRaise p (s : Set I)) ∧
      lower ≤ survivorEnergy pos neg rp rm (fun i => p i - survivorMark (i ∈ (s : Set I)))) :
    ∀ good : Set I, lower ≤ survivorEnergy pos neg rp rm (survivorRaise p good) := by
  have all := historyClass_lower_complete group
    (fun s : Finset I => survivorEnergy pos neg rp rm (survivorRaise p (s : Set I))) lower
    (historyClass_unit_submodular pos neg rp rm p)
    (historyClass_unit_symmetry pos neg rp rm group p fixed invariant) ?_
  · intro good
    simpa using all good.toFinset
  intro s whole
  by_cases ht : t ∈ s
  · have comp : ∀ i j, group i = group j → (i ∈ sᶜ ↔ j ∈ sᶜ) := by
      intro i j hij
      simpa using not_congr (whole i j hij)
    have hn : t ∉ sᶜ := by simpa using ht
    have hl := (check sᶜ comp hn).2
    rw [historyClass_complement_move pos neg rp rm p (s : Set I) t]
    simpa using hl
  · exact (check s whole ht).1

end
end LPBounds
