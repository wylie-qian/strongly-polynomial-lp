import LPBounds.Circuit
import LPBounds.Fiber
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Freezing one matrix direction per multiplication or division

On a parameter-dependent affine slice of matrix inputs, every previously
computed scalar is affine in the remaining matrix directions, with a slope
independent of the parameters. One further linear equation suffices to preserve
this invariant across a multiplication or a regular division. Both operands
may depend on the matrix, and previous scalar results can be reused.
-/

namespace LPBounds

open Filter Topology
noncomputable section

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace P]

abbrev MatrixForm (X : Type*) [AddCommGroup X] [Module ℝ X] := X →ₗ[ℝ] ℝ

def unseen (forms : List (MatrixForm X)) (d : X) : Prop :=
  ∀ a ∈ forms, a d = 0

/-- A common affine slice on which the entire raw register file is affine
in each surviving matrix direction. -/
structure FrozenRegisters (raw : X → P → Nat → ℝ) (x₀ : X) (p₀ : P) where
  forms : List (MatrixForm X)
  base : P → X
  base_at : base p₀ = x₀
  base_cont : ContinuousAt base p₀
  slope : Nat → MatrixForm X
  offset : Nat → P → ℝ
  off_cont : ∀ i, ContinuousAt (offset i) p₀
  value : ∀ p d, unseen forms d → ∀ i,
    raw (base p + d) p i = slope i d + offset i p

variable {raw : X → P → Nat → ℝ} {x₀ : X} {p₀ : P}

omit [FiniteDimensional ℝ X] in
private theorem FrozenRegisters.center (s : FrozenRegisters raw x₀ p₀) (i : Nat) :
    raw x₀ p₀ i = s.offset i p₀ := by
  simpa [s.base_at] using s.value p₀ 0 (by intro a h; exact map_zero a) i

/-- Freeze register `j` to its value at the base point by shifting the slice
in a matrix direction visible to its current slope. -/
private theorem FrozenRegisters.freeze (s : FrozenRegisters raw x₀ p₀) (j : Nat)
    (d : X) (hd : unseen s.forms d) (hn : s.slope j d ≠ 0) :
    ∃ t : FrozenRegisters raw x₀ p₀,
      t.forms = s.slope j :: s.forms ∧ t.slope = s.slope ∧
      ∀ p D, unseen t.forms D → raw (t.base p + D) p j = raw x₀ p₀ j := by
  let e := (s.slope j d)⁻¹ • d
  have he : s.slope j e = 1 := by simp [e, hn]
  have he0 : unseen s.forms e := by
    intro a ha
    simp [e, hd a ha]
  let move := fun p => (s.offset j p₀ - s.offset j p) • e
  have hmove : ContinuousAt move p₀ :=
    (continuousAt_const.sub (s.off_cont j)).smul continuousAt_const
  let t : FrozenRegisters raw x₀ p₀ := {
    forms := s.slope j :: s.forms
    base := fun p => s.base p + move p
    base_at := by simp [move, s.base_at]
    base_cont := s.base_cont.add hmove
    slope := s.slope
    offset := fun i p => s.slope i (move p) + s.offset i p
    off_cont := fun i => ((s.slope i).continuous_of_finiteDimensional.continuousAt.comp hmove).add
      (s.off_cont i)
    value := by
      intro p D hD i
      have hv : unseen s.forms (move p + D) := by
        intro a ha
        simp [move, he0 a ha, hD a (by simp [ha])]
      rw [add_assoc, s.value _ _ hv, map_add]
      ac_rfl }
  refine ⟨t, rfl, rfl, ?_⟩
  intro p D hD
  rw [t.value _ _ hD, s.center]
  have hD0 := hD (s.slope j) (by simp [t])
  simp [t, hD0, move, he]

/-- The hypotheses needed at the chosen regular execution point. -/
def regularInstruction (ins : ScalarInstruction ℝ X P) (saved : Nat → ℝ) (p₀ : P) : Prop :=
  match ins with
  | .affine _ bias _ _ _ _ => ContinuousAt bias p₀
  | .binary op _ b => op = (· * ·) ∨ (op = (· / ·) ∧ saved b ≠ 0)

private def nextRegisters (ins : ScalarInstruction ℝ X P) (raw : X → P → Nat → ℝ) :=
  fun x p => ins.execute x p (raw x p)

private def pushWire {α : Type*} (a : α) (xs : Nat → α) : Nat → α
  | 0 => a
  | i + 1 => xs i

private def FrozenRegisters.push (s : FrozenRegisters raw x₀ p₀)
    (ins : ScalarInstruction ℝ X P) (a : MatrixForm X) (c : P → ℝ)
    (hc : ContinuousAt c p₀)
    (h : ∀ p d, unseen s.forms d →
      nextRegisters ins raw (s.base p+d) p 0 = a d + c p) :
    FrozenRegisters (nextRegisters ins raw) x₀ p₀ where
  forms := s.forms
  base := s.base
  base_at := s.base_at
  base_cont := s.base_cont
  slope := pushWire a s.slope
  offset := pushWire c s.offset
  off_cont := by intro i; cases i with | zero => exact hc | succ i => exact s.off_cont i
  value := by
    intro p d hd i
    cases i with
    | zero => exact h p d hd
    | succ i => cases ins <;> exact s.value p d hd i

private def binaryOp (divide : Bool) (a b : ℝ) : ℝ :=
  if divide then a / b else a * b

private theorem binaryOp_scale (divide : Bool) (a b : ℝ) :
    binaryOp divide a b = (if divide then b⁻¹ else b) * a := by
  cases divide <;> simp [binaryOp, div_eq_mul_inv, mul_comm]

private theorem binaryOp_cont (divide : Bool) {a b : P → ℝ}
    (ha : ContinuousAt a p₀) (hb : ContinuousAt b p₀) (hn : divide = true → b p₀ ≠ 0) :
    ContinuousAt (fun p => binaryOp divide (a p) (b p)) p₀ := by
  cases divide
  · exact ha.mul hb
  · exact ha.div hb (hn rfl)

private theorem FrozenRegisters.binary (s : FrozenRegisters raw x₀ p₀) (divide : Bool)
    (i j : Nat) (hn : divide = true → raw x₀ p₀ j ≠ 0) :
    ∃ t : FrozenRegisters (nextRegisters (.binary (binaryOp divide) i j) raw) x₀ p₀,
      t.forms.length ≤ s.forms.length + 1 := by
  classical
  let op := binaryOp divide
  let ins : ScalarInstruction ℝ X P := .binary op i j
  by_cases hb : ∃ d, unseen s.forms d ∧ s.slope j d ≠ 0
  · obtain ⟨d, hd, hnz⟩ := hb
    obtain ⟨t, ht, _, hfix⟩ := s.freeze j d hd hnz
    let k := if divide then (raw x₀ p₀ j)⁻¹ else raw x₀ p₀ j
    let result := t.push ins (k • t.slope i) (fun p => k * t.offset i p)
      (continuousAt_const.mul (t.off_cont i)) (by
        intro p D hD
        change binaryOp divide (raw _ p i) (raw _ p j) = _
        rw [hfix _ _ hD, t.value _ _ hD i, binaryOp_scale]
        cases divide <;> simp [k, mul_add])
    exact ⟨result, by simp [result, FrozenRegisters.push, ht]⟩
  · have hb0 : ∀ d, unseen s.forms d → s.slope j d = 0 := by
      intro d hd; by_contra h; exact hb ⟨d, hd, h⟩
    by_cases ha : ∃ d, unseen s.forms d ∧ s.slope i d ≠ 0
    · obtain ⟨d, hd, h⟩ := ha
      obtain ⟨t, ht, hlin, hfix⟩ := s.freeze i d hd h
      have hz : ∀ D, unseen t.forms D → t.slope j D = 0 := by
        intro D hD
        rw [hlin]
        exact hb0 D (fun a ha => hD a (by simp [ht, ha]))
      let result := t.push ins 0 (fun p => binaryOp divide (raw x₀ p₀ i) (t.offset j p))
        (binaryOp_cont divide continuousAt_const (t.off_cont j)
          (by intro hv; rw [← t.center]; exact hn hv)) (by
            intro p D hD
            change binaryOp divide (raw _ p i) (raw _ p j) = _
            rw [hfix _ _ hD, t.value _ _ hD j, hz D hD]
            simp)
      exact ⟨result, by simp [result, FrozenRegisters.push, ht]⟩
    · have ha0 : ∀ d, unseen s.forms d → s.slope i d = 0 := by
        intro d hd; by_contra h; exact ha ⟨d, hd, h⟩
      let result := s.push ins 0 (fun p => binaryOp divide (s.offset i p) (s.offset j p))
        (binaryOp_cont divide (s.off_cont i) (s.off_cont j)
          (by intro hv; rw [← s.center]; exact hn hv)) (by
            intro p D hD
            change binaryOp divide (raw _ p i) (raw _ p j) = _
            rw [s.value _ _ hD i, s.value _ _ hD j, ha0 D hD, hb0 D hD]
            simp)
      exact ⟨result, Nat.le_succ _⟩

private theorem FrozenRegisters.advance (s : FrozenRegisters raw x₀ p₀)
    (ins : ScalarInstruction ℝ X P) (hr : regularInstruction ins (raw x₀ p₀) p₀) :
    ∃ t : FrozenRegisters (nextRegisters ins raw) x₀ p₀,
      t.forms.length ≤ s.forms.length + ins.cost := by
  cases ins with
  | affine a b k l i j =>
    let ins : ScalarInstruction ℝ X P := .affine a b k l i j
    let f := a + k • s.slope i + l • s.slope j
    let c := fun p => a (s.base p) + b p + k * s.offset i p + l * s.offset j p
    have hb : ContinuousAt b p₀ := hr
    have hab : ContinuousAt (fun p => a (s.base p) + b p) p₀ :=
      (a.continuous_of_finiteDimensional.continuousAt.comp s.base_cont).add hb
    have hc : ContinuousAt c p₀ :=
      (hab.add (continuousAt_const.mul (s.off_cont i))).add (continuousAt_const.mul (s.off_cont j))
    let result := s.push ins f c hc (by
      intro p D hD
      change a (s.base p + D) + b p + k * raw _ p i + l * raw _ p j = _
      rw [s.value _ _ hD i, s.value _ _ hD j]
      simp only [f, c, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_add]
      ring)
    exact ⟨result, Nat.le_refl _⟩
  | binary op i j =>
    rcases hr with h | ⟨h, hn⟩
    · subst op
      exact s.binary false i j (by simp)
    · subst op
      exact s.binary true i j (fun _ => hn)

/-- Regularity refers only to the specified execution point. Matrix-independent
biases must be continuous there and every division there must have nonzero divisor. -/
def regularRun (p₀ : P) : List (ScalarInstruction ℝ X P) → (Nat → ℝ) → X → Prop
  | [], _, _ => True
  | ins :: tail, saved, x₀ =>
    regularInstruction ins saved p₀ ∧ regularRun p₀ tail (ins.execute x₀ p₀ saved) x₀

private def finish (code : List (ScalarInstruction ℝ X P)) (raw : X → P → Nat → ℝ)
    (x : X) (p : P) : Nat → ℝ :=
  code.foldl (fun saved ins => ins.execute x p saved) (raw x p)

private theorem FrozenRegisters.finish (s : FrozenRegisters raw x₀ p₀)
    (code : List (ScalarInstruction ℝ X P)) (hr : regularRun p₀ code (raw x₀ p₀) x₀) :
    ∃ t : FrozenRegisters (LPBounds.finish code raw) x₀ p₀,
      t.forms.length ≤ s.forms.length + binaryCost code := by
  induction code generalizing raw with
  | nil => exact ⟨s, Nat.le_refl _⟩
  | cons ins tail ih =>
    obtain ⟨a, ha⟩ := s.advance ins hr.1
    obtain ⟨t, ht⟩ := ih a hr.2
    refine ⟨t, ?_⟩
    simp only [binaryCost, List.map_cons, List.sum_cons]
    change t.forms.length ≤ s.forms.length + (ins.cost + binaryCost tail)
    omega

private def initialFrozen (x₀ : X) (p₀ : P) :
    FrozenRegisters (fun (_ : X) (_ : P) (_ : Nat) => (0 : ℝ)) x₀ p₀ where
  forms := []
  base := fun _ => x₀
  base_at := rfl
  base_cont := continuousAt_const
  slope := fun _ => 0
  offset := fun _ _ => 0
  off_cont := fun _ => continuousAt_const
  value := by simp

/-- One vanishing matrix form per charged multiplication or division suffices
to keep all register outputs affine in the common surviving direction space.
The new origin depends continuously on context at the execution point. -/
theorem freeze_register_program (code : List (ScalarInstruction ℝ X P)) (out : Nat)
    (x₀ : X) (p₀ : P) (hr : regularRun p₀ code (fun _ => 0) x₀) :
    ∃ (forms : List (MatrixForm X)) (base : P → X) (a : MatrixForm X),
      forms.length ≤ binaryCost code ∧ base p₀ = x₀ ∧ ContinuousAt base p₀ ∧
      ∀ p D, unseen forms D →
        registerOutput code out (base p + D) p = registerOutput code out (base p) p + a D := by
  obtain ⟨s, hs⟩ := (initialFrozen x₀ p₀).finish code hr
  refine ⟨s.forms, s.base, s.slope out, by simpa [initialFrozen] using hs, s.base_at,
    s.base_cont, ?_⟩
  intro p D hD
  have h := s.value p D hD out
  have hzero := s.value p 0 (by intro a ha; exact map_zero a) out
  change registerOutput code out (s.base p + D) p = s.slope out D + s.offset out p at h
  change registerOutput code out (s.base p + 0) p = s.slope out 0 + s.offset out p at hzero
  simp only [add_zero, map_zero, zero_add] at hzero
  rw [h, hzero, add_comm]

/-- A regular ordinary arithmetic program computing the trilinear value near
one input uses at least one multiplication or division per matrix entry. -/
theorem regular_register_pairing_lower {m n : Nat}
    (code : List (ScalarInstruction ℝ (Fin m × Fin n → ℝ) ((Fin m → ℝ) × (Fin n → ℝ))))
    (out : Nat) (x₀ : Fin m × Fin n → ℝ) (p₀ : (Fin m → ℝ) × (Fin n → ℝ))
    (hr : regularRun p₀ code (fun _ => 0) x₀)
    (h : ∀ᶠ z in 𝓝 (x₀,p₀), registerOutput code out z.1 z.2 =
      matrixPairing z.1 z.2.1 z.2.2) : m * n ≤ binaryCost code := by
  obtain ⟨forms, base, a, hlen, hb, hc, hshift⟩ := freeze_register_program code out x₀ p₀ hr
  let F := fun i : Fin forms.length => forms[i.val]
  let V := LinearMap.ker (LinearMap.pi F)
  have hv : ∀ D ∈ V, unseen forms D := by
    intro D hD b hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact congrFun (LinearMap.mem_ker.mp hD) (⟨i,hi⟩ : Fin forms.length)
  have hbot := movingFiber_eq_bot V base p₀ hc (registerOutput code out) a
    (by simpa [hb] using h) (fun D hD => .of_forall (fun p => hshift p D (hv D hD)))
  apply Nat.le_trans _ hlen
  have hdim := matrixChannels_lower_of_annihilates F (by
    intro D hz
    have hD : D ∈ V := LinearMap.mem_ker.mpr (funext hz)
    simpa [hbot] using hD)
  simpa using hdim

end
end LPBounds
