import LPBounds.Elimination

/-!
# Continuity on the regular execution domain

At a regular input each affine bias is continuous at the current parameter,
and divisions read nonzero divisors. With globally continuous biases the
regular inputs form an open set, even if some inputs make a divisor vanish.
-/

namespace LPBounds

open Filter Set Topology

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace P]

/-- Only an affine instruction has a context-dependent bias. -/
def continuousBias (ins : ScalarInstruction ℝ X P) : Prop :=
  match ins with
  | .affine _ bias _ _ _ _ => Continuous bias
  | .binary .. => True

/-- Every affine bias appearing in the code is continuous. -/
def continuousBiases (code : List (ScalarInstruction ℝ X P)) : Prop :=
  ∀ ins ∈ code, continuousBias ins

private theorem execute_continuousAt (ins : ScalarInstruction ℝ X P)
    (saved : X × P → Nat → ℝ) (z : X × P)
    (hs : ∀ i, ContinuousAt (fun y => saved y i) z)
    (hr : regularInstruction ins (saved z) z.2) (k : Nat) :
    ContinuousAt (fun y : X × P => ins.execute y.1 y.2 (saved y) k) z := by
  cases k with
  | succ k => cases ins <;> exact hs k
  | zero =>
    cases ins with
    | affine matrix bias ca cb i j =>
      have hb : ContinuousAt bias z.2 := hr
      exact ((((matrix.continuous_of_finiteDimensional.comp continuous_fst).continuousAt.add
        (hb.comp continuous_snd.continuousAt)).add (continuousAt_const.mul (hs i))).add
        (continuousAt_const.mul (hs j)))
    | binary op i j =>
      rcases hr with hm | ⟨hd, hn⟩
      · subst op
        exact (hs i).mul (hs j)
      · subst op
        exact (hs i).div (hs j) hn

private theorem run_continuousAt (code : List (ScalarInstruction ℝ X P))
    (saved : X × P → Nat → ℝ) (z : X × P)
    (hs : ∀ i, ContinuousAt (fun y => saved y i) z)
    (hr : regularRun z.2 code (saved z) z.1) (out : Nat) :
    ContinuousAt
      (fun y : X × P => code.foldl (fun prev ins => ins.execute y.1 y.2 prev) (saved y) out) z := by
  induction code generalizing saved with
  | nil => exact hs out
  | cons ins tail ih =>
    exact ih (fun y => ins.execute y.1 y.2 (saved y))
      (execute_continuousAt ins saved z hs hr.1) hr.2

/-- A regular run's output is continuous at that input. Biases need only be
continuous at the given point for this conclusion. -/
theorem regular_register_continuousAt (code : List (ScalarInstruction ℝ X P))
    (out : Nat) (z : X × P) (hr : regularRun z.2 code (fun _ => 0) z.1) :
    ContinuousAt (fun y : X × P => registerOutput code out y.1 y.2) z :=
  run_continuousAt code (fun _ _ => 0) z (fun _ => continuousAt_const) hr out

theorem regular_register_continuousOn (code : List (ScalarInstruction ℝ X P)) (out : Nat) :
    ContinuousOn (fun z : X × P => registerOutput code out z.1 z.2)
      {z | regularRun z.2 code (fun _ => 0) z.1} :=
  fun z hz => (regular_register_continuousAt code out z hz).continuousWithinAt

omit [FiniteDimensional ℝ X] in
private theorem instruction_eventually_regular (ins : ScalarInstruction ℝ X P)
    (saved : X × P → Nat → ℝ) (z : X × P)
    (hs : ∀ i, ContinuousAt (fun y => saved y i) z)
    (hb : continuousBias ins) (hr : regularInstruction ins (saved z) z.2) :
    ∀ᶠ y in 𝓝 z, regularInstruction ins (saved y) y.2 := by
  cases ins with
  | affine matrix bias ca cb i j =>
    have hb' : Continuous bias := hb
    exact .of_forall (fun _ => hb'.continuousAt)
  | binary op i j =>
    rcases hr with hm | ⟨hd, hn⟩
    · exact .of_forall (fun _ => Or.inl hm)
    · exact ((hs j).eventually_ne hn).mono (fun _ he => Or.inr ⟨hd, he⟩)

private theorem run_eventually_regular (code : List (ScalarInstruction ℝ X P))
    (saved : X × P → Nat → ℝ) (z : X × P)
    (hs : ∀ i, ContinuousAt (fun y => saved y i) z)
    (hb : continuousBiases code) (hr : regularRun z.2 code (saved z) z.1) :
    ∀ᶠ y in 𝓝 z, regularRun y.2 code (saved y) y.1 := by
  induction code generalizing saved with
  | nil => exact .of_forall (fun _ => trivial)
  | cons ins tail ih =>
    have hi := instruction_eventually_regular ins saved z hs (hb ins (by simp)) hr.1
    have ht := ih (fun y => ins.execute y.1 y.2 (saved y))
      (execute_continuousAt ins saved z hs hr.1) (fun a ha => hb a (by simp [ha])) hr.2
    exact hi.and ht

/-- The regular execution domain is open for code with continuous affine biases. -/
theorem regular_register_isOpen (code : List (ScalarInstruction ℝ X P))
    (hb : continuousBiases code) :
    IsOpen {z : X × P | regularRun z.2 code (fun _ => 0) z.1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact run_eventually_regular code (fun _ _ => 0) z (fun _ => continuousAt_const) hb hz

end LPBounds
