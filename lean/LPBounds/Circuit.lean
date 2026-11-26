import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic

/-!
# Matrix information used by a scalar straight-line computation

A port has a fixed linear part in the distinguished matrix input. Its
remaining part may be an arbitrary function of the other inputs and of every
nonlinear result that has already been stored. Each charged binary gate
creates one new shared register. Translation of the matrix input through the
common kernel of all operand forms leaves the complete register history
unchanged. The final free port can change only by its own matrix form.
-/

namespace LPBounds

universe u v w

variable (K : Type u) (X : Type v) (P : Type w)
  [Field K] [AddCommGroup X] [Module K X]

/-- Free port between charged gates. Arbitrary dependence on the context and
on old register values includes all ordinary affine combinations. -/
structure AffinePort where
  matrixForm : X →ₗ[K] K
  offset : P → List K → K

/-- A binary gate writes one shared scalar. Taking multiplication or totalized
field division here recovers the usual operations on their regular domains. -/
structure SharedGate where
  arg : Bool → AffinePort K X P
  op : K → K → K

variable {K X P}

def AffinePort.read (port : AffinePort K X P) (x : X) (p : P)
    (history : List K) : K :=
  port.matrixForm x + port.offset p history

theorem AffinePort.read_add (port : AffinePort K X P) (x Δ : X) (p : P)
    (history : List K) :
    port.read (x + Δ) p history = port.read x p history + port.matrixForm Δ := by
  simp only [AffinePort.read, map_add, add_right_comm]

def SharedGate.step (gate : SharedGate K X P) (x : X) (p : P)
    (history : List K) : List K :=
  gate.op ((gate.arg false).read x p history) ((gate.arg true).read x p history) :: history

/-- Gates run in topological order; the latest shared result is at the head. -/
def runGates (gates : List (SharedGate K X P)) (x : X) (p : P)
    (history : List K) : List K :=
  gates.foldl (fun saved gate => gate.step x p saved) history

theorem runGates_add_of_annihilates (gates : List (SharedGate K X P)) (x Δ : X)
    (p : P) (history : List K)
    (h : ∀ gate ∈ gates, ∀ b, (gate.arg b).matrixForm Δ = 0) :
    runGates gates (x + Δ) p history = runGates gates x p history := by
  induction gates generalizing history with
  | nil => rfl
  | cons gate tail ih =>
    have hgate : ∀ b, (gate.arg b).matrixForm Δ = 0 :=
      h gate (by simp)
    have htail : ∀ g ∈ tail, ∀ b, (g.arg b).matrixForm Δ = 0 := by
      intro g hg
      exact h g (by simp [hg])
    have hstep : gate.step (x + Δ) p history = gate.step x p history := by
      simp only [SharedGate.step, AffinePort.read_add, hgate, add_zero]
    change runGates tail (x + Δ) p (gate.step (x + Δ) p history) =
      runGates tail x p (gate.step x p history)
    rw [hstep]
    exact ih _ htail

/-- Scalar output after exactly `r` charged gates, with unrestricted fan-out. -/
def evalCircuit {r : Nat} (gates : Fin r → SharedGate K X P)
    (out : AffinePort K X P) (x : X) (p : P) : K :=
  out.read x p (runGates (List.ofFn gates) x p [])

/-- Every matrix translation unseen by both inputs of all charged gates
changes the output by a fixed, context-independent linear form. -/
theorem evalCircuit_add_of_annihilates {r : Nat} (gates : Fin r → SharedGate K X P)
    (out : AffinePort K X P) (x Δ : X) (p : P)
    (h : ∀ i b, ((gates i).arg b).matrixForm Δ = 0) :
    evalCircuit gates out (x + Δ) p = evalCircuit gates out x p + out.matrixForm Δ := by
  have hs : ∀ g ∈ List.ofFn gates, ∀ b, (g.arg b).matrixForm Δ = 0 := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact h i
  simp only [evalCircuit, runGates_add_of_annihilates _ x Δ p [] hs, AffinePort.read_add]

/-! ## Normalizing an ordinary register program

Instruction indices are relative to the latest result. Initially all registers
are zero. A free instruction can read a matrix linear form, read the context,
and add constant multiples of two earlier results. In particular it implements
input, constant, copy, add, subtract, and multiplication by a fixed scalar.
A binary instruction can apply field multiplication, field division, or any
specified binary operation. The evaluator and compiler both preserve fan-out.
-/

variable (K X P)

inductive ScalarInstruction where
  | affine (matrix : X →ₗ[K] K) (bias : P → K) (ca cb : K) (a b : Nat)
  | binary (op : K → K → K) (a b : Nat)

variable {K X P}

def ScalarInstruction.cost (ins : ScalarInstruction K X P) : Nat :=
  match ins with
  | .affine .. => 0
  | .binary .. => 1

private def push {α : Type*} (value : α) (saved : Nat → α) : Nat → α
  | 0 => value
  | i + 1 => saved i

def ScalarInstruction.execute (ins : ScalarInstruction K X P) (x : X) (p : P)
    (saved : Nat → K) : Nat → K :=
  match ins with
  | .affine matrix bias ca cb a b =>
    push (matrix x + bias p + ca * saved a + cb * saved b) saved
  | .binary op a b => push (op (saved a) (saved b)) saved

variable (K X P)

structure CompiledState where
  gates : List (SharedGate K X P)
  wire : Nat → AffinePort K X P

variable {K X P}

def CompiledState.read (s : CompiledState K X P) (x : X) (p : P) (i : Nat) : K :=
  (s.wire i).read x p (runGates s.gates x p [])

private def combine (matrix : X →ₗ[K] K) (bias : P → K) (ca cb : K)
    (a b : AffinePort K X P) : AffinePort K X P where
  matrixForm := matrix + ca • a.matrixForm + cb • b.matrixForm
  offset p saved := bias p + ca * a.offset p saved + cb * b.offset p saved

private theorem read_combine (matrix : X →ₗ[K] K) (bias : P → K) (ca cb : K)
    (a b : AffinePort K X P) (x : X) (p : P) (saved : List K) :
    (combine matrix bias ca cb a b).read x p saved =
      matrix x + bias p + ca * a.read x p saved + cb * b.read x p saved := by
  simp only [AffinePort.read, combine, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_add]
  ac_rfl

private def oldPort (a : AffinePort K X P) : AffinePort K X P where
  matrixForm := a.matrixForm
  offset p saved := a.offset p saved.tail

private def newestPort : AffinePort K X P where
  matrixForm := 0
  offset _ saved := saved.headD 0

def CompiledState.appendInstruction (s : CompiledState K X P)
    (ins : ScalarInstruction K X P) : CompiledState K X P :=
  match ins with
  | .affine matrix bias ca cb a b =>
    { gates := s.gates
      wire := push (combine matrix bias ca cb (s.wire a) (s.wire b)) s.wire }
  | .binary op a b =>
    let gate : SharedGate K X P :=
      { arg := fun flag => if flag then s.wire b else s.wire a, op := op }
    { gates := s.gates ++ [gate]
      wire := push newestPort (fun i => oldPort (s.wire i)) }

theorem CompiledState.read_appendInstruction (s : CompiledState K X P)
    (ins : ScalarInstruction K X P) (x : X) (p : P) :
    (s.appendInstruction ins).read x p = ins.execute x p (s.read x p) := by
  funext i
  cases ins with
  | affine matrix bias ca cb a b =>
    cases i with
    | zero => exact read_combine matrix bias ca cb (s.wire a) (s.wire b) x p _
    | succ i => rfl
  | binary op a b =>
    cases i with
    | zero => simp [appendInstruction, CompiledState.read, ScalarInstruction.execute,
        runGates, List.foldl_append, push, newestPort, AffinePort.read, SharedGate.step]
    | succ i => simp [appendInstruction, CompiledState.read, ScalarInstruction.execute,
        runGates, List.foldl_append, push, oldPort, AffinePort.read, SharedGate.step]

theorem CompiledState.cost_appendInstruction (s : CompiledState K X P)
    (ins : ScalarInstruction K X P) :
    (s.appendInstruction ins).gates.length = s.gates.length + ins.cost := by
  cases ins <;> simp [appendInstruction, ScalarInstruction.cost]

def CompiledState.empty : CompiledState K X P where
  gates := []
  wire _ := { matrixForm := 0, offset := fun _ _ => 0 }

/-- Summed, per-instruction cost counts each binary instruction just once. -/
def binaryCost (code : List (ScalarInstruction K X P)) : Nat :=
  (code.map ScalarInstruction.cost).sum

def registerOutput (code : List (ScalarInstruction K X P)) (out : Nat) (x : X) (p : P) : K :=
  code.foldl (fun saved ins => ins.execute x p saved) (fun _ => 0) out

private theorem normalize_fold (code : List (ScalarInstruction K X P))
    (s : CompiledState K X P) (x : X) (p : P) :
    (code.foldl CompiledState.appendInstruction s).read x p =
      code.foldl (fun saved ins => ins.execute x p saved) (s.read x p) := by
  induction code generalizing s with
  | nil => rfl
  | cons ins tail ih =>
    simp only [List.foldl_cons, ih, CompiledState.read_appendInstruction]

private theorem normalize_cost (code : List (ScalarInstruction K X P))
    (s : CompiledState K X P) :
    (code.foldl CompiledState.appendInstruction s).gates.length =
      s.gates.length + binaryCost code := by
  induction code generalizing s with
  | nil => simp [binaryCost]
  | cons ins tail ih =>
    simp only [List.foldl_cons, ih, CompiledState.cost_appendInstruction, binaryCost,
      List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Executable compiler correctness: an ordinary register program has the
same output as a normalized circuit with exactly its binary-gate count. -/
theorem normalize_register_program (code : List (ScalarInstruction K X P)) (out : Nat) :
    ∃ (gates : Fin (binaryCost code) → SharedGate K X P) (port : AffinePort K X P),
      ∀ (x : X) (p : P), evalCircuit gates port x p = registerOutput code out x p := by
  let s := code.foldl CompiledState.appendInstruction CompiledState.empty
  have hsize : s.gates.length = binaryCost code := by
    simpa [s, CompiledState.empty] using normalize_cost code (CompiledState.empty : CompiledState K X P)
  let gates := fun i : Fin (binaryCost code) => s.gates[i.val]'(by rw [hsize]; exact i.isLt)
  refine ⟨gates, s.wire out, ?_⟩
  intro x p
  have hg : List.ofFn gates = s.gates := by
    apply List.ext_getElem
    · simp [hsize]
    · intros
      simp [gates]
  have hzero : (CompiledState.empty : CompiledState K X P).read x p = fun _ => 0 := by
    funext i
    simp [CompiledState.read, CompiledState.empty, AffinePort.read]
  simpa only [evalCircuit, hg, CompiledState.read, hzero, registerOutput] using
    congrFun (normalize_fold code (CompiledState.empty : CompiledState K X P) x p) out

end LPBounds
