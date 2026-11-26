import LPBounds.Local
import LPBounds.Circuit
import LPBounds.GeneralLP
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Differential information required by preprocessing

The stored state and the fixed online measurements are shared by all left
and right test vectors. A query-specific decoder may be nonlinear. Only its
differentiability at the encoded base matrix is used. An extra query-independent
additive function of the raw matrix is free.
-/

namespace LPBounds

open Filter Set Topology
open scoped BigOperators

variable {m n k r : ℕ}

private noncomputable def pairingCLM (u : Fin m → ℝ) (v : Fin n → ℝ) :
    MatrixInputs m n →L[ℝ] ℝ :=
  ∑ i, ∑ j, (u i * v j) • ContinuousLinearMap.proj (i, j)

private theorem pairingCLM_apply (u : Fin m → ℝ) (v : Fin n → ℝ) (X : MatrixInputs m n) :
    pairingCLM u v X = matrixPairing X u v := by
  classical
  simp [pairingCLM, matrixPairing, sum_apply, mul_assoc, mul_left_comm, mul_comm]

/-- The joint differential of storage and fixed raw measurements is injective.
Correctness may hold in a different matrix neighborhood for each pair of tests. -/
theorem differential_channels_injective
    (X₀ : MatrixInputs m n) (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ)
    (Su : Set (Fin m → ℝ)) (Sv : Set (Fin n → ℝ))
    (hu : Su ∈ 𝓝 u₀) (hv : Sv ∈ 𝓝 v₀)
    (store : MatrixInputs m n → Fin k → ℝ)
    (measure : MatrixInputs m n →L[ℝ] (Fin r → ℝ))
    (skip : MatrixInputs m n → ℝ)
    (decode : (Fin m → ℝ) → (Fin n → ℝ) → ((Fin k → ℝ) × (Fin r → ℝ)) → ℝ)
    (hstore : DifferentiableAt ℝ store X₀) (hskip : DifferentiableAt ℝ skip X₀)
    (hdecode : ∀ u ∈ Su, ∀ v ∈ Sv, DifferentiableAt ℝ (decode u v) (store X₀, measure X₀))
    (hcorrect : ∀ u ∈ Su, ∀ v ∈ Sv, ∀ᶠ X in 𝓝 X₀,
      matrixPairing X u v = skip X + decode u v (store X, measure X)) :
    Function.Injective (((fderiv ℝ store X₀).prod measure) : MatrixInputs m n →L[ℝ] _) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro D hD
  apply matrixPairing_zero_of_constant_on_nhds D u₀ v₀ Su Sv (fderiv ℝ skip X₀ D) hu hv
  intro u hu' v hv'
  have hchain := ((hdecode u hu' v hv').hasFDerivAt.comp X₀
    (hstore.hasFDerivAt.prodMk measure.hasFDerivAt))
  have hout := hskip.hasFDerivAt.add hchain
  have hpair : HasFDerivAt (fun X => matrixPairing X u v) (pairingCLM u v) X₀ := by
    have heq : (fun X => matrixPairing X u v) = ⇑(pairingCLM u v) :=
      funext (fun X => (pairingCLM_apply u v X).symm)
    rw [heq]
    exact (pairingCLM u v).hasFDerivAt
  have hdiff := hpair.unique (hout.congr_of_eventuallyEq (hcorrect u hu' v hv'))
  have heval := congrArg (fun f : MatrixInputs m n →L[ℝ] ℝ => f D) hdiff
  change ((fderiv ℝ store X₀).prod measure) D = 0 at hD
  simpa only [pairingCLM_apply, add_apply,
    ContinuousLinearMap.comp_apply, hD, map_zero, add_zero] using heval

/-- A pointwise version of the storage/measurement tradeoff: redundant tangent
channels incur no credit, even if their scalar arrays are long. -/
theorem preprocessed_rank_lower
    (X₀ : MatrixInputs m n) (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ)
    (Su : Set (Fin m → ℝ)) (Sv : Set (Fin n → ℝ))
    (hu : Su ∈ 𝓝 u₀) (hv : Sv ∈ 𝓝 v₀)
    (store : MatrixInputs m n → Fin k → ℝ)
    (measure : MatrixInputs m n →L[ℝ] (Fin r → ℝ))
    (skip : MatrixInputs m n → ℝ)
    (decode : (Fin m → ℝ) → (Fin n → ℝ) → ((Fin k → ℝ) × (Fin r → ℝ)) → ℝ)
    (hstore : DifferentiableAt ℝ store X₀) (hskip : DifferentiableAt ℝ skip X₀)
    (hdecode : ∀ u ∈ Su, ∀ v ∈ Sv, DifferentiableAt ℝ (decode u v) (store X₀, measure X₀))
    (hcorrect : ∀ u ∈ Su, ∀ v ∈ Sv, ∀ᶠ X in 𝓝 X₀,
      matrixPairing X u v = skip X + decode u v (store X, measure X)) :
    m * n ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ store X₀).toLinearMap) +
      Module.finrank ℝ (LinearMap.range measure.toLinearMap) := by
  have hinj := differential_channels_injective X₀ u₀ v₀ Su Sv hu hv store measure skip
    decode hstore hskip hdecode hcorrect
  let restricted := (fderiv ℝ store X₀).toLinearMap.rangeRestrict.prod
    measure.toLinearMap.rangeRestrict
  have hrest : Function.Injective restricted := by
    intro X Y hXY
    apply hinj
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hXY))
      (congrArg Subtype.val (congrArg Prod.snd hXY))
  simpa [Module.finrank_pi, Module.finrank_prod] using
    LinearMap.finrank_le_finrank_of_injective hrest

/-- In particular, storing `k` differentiable scalar summaries requires at
least `m*n - k` remaining fixed scalar measurements. -/
theorem preprocessed_channel_lower
    (X₀ : MatrixInputs m n) (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ)
    (Su : Set (Fin m → ℝ)) (Sv : Set (Fin n → ℝ))
    (hu : Su ∈ 𝓝 u₀) (hv : Sv ∈ 𝓝 v₀)
    (store : MatrixInputs m n → Fin k → ℝ)
    (measure : MatrixInputs m n →L[ℝ] (Fin r → ℝ))
    (skip : MatrixInputs m n → ℝ)
    (decode : (Fin m → ℝ) → (Fin n → ℝ) → ((Fin k → ℝ) × (Fin r → ℝ)) → ℝ)
    (hstore : DifferentiableAt ℝ store X₀) (hskip : DifferentiableAt ℝ skip X₀)
    (hdecode : ∀ u ∈ Su, ∀ v ∈ Sv, DifferentiableAt ℝ (decode u v) (store X₀, measure X₀))
    (hcorrect : ∀ u ∈ Su, ∀ v ∈ Sv, ∀ᶠ X in 𝓝 X₀,
      matrixPairing X u v = skip X + decode u v (store X, measure X)) :
    m * n ≤ k + r := by
  have hinj := differential_channels_injective X₀ u₀ v₀ Su Sv hu hv store measure skip
    decode hstore hskip hdecode hcorrect
  simpa [Module.finrank_pi, Module.finrank_prod] using
    LinearMap.finrank_le_finrank_of_injective
      (f := ((fderiv ℝ store X₀).prod measure).toLinearMap) hinj


/-- Give an online circuit a precomputed state as part of its ordinary context.
Only the *executed output* is required to be differentiable in this state
at the base matrix; regular arithmetic circuits satisfy this condition. -/
theorem preprocessed_circuit_lower {g : ℕ}
    (X₀ : MatrixInputs m n) (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ)
    (Su : Set (Fin m → ℝ)) (Sv : Set (Fin n → ℝ))
    (hu : Su ∈ 𝓝 u₀) (hv : Sv ∈ 𝓝 v₀)
    (store : MatrixInputs m n → Fin k → ℝ)
    (gates : Fin g → SharedGate ℝ (MatrixInputs m n)
      ((Fin k → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)))
    (out : AffinePort ℝ (MatrixInputs m n)
      ((Fin k → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)))
    (hstore : DifferentiableAt ℝ store X₀)
    (hdecode : ∀ u ∈ Su, ∀ v ∈ Sv, DifferentiableAt ℝ
      (fun state => evalCircuit gates out X₀ (state, u, v)) (store X₀))
    (hcorrect : ∀ u ∈ Su, ∀ v ∈ Sv, ∀ᶠ X in 𝓝 X₀,
      matrixPairing X u v = evalCircuit gates out X (store X, u, v)) :
    m * n ≤ k + 2 * g := by
  classical
  let forms : Fin k ⊕ (Fin g × Bool) → MatrixInputs m n →ₗ[ℝ] ℝ :=
    Sum.elim (fun a => (LinearMap.proj a).comp (fderiv ℝ store X₀).toLinearMap)
      (fun ib => ((gates ib.1).arg ib.2).matrixForm)
  have hcount := matrixChannels_lower_of_annihilates forms (by
    intro D hD
    have hstate : fderiv ℝ store X₀ D = 0 := by
      funext i
      exact hD (.inl i)
    have hgates : ∀ i b, ((gates i).arg b).matrixForm D = 0 :=
      fun i b => hD (.inr (i, b))
    apply matrixPairing_zero_of_constant_on_nhds D u₀ v₀ Su Sv (out.matrixForm D) hu hv
    intro u hu' v hv'
    let line := fun t : ℝ => X₀ + t • D
    have line_zero : line 0 = X₀ := by simp [line]
    have hline : HasDerivAt line D 0 := by
      simpa [line] using (((hasDerivAt_id' (0 : ℝ)).smul_const D).const_add X₀)
    have hs := hstore.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline line_zero.symm
    rw [hstate] at hs
    let frozen := fun state => evalCircuit gates out X₀ (state, u, v)
    have hfrozen : DifferentiableAt ℝ frozen (store X₀) := hdecode u hu' v hv'
    have hread := hfrozen.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs
      (by change store X₀ = store (line 0); rw [line_zero])
    rw [map_zero] at hread
    have hlinear := (hasDerivAt_id' (0 : ℝ)).mul_const (out.matrixForm D)
    have htarget := (pairingCLM u v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline line_zero.symm
    have heq :
        (fun t => pairingCLM u v (line t)) =ᶠ[𝓝 0]
        (fun t => frozen (store (line t)) + t * out.matrixForm D) := by
      have hout := hline.continuousAt.tendsto
      rw [line_zero] at hout
      filter_upwards [hout.eventually (hcorrect u hu' v hv')] with t ht
      rw [pairingCLM_apply, ht]
      change evalCircuit gates out (X₀ + t • D) _ =
        evalCircuit gates out X₀ _ + t * out.matrixForm D
      rw [evalCircuit_add_of_annihilates gates out X₀ (t • D) _ (fun i b => by
        rw [map_smul, hgates, smul_zero]), map_smul, smul_eq_mul]
    have hout : HasDerivAt (fun t => frozen (store (line t)) + t * out.matrixForm D)
        (out.matrixForm D) 0 := by
      simpa [Function.comp_def, Pi.add_def] using hread.add hlinear
    simpa only [pairingCLM_apply] using htarget.unique (hout.congr_of_eventuallyEq heq))
  simpa [Nat.mul_comm] using hcount


/-- Lower bound stated using the optimal objective rather than its closed form. -/
theorem preprocessed_layeredLP_gate_lower {g : ℕ}
    (X₀ : MatrixInputs m n) (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ)
    (Su : Set (Fin m → ℝ)) (Sv : Set (Fin n → ℝ))
    (hu : Su ∈ 𝓝 u₀) (hv : Sv ∈ 𝓝 v₀)
    (store : MatrixInputs m n → Fin k → ℝ)
    (gates : Fin g → SharedGate ℝ (MatrixInputs m n)
      ((Fin k → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)))
    (out : AffinePort ℝ (MatrixInputs m n)
      ((Fin k → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)))
    (hstore : DifferentiableAt ℝ store X₀)
    (hdecode : ∀ u ∈ Su, ∀ v ∈ Sv, DifferentiableAt ℝ
      (fun state => evalCircuit gates out X₀ (state, u, v)) (store X₀))
    (hsolve : ∀ u ∈ Su, ∀ v ∈ Sv, ∀ᶠ X in 𝓝 X₀,
      (X, u, v) ∈ positiveData m n ∧ IsGreatest (objectiveValues (X, u, v))
        (evalCircuit gates out X (store X, u, v))) :
    m * n ≤ k + 2 * g := by
  apply preprocessed_circuit_lower X₀ u₀ v₀ Su Sv hu hv store gates out hstore hdecode
  intro u hu' v hv'
  filter_upwards [hsolve u hu' v hv'] with X hX
  exact (layeredLP_optimum (X, u, v) hX.1).unique hX.2


/-- At a fixed query, affine-instruction context reads must be differentiable
in the stored state. Charged arithmetic instructions may multiply or divide
by a value that is nonzero on this trace. -/
def StorageTraceRegular {State X : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]
    [AddCommGroup X] [Module ℝ X] {P : Type*}
    (x : X) (context : State → P) (s₀ : State) :
    List (ScalarInstruction ℝ X P) → (Nat → ℝ) → Prop
  | [], _ => True
  | ins :: tail, saved =>
      (match ins with
      | .affine _ bias _ _ _ _ => DifferentiableAt ℝ (bias ∘ context) s₀
      | .binary op _ b => op = (· * ·) ∨ (op = (· / ·) ∧ saved b ≠ 0)) ∧
      StorageTraceRegular x context s₀ tail (ins.execute x (context s₀) saved)

private theorem fold_differentiable_of_regular
    {State X : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]
    [AddCommGroup X] [Module ℝ X] {P : Type*}
    (x : X) (context : State → P) (s₀ : State)
    (code : List (ScalarInstruction ℝ X P)) (saved : State → Nat → ℝ)
    (hsaved : ∀ j, DifferentiableAt ℝ (fun s => saved s j) s₀)
    (hr : StorageTraceRegular x context s₀ code (saved s₀)) :
    ∀ j, DifferentiableAt ℝ (fun s => code.foldl
      (fun rs ins => ins.execute x (context s) rs) (saved s) j) s₀ := by
  induction code generalizing saved with
  | nil => exact hsaved
  | cons ins tail ih =>
    apply ih (fun s => ins.execute x (context s) (saved s)) _ hr.2
    intro j
    cases j with
    | succ j => cases ins <;> exact hsaved j
    | zero =>
      cases ins with
      | affine mat bias ca cb a b =>
        have hbias : DifferentiableAt ℝ (bias ∘ context) s₀ := hr.1
        exact (((differentiableAt_const _).add hbias).add
          ((hsaved a).const_mul ca)).add ((hsaved b).const_mul cb)
      | binary op a b =>
        rcases hr.1 with hmul | ⟨hdiv, hne⟩
        · subst op; exact (hsaved a).mul (hsaved b)
        · subst op
          change DifferentiableAt ℝ (fun s => saved s a / saved s b) s₀
          simp only [div_eq_mul_inv]
          exact (hsaved a).mul ((hasDerivAt_inv hne).differentiableAt.comp s₀ (hsaved b))

/-- Differentiability of a regular frozen online trace is a consequence of its
individual arithmetic instructions and does not need to be postulated. -/
theorem registerOutput_differentiable_of_regular
    {State X : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]
    [AddCommGroup X] [Module ℝ X] {P : Type*}
    (x : X) (context : State → P) (s₀ : State)
    (code : List (ScalarInstruction ℝ X P)) (output : Nat)
    (hr : StorageTraceRegular x context s₀ code (fun _ => 0)) :
    DifferentiableAt ℝ (fun s => registerOutput code output x (context s)) s₀ :=
  fold_differentiable_of_regular x context s₀ code (fun _ _ => 0)
    (fun _ => differentiableAt_const _) hr output

/-- The LP bound for register code, with a per-instruction regularity check
in place of a differentiability assumption about the entire decoder. -/
theorem preprocessed_layeredLP_register_lower
    (X₀ : MatrixInputs m n) (u₀ : Fin m → ℝ) (v₀ : Fin n → ℝ)
    (Su : Set (Fin m → ℝ)) (Sv : Set (Fin n → ℝ))
    (hu : Su ∈ 𝓝 u₀) (hv : Sv ∈ 𝓝 v₀)
    (store : MatrixInputs m n → Fin k → ℝ)
    (code : List (ScalarInstruction ℝ (MatrixInputs m n)
      ((Fin k → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)))) (output : Nat)
    (hstore : DifferentiableAt ℝ store X₀)
    (hregular : ∀ u ∈ Su, ∀ v ∈ Sv, StorageTraceRegular X₀ (fun s => (s, u, v))
      (store X₀) code (fun _ => 0))
    (hsolve : ∀ u ∈ Su, ∀ v ∈ Sv, ∀ᶠ X in 𝓝 X₀,
      (X, u, v) ∈ positiveData m n ∧ IsGreatest (objectiveValues (X, u, v))
        (registerOutput code output X (store X, u, v))) :
    m * n ≤ k + 2 * binaryCost code := by
  obtain ⟨gates, port, hcompile⟩ := normalize_register_program code output
  apply preprocessed_layeredLP_gate_lower X₀ u₀ v₀ Su Sv hu hv store gates port hstore
  · intro u hu' v hv'
    simpa only [hcompile] using
      registerOutput_differentiable_of_regular X₀ (fun s => (s, u, v)) (store X₀)
        code output (hregular u hu' v hv')
  · simpa only [hcompile] using hsolve


/-- Comparisons and pointwise-finite branching may precede the register phase.
The lower bound occurs on one open set attaining one actual terminating trace.
All regularity checks concern only executed instructions on positive inputs. -/
theorem preprocessed_layeredLP_terminating_lower {σ L : Type*}
    (step : σ → TerminalStep (LPData m n) σ L) (start : σ)
    (store : MatrixInputs m n → Fin k → ℝ)
    (code : L → List (ScalarInstruction ℝ (MatrixInputs m n)
      ((Fin k → ℝ) × (Fin m → ℝ) × (Fin n → ℝ)))) (output : L → Nat)
    (hstore : ∀ X : MatrixInputs m n, (∀ a, 0 < X a) → DifferentiableAt ℝ store X)
    (hterm : ∀ d ∈ positiveData m n, ∃ t p, runFor step t start d = some p)
    (hregular : ∀ d ∈ positiveData m n, ∀ t p, runFor step t start d = some p →
      StorageTraceRegular d.1 (fun s => (s, d.2.1, d.2.2)) (store d.1) (code p) (fun _ => 0))
    (hsolve : ∀ d ∈ positiveData m n, ∀ t p, runFor step t start d = some p →
      IsGreatest (objectiveValues d) (registerOutput (code p) (output p) d.1 (store d.1, d.2))) :
    ∃ (t : ℕ) (p : L) (V : Set (LPData m n)), IsOpen V ∧ V.Nonempty ∧
      V ⊆ positiveData m n ∧ (∀ d ∈ V, runFor step t start d = some p) ∧
      m * n ≤ k + 2 * binaryCost (code p) := by
  obtain ⟨t, p, V, hop, hne, hpos, hpath⟩ :=
    exists_open_terminal_run_of_traces step start positiveData_isOpen positiveData_nonempty hterm
  refine ⟨t, p, V, hop, hne, hpos, hpath, ?_⟩
  obtain ⟨⟨X₀, u₀, v₀⟩, hx₀⟩ := hne
  obtain ⟨SX, hX, Suv, huv, hrect₁⟩ := mem_nhds_prod_iff.mp (hop.mem_nhds hx₀)
  obtain ⟨Su, hu, Sv, hv, hrect₂⟩ := mem_nhds_prod_iff.mp huv
  have hrect : ∀ {X u v}, X ∈ SX → u ∈ Su → v ∈ Sv → (X, u, v) ∈ V :=
    fun hx hu' hv' => hrect₁ ⟨hx, hrect₂ ⟨hu', hv'⟩⟩
  apply preprocessed_layeredLP_register_lower X₀ u₀ v₀ Su Sv hu hv store (code p)
    (output p) (hstore X₀ (hpos hx₀).1)
  · intro u hu' v hv'
    have hd := hrect (mem_of_mem_nhds hX) hu' hv'
    exact hregular (X₀, u, v) (hpos hd) t p (hpath _ hd)
  · intro u hu' v hv'
    filter_upwards [hX] with X hx
    have hd := hrect hx hu' hv'
    exact ⟨hpos hd, hsolve (X, u, v) (hpos hd) t p (hpath _ hd)⟩

end LPBounds
