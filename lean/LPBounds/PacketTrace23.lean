import LPBounds.SharedDemand23

/-! A finite ordinary investment trace acts on every potential atom. A
geometrically impossible box can be discarded. All atoms in an unsplit
product of scalar leaves follow the same choices and unit payouts. -/

namespace LPBounds

def packet23Compare (x threshold : ℤ) : ℤ :=
  if x < threshold then -1 else if x = threshold then 0 else 1

/-- Registering the exact threshold isolates equality. An old interval that
survives intact is either wholly to one side or already a singleton. -/
theorem packet23_same_comparison (lo hi cut x y : ℤ)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi)
    (uncut : cut < lo ∨ hi < cut ∨ lo = hi) :
    packet23Compare x cut = packet23Compare y cut := by
  unfold packet23Compare
  rcases uncut with h | h | h
  · simp [show ¬x < cut by omega, show ¬y < cut by omega,
      show x ≠ cut by omega, show y ≠ cut by omega]
  · simp [show x < cut by omega, show y < cut by omega]
  · have : x = y := by omega
    rw [this]

inductive Packet23Trace (E : Type*) where
  | unit
  | discard (event : E) (rest : Packet23Trace E)
  | settle (event : E) (share : ℝ) (ordinaryChild : Packet23Trace E)
  | next (left right : Packet23Trace E)

def packet23Value {E : Type*} (alive : E → Bool) (pay : E → ℝ) :
    Packet23Trace E → ℝ
  | .unit => 1
  | .discard e t => if alive e then packet23Value alive pay t else 0
  | .settle e c t => (1-c)*pay e + c*packet23Value alive pay t
  | .next a b => packet23Value alive pay a * packet23Value alive pay b

/-- Equal comparison and feasibility signatures preserve the full return
through every funded subtree and sequential probe. -/
theorem packet23_trace_congr {E D : Type*} (program : Packet23Trace E)
    (s t : E → D) (same : ∀ e, s e = t e)
    (alive : E → D → Bool) (pay : E → D → ℝ) :
    packet23Value (fun e => alive e (s e)) (fun e => pay e (s e)) program =
    packet23Value (fun e => alive e (t e)) (fun e => pay e (t e)) program := by
  have hst := funext same
  rw [hst]

/-- Stable scalar intervals give a common trace on a physically nonempty
product, including an atom that does not itself encode a menu. -/
theorem packet23_stable_trace {I E : Type*} (lo hi x y : I → ℤ) (cut : E → I → ℤ)
    (hx : ∀ i, lo i ≤ x i ∧ x i ≤ hi i) (hy : ∀ i, lo i ≤ y i ∧ y i ≤ hi i)
    (hs : ∀ e i, cut e i < lo i ∨ hi i < cut e i ∨ lo i = hi i)
    (program : Packet23Trace E) (alive : E → (I → ℤ) → Bool) (pay : E → (I → ℤ) → ℝ) :
    let sx := fun e i => packet23Compare (x i) (cut e i)
    let sy := fun e i => packet23Compare (y i) (cut e i)
    packet23Value (fun e => alive e (sx e)) (fun e => pay e (sx e)) program =
    packet23Value (fun e => alive e (sy e)) (fun e => pay e (sy e)) program := by
  apply packet23_trace_congr
  intro e
  funext i
  exact packet23_same_comparison _ _ _ _ _ (hx i) (hy i) (hs e i)

/-- Sum over every latent atom in the surviving product. The number of
physically realizable atoms in it never enters the lower bound. -/
theorem packet23_frozen_return {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (w : ∀ i, X i → ℝ) (L : ℝ)
    (leafMass : ∀ i, ∑ u, w i u = 1/L) (ret : (∀ i, X i) → ℝ)
    (trueRet : ℝ) (stable : ∀ x, ret x = trueRet) :
    (∑ x : ∀ i, X i, (∏ i, w i (x i))*ret x) = (1/L)^Fintype.card I * trueRet := by
  simp_rw [stable]
  rw [← Finset.sum_mul, ← Fintype.prod_sum]
  simp [leafMass]

end LPBounds
