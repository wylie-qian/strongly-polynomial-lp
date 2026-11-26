import LPBounds.Elimination
import LPBounds.GeneralLP

/-!
# An ordinary multiplication program for the layered LP value

Compute the row-wise contraction when there are fewer rows, and the column-wise
contraction otherwise. Every vector read uses exactly one input coordinate.
-/

namespace LPBounds

open scoped BigOperators
noncomputable section

variable {m n : ℕ}

private abbrev Instr (m n : ℕ) := ScalarInstruction ℝ (MatrixInputs m n) (VectorInputs m n)
private abbrev Coordinate (m n : ℕ) := Fin m ⊕ Fin n

private def coord (q : Coordinate m n) (p : VectorInputs m n) : ℝ :=
  q.elim p.1 p.2

/-- Only zero and single-coordinate query biases occur, and the only charged
operation is multiplication. -/
def ordinaryUpperInstruction : ScalarInstruction ℝ (MatrixInputs m n) (VectorInputs m n) → Prop
  | .affine _ bias _ _ _ _ => bias = (fun _ => 0) ∨
      (∃ i : Fin m, bias = (fun p => p.1 i)) ∨ (∃ j : Fin n, bias = (fun p => p.2 j))
  | .binary op _ _ => op = (· * ·)

private def run (code : List (Instr m n)) (x : MatrixInputs m n) (p : VectorInputs m n)
    (saved : ℕ → ℝ) : ℕ → ℝ := code.foldl (fun s ins => ins.execute x p s) saved

private theorem run_append (c e : List (Instr m n)) (x : MatrixInputs m n)
    (p : VectorInputs m n) (s : ℕ → ℝ) :
    run (c ++ e) x p s = run e x p (run c x p s) := by simp [run]

private theorem run_past (code : List (Instr m n)) (x : MatrixInputs m n)
    (p : VectorInputs m n) (s : ℕ → ℝ) (i : ℕ) :
    run code x p s (code.length + i) = s i := by
  induction code generalizing s i with
  | nil => simp [run]
  | cons a t ih =>
    change run t x p (a.execute x p s) (t.length + 1 + i) = _
    rw [Nat.add_assoc, Nat.add_comm 1 i, ih]
    cases a <;> rfl

private def zeroInstr : Instr m n := .affine 0 (fun _ => 0) 0 0 0 0
private def retrieve (q : Coordinate m n) : Instr m n := .affine 0 (coord q) 0 0 0 0
private def addTo (k : ℕ) : Instr m n := .affine 0 (fun _ => 0) 1 1 0 k

private theorem coord_allowed (q : Coordinate m n) : ordinaryUpperInstruction (retrieve q) := by
  cases q with
  | inl i => exact Or.inr (Or.inl ⟨i,rfl⟩)
  | inr j => exact Or.inr (Or.inr ⟨j,rfl⟩)

private def termBlock (k : Fin m × Fin n) (q : Coordinate m n) : List (Instr m n) :=
  [.affine (LinearMap.proj k) (fun _ => 0) 0 0 0 0, retrieve q,
    .binary (· * ·) 1 0, addTo 3]

private theorem term_run (k : Fin m × Fin n) (q : Coordinate m n) (x : MatrixInputs m n)
    (p : VectorInputs m n) (s : ℕ → ℝ) :
    run (termBlock k q) x p s 0 = x k * coord q p + s 0 := by
  change 0 + 0 + 1 * ((x k + 0 + 0 * s 0 + 0 * s 0) *
    (0 + coord q p + 0 * _ + 0 * _)) + 1 * s 0 = _
  simp

private theorem block_sum {α : Type*} (block : α → List (Instr m n))
    (L : List α) (x : MatrixInputs m n) (p : VectorInputs m n) (val : α → ℝ)
    (hs : ∀ a s, run (block a) x p s 0 = val a + s 0) (s : ℕ → ℝ) :
    run (L.flatMap block) x p s 0 = (L.map val).sum + s 0 := by
  induction L generalizing s with
  | nil => simp [run]
  | cons a L ih =>
    rw [List.flatMap_cons, run_append, ih, hs]
    simp only [List.map_cons, List.sum_cons]
    ac_rfl

private theorem block_cost {α : Type*} (block : α → List (Instr m n))
    (L : List α) (c : ℕ) (h : ∀ i, binaryCost (block i) = c) :
    binaryCost (L.flatMap block) = L.length * c := by
  induction L with
  | nil => simp [binaryCost]
  | cons i L ih =>
    have hadd (a b : List (Instr m n)) : binaryCost (a ++ b) = binaryCost a + binaryCost b := by
      simp [binaryCost]
    simp [hadd, h, ih, Nat.add_mul, Nat.add_comm]

private def indices (a : ℕ) : List (Fin a) := (Finset.univ : Finset (Fin a)).val.toList

private theorem indices_sum {a : ℕ} (f : Fin a → ℝ) :
    ((indices a).map f).sum = ∑ i, f i := by
  exact Multiset.sum_map_toList _ _

private structure Axes (m n a b : ℕ) where
  entry : Fin a → Fin b → Fin m × Fin n
  inner : Fin b → Coordinate m n
  outer : Fin a → Coordinate m n

private def subtotal {a b} (ax : Axes m n a b) (i : Fin a) : List (Instr m n) :=
  zeroInstr :: (indices b).flatMap (fun j => termBlock (ax.entry i j) (ax.inner j))

private def groupBlock {a b} (ax : Axes m n a b) (i : Fin a) : List (Instr m n) :=
  let c := subtotal ax i
  c ++ [retrieve (ax.outer i), .binary (· * ·) 0 1, addTo (c.length + 2)]

private def axisProgram {a b} (ax : Axes m n a b) : LPLeaf m n :=
  ⟨(indices a).flatMap (groupBlock ax), 0⟩

private theorem group_value {a b} (ax : Axes m n a b) (i : Fin a) (x : MatrixInputs m n)
    (p : VectorInputs m n) (s : ℕ → ℝ) :
    run (groupBlock ax i) x p s 0 =
      coord (ax.outer i) p * (∑ j, x (ax.entry i j) * coord (ax.inner j) p) + s 0 := by
  let c := subtotal ax i
  have hs : run c x p s 0 = ∑ j, x (ax.entry i j) * coord (ax.inner j) p := by
    change run ((indices b).flatMap _) x p (zeroInstr.execute x p s) 0 = _
    rw [block_sum _ _ _ _ _ (fun j t => term_run (ax.entry i j) (ax.inner j) x p t), indices_sum]
    change _ + (0 + 0 + 0 * s 0 + 0 * s 0) = _
    simp
  have hg : run c x p s c.length = s 0 := by simpa using run_past c x p s 0
  unfold groupBlock
  rw [run_append]
  change 0 + 0 + 1 * ((0 + coord (ax.outer i) p + 0 * _ + 0 * _) * run c x p s 0) +
    1 * run c x p s c.length = _
  simp [hs, hg]

private theorem axis_value {a b} (ax : Axes m n a b) (d : LPData m n) :
    (axisProgram ax).value d =
      ∑ i, coord (ax.outer i) d.2 * (∑ j, d.1 (ax.entry i j) * coord (ax.inner j) d.2) := by
  change run ((indices a).flatMap (groupBlock ax)) d.1 d.2 (fun _ => 0) 0 = _
  rw [block_sum _ _ _ _ _ (fun i s => group_value ax i d.1 d.2 s), indices_sum, add_zero]

private theorem axis_cost {a b} (ax : Axes m n a b) :
    binaryCost (axisProgram ax).code = a * b + a := by
  have hterm (i : Fin a) (j : Fin b) : binaryCost (termBlock (ax.entry i j) (ax.inner j)) = 1 := rfl
  have hgroup (i : Fin a) : binaryCost (groupBlock ax i) = b + 1 := by
    have h := block_cost _ (indices b) 1 (hterm i)
    change binaryCost (subtotal ax i ++ _) = _
    rw [show ∀ c t : List (Instr m n), binaryCost (c ++ t) = binaryCost c + binaryCost t by
      intro c t; simp [binaryCost]]
    change 0 + binaryCost ((indices b).flatMap _) + 1 = _
    rw [h]
    simp [indices]
  change binaryCost ((indices a).flatMap _) = _
  rw [block_cost _ _ _ hgroup]
  simp [indices, Nat.mul_add]

private theorem axis_allowed {a b} (ax : Axes m n a b) :
    ∀ ins ∈ (axisProgram ax).code, ordinaryUpperInstruction ins := by
  intro ins hins
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hins
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl rfl
    obtain ⟨j, _, h⟩ := List.mem_flatMap.mp h
    simp only [termBlock, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact coord_allowed _
    · rfl
    · exact Or.inl rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact coord_allowed _
    · rfl
    · exact Or.inl rfl

private def rows (m n : ℕ) : Axes m n m n := ⟨Prod.mk, Sum.inr, Sum.inl⟩
private def cols (m n : ℕ) : Axes m n n m := ⟨fun j i => (i,j), Sum.inl, Sum.inr⟩

/-- Select the contraction with fewer final dot-product multiplications. -/
def ordinaryPairingProgram (m n : ℕ) : LPLeaf m n :=
  if m ≤ n then axisProgram (rows m n) else axisProgram (cols m n)

theorem ordinaryPairingProgram_cost (m n : ℕ) :
    binaryCost (ordinaryPairingProgram m n).code = m*n + min m n := by
  unfold ordinaryPairingProgram
  split <;> rename_i h
  · simp [axis_cost, Nat.min_eq_left h]
  · simp [axis_cost, Nat.min_eq_right (Nat.le_of_not_ge h), Nat.mul_comm]

theorem ordinaryPairingProgram_instructions (m n : ℕ) :
    ∀ ins ∈ (ordinaryPairingProgram m n).code, ordinaryUpperInstruction ins := by
  unfold ordinaryPairingProgram
  split <;> exact axis_allowed _

theorem ordinaryPairingProgram_regular (x : MatrixInputs m n) (p : VectorInputs m n) :
    regularRun p (ordinaryPairingProgram m n).code (fun _ => 0) x := by
  suffices ∀ (code : List (Instr m n)), (∀ i ∈ code, ordinaryUpperInstruction i) →
      ∀ s, regularRun p code s x from this _ (ordinaryPairingProgram_instructions _ _) _
  intro code
  induction code with
  | nil => exact fun _ _ => trivial
  | cons i t ih =>
    intro h s
    refine ⟨?_, ih (fun j hj => h j (by simp [hj])) _⟩
    have hi := h i List.mem_cons_self
    cases i with
    | binary op a b => exact Or.inl hi
    | affine M bias A B a b =>
      rcases hi with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩
      · exact continuousAt_const
      · exact ((continuous_apply k).comp continuous_fst).continuousAt
      · exact ((continuous_apply k).comp continuous_snd).continuousAt

theorem ordinaryPairingProgram_value (d : LPData m n) :
    (ordinaryPairingProgram m n).value d = matrixPairing d.1 d.2.1 d.2.2 := by
  unfold ordinaryPairingProgram
  split
  · exact (axis_value (rows m n) d).trans (matrixPairing_eq_dot_rows d).symm
  · rw [axis_value]
    change (∑ j, d.2.2 j * ∑ i, d.1 (i,j) * d.2.1 i) = _
    simp only [Finset.mul_sum, matrixPairing]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem ordinaryPairingProgram_optimal (d : LPData m n) (hd : d ∈ positiveData m n) :
    IsGreatest (objectiveValues d) ((ordinaryPairingProgram m n).value d) := by
  rw [ordinaryPairingProgram_value]
  exact layeredLP_optimum d hd

end
end LPBounds
