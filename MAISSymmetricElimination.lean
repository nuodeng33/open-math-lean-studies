module

public import MAISRealSignature
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

/-!
# Symmetric elimination

Move a nonzero diagonal entry to the first coordinate. If every
diagonal entry vanishes, a nonzero off-diagonal entry supplies a pivot
by adding the two corresponding basis vectors. A Schur complement
then reduces the size by one.
-/

open Matrix QuadraticMap SignType
open MAIS.RealSignature

namespace MAIS.SymmetricElimination

/-- The ordered entry search used when every diagonal entry vanishes. -/
def indices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (i, ·)

private theorem mem_indices {n : ℕ} (i j : Fin n) : (i, j) ∈ indices n := by
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩

/-- Move the chosen pivot index to the head of both dimensions. -/
def movePivot {K : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  let first : Fin (n + 1) := @OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)
  A.submatrix (Equiv.swap first i) (Equiv.swap first i)

/-- Add basis vector `j` to basis vector `i` in a quadratic form. -/
def addCoordinate {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  (transvection j i 1).transpose * A * transvection j i 1

/-- Select the next pivot by a fixed search order and move it to the head. -/
def pivotMatrix {K : Type*} [CommRing K] [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Option (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  match (List.finRange (n + 1)).find? (fun i => decide (A i i ≠ 0)) with
  | some i => some (movePivot A i)
  | none => ((indices (n + 1)).find? (fun ij => decide (A ij.1 ij.2 ≠ 0))).map
      fun (i, j) => movePivot (addCoordinate A i j) i

/-- The remaining matrix after eliminating a nonzero first diagonal entry. -/
def schurComplement {K : Type*} [Sub K] [Mul K] [Div K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  let first : Fin (n + 1) := @OfNat.ofNat (Fin (n + 1)) 0 (@Fin.instOfNat (n + 1) (@Nat.instNeZeroSucc n) 0)
  fun i j => A i.succ j.succ - A i.succ first * A first j.succ / A first first

private theorem schurComplement_formula {K : Type*} [Sub K] [Mul K] [Div K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    schurComplement A = Matrix.of (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) := rfl

/-- Positive pivots contribute one, negative pivots contribute minus one.
The recursion and all numerical operations are executable over the rationals. -/
def matrixSignature {K : Type*} [Field K] [LinearOrder K] :
    {n : ℕ} → Matrix (Fin n) (Fin n) K → ℤ
  | 0, _ => 0
  | _ + 1, A =>
    match pivotMatrix A with
    | none => 0
    | some B => (sign (B 0 0) : ℤ) + matrixSignature (schurComplement B)

private theorem addCoordinate_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    addCoordinate (A.map f) i j = (addCoordinate A i j).map f := by
  have ht : (transvection j i (1 : K)).map f = transvection j i (1 : L) := by
    ext k l
    simp [transvection, Matrix.single, Matrix.one_apply, apply_ite f]
  have htr : ((transvection j i (1 : K)).transpose).map f = (transvection j i (1 : L)).transpose :=
    congrArg Matrix.transpose ht
  simp only [addCoordinate, Matrix.map_mul, ht, htr]

private theorem pivotMatrix_map {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (f : K →+* L) {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    pivotMatrix (A.map f) = (pivotMatrix A).map (fun B => B.map f) := by
  have hd : (fun i : Fin (n + 1) => decide (A.map f i i ≠ 0)) =
      fun i => decide (A i i ≠ 0) := by
    funext i
    by_cases hi : A i i = 0
    · simp [Matrix.map_apply, hi]
    · simp [Matrix.map_apply, hi, (map_ne_zero f).2 hi]
  have ho : (fun ij : Fin (n + 1) × Fin (n + 1) => decide (A.map f ij.1 ij.2 ≠ 0)) =
      fun ij => decide (A ij.1 ij.2 ≠ 0) := by
    funext ij
    by_cases hij : A ij.1 ij.2 = 0
    · simp [Matrix.map_apply, hij]
    · simp [Matrix.map_apply, hij, (map_ne_zero f).2 hij]
  simp only [pivotMatrix, hd, ho]
  cases hDiag : (List.finRange (n + 1)).find? (fun i => decide (A i i ≠ 0)) with
  | some i => rfl
  | none =>
    cases (indices (n + 1)).find? (fun ij => decide (A ij.1 ij.2 ≠ 0)) with
    | none => rfl
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simp only [Option.map_some, addCoordinate_map]
      rfl

private theorem schurComplement_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    schurComplement (A.map f) = (schurComplement A).map f := by
  ext i j
  rw [schurComplement_formula, schurComplement_formula]
  change _ = f (A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)
  simp [map_div₀]

/-- Exact arithmetic in a smaller coefficient field gives the same pivot
choices and signature after an order-preserving embedding. -/
theorem matrixSignature_map {K L : Type*} [Field K] [Field L] [LinearOrder K] [LinearOrder L]
    (f : K →+* L) (hf : StrictMono f) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    matrixSignature (A.map f) = matrixSignature A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matrixSignature, matrixSignature, pivotMatrix_map]
    cases pivotMatrix A with
    | none => rfl
    | some B =>
      simp only [Option.map_some, schurComplement_map, ih, Matrix.map_apply, hf.sign_comp]

noncomputable section

/-- An invertible change of coordinates preserves a matrix quadratic form. -/
def congruenceIsometry {ι : Type*} [Fintype ι] [DecidableEq ι] (A T : Matrix ι ι ℝ)
    (ht : IsUnit T.det) :
    (T.transpose * A * T).toBilin'.toQuadraticMap.IsometryEquiv A.toBilin'.toQuadraticMap := by
  let e := T.toLinearEquiv (Pi.basisFun ℝ ι) ht
  refine { e with map_app' := ?_ }
  intro x
  change A.toBilin' (e x) (e x) = (T.transpose * A * T).toBilin' x x
  have he : e x = T.toLin' x := by
    change Matrix.toLin (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) T x = _
    rw [Matrix.toLin_eq_toLin']
  rw [he]
  exact LinearMap.congr_fun (LinearMap.congr_fun (Matrix.toBilin'_comp A T T) x) x

private def movePivot_isometry {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) :
    (movePivot A i).toBilin'.toQuadraticMap.IsometryEquiv A.toBilin'.toQuadraticMap := by
  let s := Equiv.swap 0 i
  refine {
    toFun := fun x k => x (s.symm k)
    invFun := fun x k => x (s k)
    left_inv := fun x => funext fun k => by simp
    right_inv := fun x => funext fun k => by simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    map_app' := ?_ }
  intro x
  change A.toBilin' (fun k => x (s.symm k)) (fun k => x (s.symm k)) =
    (movePivot A i).toBilin' x x
  simp only [Matrix.toBilin'_apply, movePivot, submatrix_apply]
  rw [← Equiv.sum_comp s]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp s]
  simp [s]

private theorem pivotMatrix_none {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hn : pivotMatrix A = none) : A = 0 := by
  unfold pivotMatrix at hn
  split at hn
  · contradiction
  · have h := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hn)
    ext i j
    simpa using h (i, j) (mem_indices i j)

private theorem transpose_transvection_reversed {K ι : Type*} [CommRing K] [DecidableEq ι]
    (i j : ι) (a : K) :
    (transvection i j a).transpose = transvection j i a := by
  simp [transvection, transpose_single]

theorem addCoordinate_apply {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i j k l : Fin n) :
    addCoordinate A i j k l = A k l + (if k = i then A j l else 0) +
      (if l = i then A k j else 0) + (if k = i ∧ l = i then A j j else 0) := by
  unfold addCoordinate
  rw [transpose_transvection_reversed]
  by_cases hk : k = i <;> by_cases hl : l = i
  · subst k
    subst l
    simp only [mul_transvection_apply_same, transvection_mul_apply_same, one_mul,
      if_true, and_self]
    abel
  · subst k
    simp [mul_transvection_apply_of_ne _ _ _ _ hl, hl]
  · subst l
    simp [transvection_mul_apply_of_ne _ _ _ _ hk, hk]
  · simp [mul_transvection_apply_of_ne _ _ _ _ hl, transvection_mul_apply_of_ne _ _ _ _ hk, hk, hl]

private theorem movePivot_symm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) (i : Fin (n + 1)) : (movePivot A i).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => hA.apply _ _

private theorem pivotMatrix_some {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) (h : pivotMatrix A = some B) :
    B.IsSymm ∧ B 0 0 ≠ 0 ∧
      Nonempty (B.toBilin'.toQuadraticMap.IsometryEquiv A.toBilin'.toQuadraticMap) := by
  unfold pivotMatrix at h
  split at h
  · rename_i i hi
    obtain rfl := Option.some.inj h
    have hn : A i i ≠ 0 :=
      of_decide_eq_true (List.find?_some (p := fun j => decide (A j j ≠ 0)) hi)
    exact ⟨movePivot_symm hA i, by simpa [movePivot] using hn, ⟨movePivot_isometry A i⟩⟩
  · rename_i hd
    have hz (i : Fin (n + 1)) : A i i = 0 := by
      simpa using List.find?_eq_none.mp hd i (List.mem_finRange i)
    cases hij : (indices (n + 1)).find? (fun ij => decide (A ij.1 ij.2 ≠ 0)) with
    | none => simp only [hij, Option.map_none, reduceCtorEq] at h
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simp only [hij, Option.map_some, Option.some.injEq] at h
      subst B
      have hn : A i j ≠ 0 := of_decide_eq_true
        (List.find?_some (p := fun ij : Fin (n + 1) × Fin (n + 1) =>
          decide (A ij.1 ij.2 ≠ 0)) hij)
      have hne : j ≠ i := by
        intro he
        subst j
        exact hn (hz i)
      have hs : (addCoordinate A i j).IsSymm := by
        unfold addCoordinate Matrix.IsSymm
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]
      have hp : addCoordinate A i j i i = 2 * A i j := by
        unfold addCoordinate
        simp only [transpose_transvection_reversed, mul_transvection_apply_same,
          transvection_mul_apply_same, hz, one_mul, zero_add, add_zero, hA.apply i j, two_mul]
      have ht : IsUnit (transvection j i (1 : ℝ)).det := by
        rw [det_transvection_of_ne _ _ hne]
        exact isUnit_one
      exact ⟨movePivot_symm hs i, by simpa [movePivot, hp] using hn,
        ⟨(movePivot_isometry _ i).trans (congruenceIsometry A _ ht)⟩⟩

private theorem schurComplement_symm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) : (schurComplement A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [schurComplement_formula]
  simp only [Matrix.of_apply, hA.apply i.succ j.succ, hA.apply 0 i.succ,
    hA.apply 0 j.succ, mul_comm]

private def rowDot {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : Fin n, A 0 j.succ • LinearMap.proj j

private theorem rowDot_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y : Fin n → ℝ) : rowDot A y = ∑ j : Fin n, A 0 j.succ * y j := by
  simp [rowDot]

private theorem quadratic_cons {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) (x : ℝ) (y : Fin n → ℝ) :
    A.toBilin' (Fin.cons x y) (Fin.cons x y) =
      A 0 0 * x ^ 2 + 2 * x * rowDot A y +
        ∑ i : Fin n, ∑ j : Fin n, y i * A i.succ j.succ * y j := by
  simp only [Matrix.toBilin'_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_add_distrib, rowDot_apply]
  have hrow : (∑ j : Fin n, x * A 0 j.succ * y j) = x * ∑ j : Fin n, A 0 j.succ * y j := by
    simp only [Finset.mul_sum, mul_assoc]
  have hcol : (∑ i : Fin n, y i * A i.succ 0 * x) = x * ∑ j : Fin n, A 0 j.succ * y j := by
    simp only [Finset.mul_sum, hA.apply 0]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrow, hcol]
  ring

private theorem quadratic_schur {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) (y : Fin n → ℝ) :
    (schurComplement A).toBilin' y y =
      (∑ i : Fin n, ∑ j : Fin n, y i * A i.succ j.succ * y j) -
        (rowDot A y) ^ 2 / A 0 0 := by
  rw [schurComplement_formula]
  simp only [Matrix.toBilin'_apply, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp only [rowDot_apply, _root_.sq, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, hA.apply 0]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def translateFirst {n : ℕ} (l : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin n → ℝ)) where
  toFun x := (x.1 + l x.2, x.2)
  invFun x := (x.1 - l x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
    · rfl
  map_smul' c x := by simp [mul_add]

private def schurIsometry {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) (ha : A 0 0 ≠ 0) :
    A.toBilin'.toQuadraticMap.IsometryEquiv
      ((weightedTrace (A 0 0)).prod (schurComplement A).toBilin'.toQuadraticMap) := by
  let e := (Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) => ℝ)).symm.trans
    (translateFirst ((A 0 0)⁻¹ • rowDot A))
  refine { e with map_app' := ?_ }
  intro x
  let y : Fin n → ℝ := Fin.tail x
  change Algebra.trace ℝ ℝ
        (A 0 0 * (x 0 + (A 0 0)⁻¹ * rowDot A y) * (x 0 + (A 0 0)⁻¹ * rowDot A y)) +
      (schurComplement A).toBilin' y y = A.toBilin' x x
  rw [Algebra.trace_self_apply, ← Fin.cons_self_tail x, quadratic_cons hA, quadratic_schur hA]
  simp only [Fin.cons_zero]
  change _ = A 0 0 * (x 0) ^ 2 + 2 * x 0 * rowDot A y + _
  field_simp
  ring

private theorem hasSignature_zero {n : ℕ} :
    HasSignature (0 : Matrix (Fin n) (Fin n) ℝ).toBilin'.toQuadraticMap 0 := by
  let w : Fin n → ℝ := fun _ => 0
  have hz : (0 : Matrix (Fin n) (Fin n) ℝ).toBilin'.toQuadraticMap =
      weightedSumSquares ℝ w := by
    ext x
    simp [w]
  rw [hz]
  simpa [diagonalSignature, w] using hasSignature_weightedSumSquares w

/-- The automatically selected pivots compute the invariant signature of
every symmetric real matrix, including singular matrices. -/
theorem hasSignature_matrixSignature {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) : HasSignature A.toBilin'.toQuadraticMap (matrixSignature A) := by
  induction n with
  | zero =>
    have h : A = 0 := by ext i; exact Fin.elim0 i
    rw [h]
    exact hasSignature_zero
  | succ n ih =>
    rw [matrixSignature]
    cases h : pivotMatrix A with
    | none =>
      rw [pivotMatrix_none h]
      exact hasSignature_zero
    | some B =>
      obtain ⟨hB, hp, ⟨e⟩⟩ := pivotMatrix_some hA h
      apply hasSignature_of_isometry e.symm
      exact hasSignature_of_isometry (schurIsometry hB hp)
        ((hasSignature_weightedTrace_real _).prod (ih _ (schurComplement_symm hB)))

end

#print axioms MAIS.SymmetricElimination.hasSignature_matrixSignature
#print axioms MAIS.SymmetricElimination.matrixSignature_map

end MAIS.SymmetricElimination
