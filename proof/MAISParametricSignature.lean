module

public import O45StatementCore
public import MAISPolynomialBranches
public import MAISSymmetricElimination

@[expose] public section

/-!
# Parameter-dependent symmetric elimination

The symbolic algorithm follows the numerical pivot search. Its output
is a finite tree of polynomial sign tests, valid for every assignment
of real values to the parameters.
-/

open Matrix SignType
open MAIS.PolynomialBranches MAIS.SymmetricElimination

namespace MAIS.ParametricSignature

noncomputable section


private theorem run_firstNonzero {ι α : Type*} (x : ι → ℝ) (entry : α → Expr ι)
    (values : List α) :
    (firstNonzero entry values).run x = values.find? (fun i => decide ((entry i).eval x ≠ 0)) := by
  induction values with
  | nil => rfl
  | cons i values ih =>
    simp only [firstNonzero, SignTree.run_bind, Expr.run_signTree, List.find?_cons]
    by_cases hi : (entry i).eval x = 0
    · simp [hi, ih]
    · simp [hi, sign_ne_zero.mpr hi]


private theorem map_addBasisVector {ι : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) (Expr ι))
    (x : ι → ℝ) (i j : Fin n) :
    (addBasisVector A i j).map (Expr.eval x) = addCoordinate (A.map (Expr.eval x)) i j := by
  ext k l
  rw [addCoordinate_apply]
  simp [addBasisVector, apply_ite (Expr.eval x)]


private theorem run_choosePivot {ι : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Expr ι))
    (x : ι → ℝ) :
    ((choosePivot A).run x).map (fun B => B.map (Expr.eval x)) = pivotMatrix (A.map (Expr.eval x)) := by
  have hD : (fun i : Fin (n+1) => decide ((A.map (Expr.eval x)) i i ≠ 0)) =
      (fun i : Fin (n+1) => decide ((A i i).eval x ≠ 0)) := by
    funext i
    rfl
  have hO : (fun ij : Fin (n+1) × Fin (n+1) => decide ((A.map (Expr.eval x)) ij.1 ij.2 ≠ 0)) =
      (fun ij : Fin (n+1) × Fin (n+1) => decide ((A ij.1 ij.2).eval x ≠ 0)) := by
    funext ij
    rfl
  simp only [choosePivot, SignTree.run_bind, run_firstNonzero, pivotMatrix, hD, hO]
  cases (List.finRange (n + 1)).find? (fun i => decide ((A i i).eval x ≠ 0)) with
  | some i => rfl
  | none =>
    simp only [SignTree.run_bind, run_firstNonzero, SignTree.run_leaf]
    cases (indices (n + 1)).find? (fun ij => decide ((A ij.1 ij.2).eval x ≠ 0)) with
    | none => rfl
    | some ij =>
      obtain ⟨i, j⟩ := ij
      simp only [Option.map_some, Option.some.injEq]
      change movePivot ((addBasisVector A i j).map (Expr.eval x)) i =
        movePivot (addCoordinate (A.map (Expr.eval x)) i j) i
      rw [map_addBasisVector]

private theorem map_schurComplement {ι : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Expr ι))
    (x : ι → ℝ) :
    (schurComplement A).map (Expr.eval x) = schurComplement (A.map (Expr.eval x)) := by
  ext i j
  simp [schurComplement]


/-- The symbolic tree and direct numerical elimination agree pointwise.
No generic position assumption is imposed on the inputs. -/
theorem run_compileSignature {ι : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) (Expr ι))
    (x : ι → ℝ) :
    (compileSignature A).run x = matrixSignature (A.map (Expr.eval x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [compileSignature, matrixSignature, ← run_choosePivot A x, SignTree.run_bind]
    cases (choosePivot A).run x with
    | none => rfl
    | some B =>
      simp only [Option.map_some, SignTree.run_bind, SignTree.run_leaf, Expr.run_signTree,
        ih, map_schurComplement, Matrix.map_apply]

theorem hasSignature_compileSignature {ι : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) (Expr ι))
    (x : ι → ℝ) (hA : (A.map (Expr.eval x)).IsSymm) :
    MAIS.RealSignature.HasSignature (A.map (Expr.eval x)).toBilin'.toQuadraticMap
      ((compileSignature A).run x) := by
  rw [run_compileSignature]
  exact hasSignature_matrixSignature _ hA

end

#print axioms MAIS.ParametricSignature.run_compileSignature
#print axioms MAIS.ParametricSignature.hasSignature_compileSignature

end MAIS.ParametricSignature
