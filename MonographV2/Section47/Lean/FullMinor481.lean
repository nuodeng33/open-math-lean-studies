import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic

/-! A full minor of an orthonormal family. The argument expands a determinant
in the rows, with no enumeration of minors in the proof term. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Matrix

theorem full_minor {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    (F : n → m → ℝ) (orth : ∀ i j, ∑ k, F i k * F j k = if i = j then 1 else 0) :
    ∃ J : n → m, Matrix.det (Matrix.of fun i j : n => F i (J j)) ≠ 0 := by
  classical
  let rows : n → m → n → ℝ := fun i k j => F i k * F j k
  let D := (Matrix.detRowAlternating (n := n) (R := ℝ)).toMultilinearMap
  have gram : (fun i => ∑ k, rows i k) = (1 : Matrix n n ℝ) := by
    funext i j
    rw [Finset.sum_apply]
    exact (orth i j).trans (Matrix.one_apply.symm)
  have expn := D.map_sum (α := fun _ : n => m) rows
  have lhs : D (fun i => ∑ k, rows i k) = 1 := by
    rw [gram]
    exact Matrix.det_one
  by_contra hn
  have vanishes : ∀ J : n → m, D (fun i => rows i (J i)) = 0 := by
    intro J
    let A : Matrix n n ℝ := Matrix.of fun i j => F i (J j)
    have hA : A.det = 0 := Classical.byContradiction fun h => hn ⟨J, h⟩
    let v : n → ℝ := fun i => F i (J i)
    change Matrix.det (Matrix.of fun i j => v i * A.transpose i j) = 0
    rw [Matrix.det_mul_column, Matrix.det_transpose, hA, mul_zero]
  rw [lhs, Finset.sum_eq_zero (fun J _ => vanishes J)] at expn
  exact one_ne_zero expn

#print axioms full_minor
end MultiplicationBudget.DropUnion.Twisted481
