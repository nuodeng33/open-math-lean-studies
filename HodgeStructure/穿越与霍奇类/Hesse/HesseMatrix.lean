import HesseForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

noncomputable section
namespace CubicChart

variable {R : Type} [CommRing R]

def matrix (x y z k a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
    !![x, k*z, k*y, a; k*z, y, k*x, b; k*y, k*x, z, c; a,b,c,d]

set_option maxHeartbeats 1400000 in
theorem determinant (x y z k a b c d : R) :
    (matrix x y z k a b c d).det = form x y z k a b c d := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  simp [matrix,Fin.succAbove,form,d3]
  ring


end CubicChart
