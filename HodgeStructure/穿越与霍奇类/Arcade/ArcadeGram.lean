import ArcadeJoin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace AbelSurface
open Matrix Finset

theorem single_row {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) ℤ)
    (j : Fin n.succ) (h : ∀ k ≠ j, A 0 k = 0) :
    det A = (-1) ^ (j:ℕ) * A 0 j * det (A.submatrix Fin.succ j.succAbove) := by
  rw [det_succ_row_zero, sum_eq_single_of_mem j (mem_univ j)]
  intro k _ hk
  rw [h k hk,mul_zero,zero_mul]

def gramFive (d : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0,0,0,-1,0;
     0,0,0,0,1;
     0,0,-2*d,0,0;
     -1,0,0,0,0;
     0,1,0,0,0]

def gramSix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,0,0,0,0,1;
     0,0,0,0,-1,0;
     0,0,0,1,0,0;
     0,0,1,0,0,0;
     0,-1,0,0,0,0;
     1,0,0,0,0,0]

theorem det_five (d : ℤ) : det (gramFive d) = -2*d := by
  rw [single_row _ (3:Fin 5),single_row _ (3:Fin 4),det_fin_three]
  · change (-1:ℤ)^3*(-1)*((-1)^3*1*(0*0*0-0*0*1-0*(-1)*0+0*0*0+
         (-2*d)*(-1)*1-(-2*d)*0*0)) = _
    ring
  all_goals intro k h; fin_cases k <;> first | rfl | exact (h rfl).elim

theorem det_six : det gramSix = -1 := by
  rw [single_row _ (5:Fin 6),single_row _ (4:Fin 5),single_row _ (3:Fin 4),det_fin_three]
  · decide
  all_goals intro k h; fin_cases k <;> first | rfl | exact (h rfl).elim

end AbelSurface
