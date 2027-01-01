import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace ResidueFrame

variable {R : Type*} [CommRing R]

abbrev Mat4 (R : Type*) := Matrix (Fin 4) (Fin 4) R

def cusp (x t : R) : Mat4 R :=
  !![0,0,x^2,0; 0,0,-t*x,x^2; x,0,0,0; t,x,0,0]

def pulse (x t : R) : Mat4 R :=
  !![0,0,-t,x; 0,0,0,-t; 0,1,0,0; 0,0,0,0]

def middle (t : R) : Mat4 R :=
  !![0,-t,0,0; 0,0,0,0; 0,0,0,-t; 0,0,0,0]

theorem cusp_square (x t : R) : cusp x t * cusp x t = x^3 • (1 : Mat4 R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cusp,Matrix.mul_apply,Fin.sum_univ_four] <;> ring

theorem pulse_square (x t : R) : pulse x t * pulse x t = middle t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pulse,middle,Matrix.mul_apply,Fin.sum_univ_four]

end ResidueFrame
