import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MF25.QuarticSingularThirteen
abbrev M := Matrix (Fin 7) (Fin 7) (ZMod 19)

def jac1 : M := !![10,0,5,0,0,0,0;
  0,0,0,0,0,15,13;
  0,0,0,0,6,0,0;
  13,0,9,0,0,9,0;
  0,0,5,9,0,0,0;
  11,0,13,0,17,10,15;
  15,4,15,0,0,18,2]

def inv1 : M := !![6,3,8,0,0,5,0;
  5,16,15,2,0,7,5;
  11,13,3,0,0,9,0;
  15,16,11,0,17,14,0;
  0,0,16,0,0,0,0;
  12,8,15,17,0,7,0;
  11,4,9,14,0,8,0]

theorem regular1 : inv1 * jac1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

#print axioms regular1

def jac2 : M := !![2,0,16,0,0,0,0;
  0,0,0,0,0,8,8;
  0,0,0,0,6,0,0;
  3,0,4,0,0,4,0;
  0,0,1,5,0,0,0;
  5,0,10,0,9,15,15;
  14,4,15,0,0,18,14]

def inv2 : M := !![3,9,11,0,0,18,0;
  3,7,5,14,0,3,5;
  8,6,1,0,0,12,0;
  6,14,15,0,4,9,0;
  0,0,16,0,0,0,0;
  4,11,5,5,0,3,0;
  15,1,14,14,0,16,0]

theorem regular2 : inv2 * jac2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

#print axioms regular2

end MF25.QuarticSingularThirteen
