import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MF25.QuarticSpecialFourteen
abbrev M := Matrix (Fin 10) (Fin 10) (ZMod 37)

def jac : M := !![8,13,25,0,12,0,0,0,0,0;
  36,0,0,0,36,0,0,0,0,0;
  26,0,10,33,0,28,0,33,0,0;
  26,0,4,20,18,36,0,0,33,0;
  18,0,24,3,0,0,1,20,0,12;
  21,0,20,21,9,0,34,31,32,21;
  18,0,17,16,21,0,33,0,20,11;
  33,0,8,1,0,0,0,0,2,0;
  22,0,12,20,0,0,0,0,3,0;
  0,29,0,0,0,0,0,0,0,0]

def inv : M := !![0,0,0,0,0,0,0,31,4,0;
  0,0,0,0,0,0,0,0,0,23;
  3,36,0,0,0,0,0,2,11,28;
  0,25,22,24,17,5,19,0,0,0;
  0,36,0,0,0,0,0,6,33,0;
  23,31,3,9,4,36,11,1,35,5;
  36,9,33,36,35,33,30,8,21,3;
  2,23,8,2,11,25,21,10,21,31;
  25,10,26,25,10,16,9,36,1,36;
  0,6,0,0,27,16,4,0,0,0]

set_option maxHeartbeats 600000 in
theorem angular_regular : inv * jac = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

#print axioms angular_regular
end MF25.QuarticSpecialFourteen
