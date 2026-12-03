import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MF25.QuarticHalfSecond
abbrev M := Matrix (Fin 10) (Fin 10) (ZMod 19)

def jac : M := !![0,9,0,0,0,0,0,0,0,18;
  11,14,5,6,0,0,0,0,0,0;
  10,0,3,0,3,0,10,0,0,11;
  17,0,0,3,7,0,0,10,0,5;
  7,0,4,0,0,4,7,0,6,0;
  11,4,16,16,0,5,9,18,18,0;
  10,0,0,4,0,10,0,7,2,0;
  0,0,0,0,0,0,0,1,0,0;
  15,0,0,0,0,0,0,11,0,0;
  0,10,0,0,0,0,0,11,0,0]

def inv : M := !![0,0,0,0,0,0,0,17,14,0;
  0,0,0,0,0,0,0,16,0,2;
  0,4,0,0,17,10,11,18,15,17;
  0,0,0,0,8,17,13,2,3,16;
  17,0,0,11,2,9,8,11,0,2;
  15,0,2,10,4,1,17,9,0,7;
  15,14,2,10,0,0,0,4,10,3;
  0,0,0,0,0,0,0,1,0,0;
  1,0,9,7,2,18,13,5,0,9;
  18,0,0,0,0,0,0,11,0,18]

set_option maxHeartbeats 600000 in
theorem angular_regular : inv * jac = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

#print axioms angular_regular
end MF25.QuarticHalfSecond
