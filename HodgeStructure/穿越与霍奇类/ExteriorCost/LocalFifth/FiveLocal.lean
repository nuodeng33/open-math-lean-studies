import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace LocalFifth

def shift (i j : ℕ) : ℤ := if i = j then 1 else if i+1 = j then -1 else 0

def pair (i j : Fin 16) : ℤ :=
  shift (i.val/4) (j.val/4) * shift (i.val%4) (j.val%4)

def G : Matrix (Fin 16) (Fin 16) ℤ := fun i j => -(pair i j + pair j i)

def six : Matrix (Fin 6) (Fin 16) ℤ :=
 !![0,1,1,0, 1,2,1,0, 1,1,0,0, 0,0,0,0;
    0,1,1,1, 1,2,1,1, 1,1,0,0, 0,0,0,0;
    -1,-2,-1,0, -2,-2,0,0, -1,0,1,0, 0,0,0,0;
    -1,-1,0,0, -1,0,1,1, 0,1,1,0, 0,0,0,0;
    1,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0;
    0,1,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0]

def K : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,1,0,0,0,0; 1,0,0,0,0,0; 0,0,0,1,0,0;
     0,0,1,0,0,0; 0,0,0,0,-2,1; 0,0,0,0,1,-2]

open scoped Matrix

set_option maxHeartbeats 850000 in
theorem gram : six * G * sixᵀ = K := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

end LocalFifth
