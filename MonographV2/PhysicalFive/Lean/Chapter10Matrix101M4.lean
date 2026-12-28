import Chapter10Matrix101Core

namespace MF25.Tables101.M4
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def A : Mat 4 4 := rows [26341558,
   18090072,
   98949265,
   130704143]

def moves : Fin 4 → Fin 4 := ![0, 1, 2, 3]
def L : List ℕ :=
  [1,
   182,
   19277,
   2152894]
def U : List ℕ :=
  [54,
   3937,
   1337927,
   53633420]
private theorem decomposition_0 : ∀ j : Fin 4, (low (n:=4) L * high (n:=4) U) 0 j = (tune moves A) 0 j := by decide +kernel
private theorem decomposition_1 : ∀ j : Fin 4, (low (n:=4) L * high (n:=4) U) 1 j = (tune moves A) 1 j := by decide +kernel
private theorem decomposition_2 : ∀ j : Fin 4, (low (n:=4) L * high (n:=4) U) 2 j = (tune moves A) 2 j := by decide +kernel
private theorem decomposition_3 : ∀ j : Fin 4, (low (n:=4) L * high (n:=4) U) 3 j = (tune moves A) 3 j := by decide +kernel

theorem decomposition : low (n:=4) L * high (n:=4) U = tune moves A := by
  ext i j
  fin_cases i
  · exact decomposition_0 j
  · exact decomposition_1 j
  · exact decomposition_2 j
  · exact decomposition_3 j

theorem determinant : A.det = 20 :=
  det_value A moves L U _ decomposition (by decide +kernel)

#print axioms determinant
end MF25.Tables101.M4
