import Chapter10Matrix101Core

namespace MF25.Tables101.M5
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def A : Mat 5 5 := rows [16669339830,
   16661088344,
   7615142033,
   20800234255,
   11915055027]

def moves : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
def L : List ℕ :=
  [1,
   182,
   19277,
   2152894,
   362989469]
def U : List ℕ :=
  [54,
   3937,
   1337927,
   53633420,
   20540790718]
private theorem decomposition_0 : ∀ j : Fin 5, (low (n:=5) L * high (n:=5) U) 0 j = (tune moves A) 0 j := by decide +kernel
private theorem decomposition_1 : ∀ j : Fin 5, (low (n:=5) L * high (n:=5) U) 1 j = (tune moves A) 1 j := by decide +kernel
private theorem decomposition_2 : ∀ j : Fin 5, (low (n:=5) L * high (n:=5) U) 2 j = (tune moves A) 2 j := by decide +kernel
private theorem decomposition_3 : ∀ j : Fin 5, (low (n:=5) L * high (n:=5) U) 3 j = (tune moves A) 3 j := by decide +kernel
private theorem decomposition_4 : ∀ j : Fin 5, (low (n:=5) L * high (n:=5) U) 4 j = (tune moves A) 4 j := by decide +kernel

theorem decomposition : low (n:=5) L * high (n:=5) U = tune moves A := by
  ext i j
  fin_cases i
  · exact decomposition_0 j
  · exact decomposition_1 j
  · exact decomposition_2 j
  · exact decomposition_3 j
  · exact decomposition_4 j

theorem determinant : A.det = 5 :=
  det_value A moves L U _ decomposition (by decide +kernel)

#print axioms determinant
end MF25.Tables101.M5
