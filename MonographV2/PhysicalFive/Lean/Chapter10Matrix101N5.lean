import Chapter10Matrix101Core

namespace MF25.Tables101.N5
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def A : Mat 9 9 := rows
  [6785063246076382782,
   1312298777026487442,
   3424819405976496419,
   2140006146083342213,
   5021167780471730508,
   752161174168346195,
   7079261401019064363,
   5729372922146886195,
   6769335313334463]

def moves : Fin 9 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6, 7, 8]
def L : List ℕ :=
  [1,
   213,
   26009,
   2146450,
   313022731,
   49200808080,
   4723958631754,
   605773399567638,
   74012397706463277]
def U : List ℕ :=
  [62,
   2076,
   1074244,
   86606343,
   16924413357,
   1424143705954,
   168931056944216,
   55408186494096916,
   5807782051857826782]
private theorem decomposition_0 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 0 j = (tune moves A) 0 j := by decide +kernel
private theorem decomposition_1 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 1 j = (tune moves A) 1 j := by decide +kernel
private theorem decomposition_2 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 2 j = (tune moves A) 2 j := by decide +kernel
private theorem decomposition_3 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 3 j = (tune moves A) 3 j := by decide +kernel
private theorem decomposition_4 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 4 j = (tune moves A) 4 j := by decide +kernel
private theorem decomposition_5 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 5 j = (tune moves A) 5 j := by decide +kernel
private theorem decomposition_6 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 6 j = (tune moves A) 6 j := by decide +kernel
private theorem decomposition_7 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 7 j = (tune moves A) 7 j := by decide +kernel
private theorem decomposition_8 : ∀ j : Fin 9, (low (n:=9) L * high (n:=9) U) 8 j = (tune moves A) 8 j := by decide +kernel

theorem decomposition : low (n:=9) L * high (n:=9) U = tune moves A := by
  ext i j
  fin_cases i
  · exact decomposition_0 j
  · exact decomposition_1 j
  · exact decomposition_2 j
  · exact decomposition_3 j
  · exact decomposition_4 j
  · exact decomposition_5 j
  · exact decomposition_6 j
  · exact decomposition_7 j
  · exact decomposition_8 j

theorem determinant : A.det = 87 :=
  det_value A moves L U _ decomposition (by decide +kernel)

def X : Mat 9 4 := cols
  [6855218725626879020,
   171935161270741387,
   13216560356451773,
   6944014870995491979]

private theorem solved_0 : ∀ j : Fin 4, (A * X) 0 j = (basis short) 0 j := by decide +kernel
private theorem solved_1 : ∀ j : Fin 4, (A * X) 1 j = (basis short) 1 j := by decide +kernel
private theorem solved_2 : ∀ j : Fin 4, (A * X) 2 j = (basis short) 2 j := by decide +kernel
private theorem solved_3 : ∀ j : Fin 4, (A * X) 3 j = (basis short) 3 j := by decide +kernel
private theorem solved_4 : ∀ j : Fin 4, (A * X) 4 j = (basis short) 4 j := by decide +kernel
private theorem solved_5 : ∀ j : Fin 4, (A * X) 5 j = (basis short) 5 j := by decide +kernel
private theorem solved_6 : ∀ j : Fin 4, (A * X) 6 j = (basis short) 6 j := by decide +kernel
private theorem solved_7 : ∀ j : Fin 4, (A * X) 7 j = (basis short) 7 j := by decide +kernel
private theorem solved_8 : ∀ j : Fin 4, (A * X) 8 j = (basis short) 8 j := by decide +kernel

theorem solved : A * X = basis short := by
  ext i j
  fin_cases i
  · exact solved_0 j
  · exact solved_1 j
  · exact solved_2 j
  · exact solved_3 j
  · exact solved_4 j
  · exact solved_5 j
  · exact solved_6 j
  · exact solved_7 j
  · exact solved_8 j

theorem inv_columns : ∀ i j, X i j = A⁻¹ i (short j) :=
  solution A X short (by rw [determinant];decide +kernel) solved

#print axioms determinant
#print axioms inv_columns
end MF25.Tables101.N5
