module

public import Minors.Factor
import all MatrixCertificates.MultiplicationRank32Cert20

/-! The triangular factors certify the sampled determinant. The
matrix on the right is the checked jet array from the legacy proof. -/
@[expose] public section

namespace MultiplicationBudget.Rank32.Minors.Sample20

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def lo0 : Fin 33 → F := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo1 : Fin 33 → F := ![47,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo2 : Fin 33 → F := ![80,95,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo3 : Fin 33 → F := ![67,83,20,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo4 : Fin 33 → F := ![37,87,91,39,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo5 : Fin 33 → F := ![6,37,54,1,36,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo6 : Fin 33 → F := ![75,39,91,99,41,23,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo7 : Fin 33 → F := ![21,11,91,73,21,26,25,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo8 : Fin 33 → F := ![34,43,85,15,85,73,93,72,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo9 : Fin 33 → F := ![93,54,98,100,16,41,11,32,100,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo10 : Fin 33 → F := ![76,9,22,20,95,8,73,45,75,85,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo11 : Fin 33 → F := ![18,97,11,57,41,27,64,33,78,41,100,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo12 : Fin 33 → F := ![88,8,29,46,80,15,57,16,63,11,97,61,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo13 : Fin 33 → F := ![80,19,6,36,42,89,29,22,40,11,30,35,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo14 : Fin 33 → F := ![20,95,14,75,51,52,26,4,7,84,57,97,48,9,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo15 : Fin 33 → F := ![16,35,86,28,33,72,17,4,81,79,75,93,46,34,76,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo16 : Fin 33 → F := ![22,56,83,42,70,5,91,51,96,82,47,25,73,17,53,30,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo17 : Fin 33 → F := ![2,82,83,71,100,91,6,23,51,40,16,38,96,93,85,6,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo18 : Fin 33 → F := ![59,42,77,32,97,46,42,25,47,52,11,29,20,31,59,96,70,73,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo19 : Fin 33 → F := ![22,27,48,99,31,28,8,88,68,43,57,70,42,62,65,76,57,74,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo20 : Fin 33 → F := ![64,18,32,30,45,10,52,18,2,55,87,48,2,66,56,91,62,81,13,1,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo21 : Fin 33 → F := ![100,98,33,20,14,71,86,22,60,62,88,56,87,30,77,81,29,27,15,44,58,1,0,0,0,0,0,0,0,0,0,0,0]
private def lo22 : Fin 33 → F := ![33,4,14,32,2,76,49,28,92,100,17,14,51,79,81,100,68,56,48,97,13,15,1,0,0,0,0,0,0,0,0,0,0]
private def lo23 : Fin 33 → F := ![58,12,69,59,20,33,63,87,51,79,88,99,82,2,100,99,99,26,38,31,43,90,95,1,0,0,0,0,0,0,0,0,0]
private def lo24 : Fin 33 → F := ![16,6,17,10,94,47,10,70,99,73,9,2,51,63,28,31,56,34,5,79,3,84,15,49,1,0,0,0,0,0,0,0,0]
private def lo25 : Fin 33 → F := ![98,5,23,2,25,65,98,26,86,88,22,18,14,71,16,66,29,54,35,35,11,8,90,38,48,1,0,0,0,0,0,0,0]
private def lo26 : Fin 33 → F := ![81,14,46,15,27,49,79,43,68,37,57,89,91,21,42,57,13,28,53,13,79,52,9,46,57,19,1,0,0,0,0,0,0]
private def lo27 : Fin 33 → F := ![41,70,86,7,16,46,11,20,55,2,61,83,87,49,5,85,89,85,87,95,93,64,87,76,68,6,67,1,0,0,0,0,0]
private def lo28 : Fin 33 → F := ![0,18,10,48,93,60,76,59,6,94,8,31,1,21,46,77,32,83,31,3,92,56,68,64,96,65,30,73,1,0,0,0,0]
private def lo29 : Fin 33 → F := ![23,6,8,52,55,44,88,13,79,60,5,30,80,95,37,66,31,14,32,46,82,79,23,2,9,30,58,68,10,1,0,0,0]
private def lo30 : Fin 33 → F := ![94,96,64,52,31,78,81,8,8,3,17,76,80,94,51,83,37,51,12,53,19,96,41,70,20,97,32,55,19,32,1,0,0]
private def lo31 : Fin 33 → F := ![93,51,26,93,51,9,66,41,56,66,28,2,79,23,8,36,73,83,59,7,28,31,39,12,83,29,51,95,2,38,17,1,0]
private def lo32 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,38,0,48,32,1]

private def lowerData : M := ![lo0,lo1,lo2,lo3,lo4,lo5,lo6,lo7,lo8,lo9,lo10,lo11,lo12,lo13,lo14,lo15,lo16,lo17,lo18,lo19,lo20,lo21,lo22,lo23,lo24,lo25,lo26,lo27,lo28,lo29,lo30,lo31,lo32]

private def hi0 : Fin 33 → F := ![76,41,8,54,61,33,4,27,1,32,37,87,57,88,34,78,46,85,85,94,14,61,9,86,30,73,15,1,32,80,87,8,22]
private def hi1 : Fin 33 → F := ![0,52,71,30,87,90,34,64,7,65,51,16,12,91,79,31,77,93,72,53,35,70,81,98,12,85,24,55,12,97,30,10,59]
private def hi2 : Fin 33 → F := ![0,0,46,16,90,29,40,51,98,21,33,50,48,4,78,8,85,81,53,85,77,88,63,59,74,61,17,49,39,61,67,61,51]
private def hi3 : Fin 33 → F := ![0,0,0,65,92,49,95,77,76,93,56,36,18,93,90,64,67,81,91,11,68,87,28,60,36,44,4,45,22,78,3,22,76]
private def hi4 : Fin 33 → F := ![0,0,0,0,100,91,26,23,60,100,87,54,14,11,81,15,40,27,82,53,85,4,90,90,92,20,41,75,35,33,84,89,1]
private def hi5 : Fin 33 → F := ![0,0,0,0,0,49,24,35,64,46,87,71,74,14,46,16,96,80,11,56,21,40,56,79,88,76,23,43,21,72,39,51,71]
private def hi6 : Fin 33 → F := ![0,0,0,0,0,0,3,35,88,23,62,62,55,70,51,9,73,8,34,10,78,38,38,80,98,71,1,54,98,2,28,99,87]
private def hi7 : Fin 33 → F := ![0,0,0,0,0,0,0,31,68,3,16,39,99,35,31,78,0,68,95,18,56,76,24,33,58,54,30,11,13,52,82,36,76]
private def hi8 : Fin 33 → F := ![0,0,0,0,0,0,0,0,3,28,19,84,23,49,46,39,61,97,97,20,64,3,57,33,65,56,45,58,98,14,38,45,32]
private def hi9 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,90,41,62,12,29,62,69,93,28,44,20,34,10,45,13,54,11,66,46,70,30,21,50,65]
private def hi10 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,12,21,73,73,7,94,66,81,98,35,75,72,29,85,12,85,40,11,21,47,39,41,51]
private def hi11 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,91,63,32,12,1,53,53,24,1,40,24,81,38,74,46,93,17,16,14,6,16,57]
private def hi12 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,81,87,21,62,47,34,84,71,84,85,98,85,75,46,65,19,28,30,73,33,33]
private def hi13 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,83,14,100,88,73,32,28,77,39,71,15,20,2,87,74,7,99,65,7,91]
private def hi14 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,3,36,7,26,41,25,36,58,96,67,89,82,9,39,19,10,67,63]
private def hi15 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,62,3,83,27,92,56,53,92,70,22,9,26,7,21,81,17,62]
private def hi16 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,73,97,3,1,14,47,80,76,96,68,39,57,51,5,71,76,4]
private def hi17 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,65,39,59,30,47,14,89,12,14,56,52,67,12,4,51]
private def hi18 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,28,92,78,19,68,91,16,82,98,6,62,100,26,57]
private def hi19 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,94,76,80,84,96,66,62,17,45,23,20,69,28,5]
private def hi20 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,64,37,40,52,79,62,39,63,39,61,18,76]
private def hi21 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,34,67,81,86,30,8,36,16,16,89,22]
private def hi22 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,44,74,99,86,93,56,10,1,69,6]
private def hi23 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,54,9,85,10,99,70,28,94,35]
private def hi24 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,70,90,48,12,17,70,26,9]
private def hi25 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,88,66,20,37,33,4,12]
private def hi26 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,70,23,5,60,79,34]
private def hi27 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,37,70,64,62,36]
private def hi28 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,49,73,77,45]
private def hi29 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,75,69,68]
private def hi30 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,25,16]
private def hi31 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,8]
private def hi32 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,82]

private def upperData : M := ![hi0,hi1,hi2,hi3,hi4,hi5,hi6,hi7,hi8,hi9,hi10,hi11,hi12,hi13,hi14,hi15,hi16,hi17,hi18,hi19,hi20,hi21,hi22,hi23,hi24,hi25,hi26,hi27,hi28,hi29,hi30,hi31,hi32]

private def lo : M := fun i j => if i < j then 0 else lowerData i j

private def hi : M := fun i j => if j < i then 0 else upperData i j

private theorem lower : lo.IsLowerTriangular := by
  intro i j he
  exact ite_eq_left (show i < j from he)

private theorem upper : hi.IsUpperTriangular := by
  intro i j he
  exact ite_eq_left (show j < i from he)

private theorem row0 : ∀ j, (lo*hi) 0 j = C20.a (swapRows 0) j := by decide +kernel
private theorem row1 : ∀ j, (lo*hi) 1 j = C20.a (swapRows 1) j := by decide +kernel
private theorem row2 : ∀ j, (lo*hi) 2 j = C20.a (swapRows 2) j := by decide +kernel
private theorem row3 : ∀ j, (lo*hi) 3 j = C20.a (swapRows 3) j := by decide +kernel
private theorem row4 : ∀ j, (lo*hi) 4 j = C20.a (swapRows 4) j := by decide +kernel
private theorem row5 : ∀ j, (lo*hi) 5 j = C20.a (swapRows 5) j := by decide +kernel
private theorem row6 : ∀ j, (lo*hi) 6 j = C20.a (swapRows 6) j := by decide +kernel
private theorem row7 : ∀ j, (lo*hi) 7 j = C20.a (swapRows 7) j := by decide +kernel
private theorem row8 : ∀ j, (lo*hi) 8 j = C20.a (swapRows 8) j := by decide +kernel
private theorem row9 : ∀ j, (lo*hi) 9 j = C20.a (swapRows 9) j := by decide +kernel
private theorem row10 : ∀ j, (lo*hi) 10 j = C20.a (swapRows 10) j := by decide +kernel
private theorem row11 : ∀ j, (lo*hi) 11 j = C20.a (swapRows 11) j := by decide +kernel
private theorem row12 : ∀ j, (lo*hi) 12 j = C20.a (swapRows 12) j := by decide +kernel
private theorem row13 : ∀ j, (lo*hi) 13 j = C20.a (swapRows 13) j := by decide +kernel
private theorem row14 : ∀ j, (lo*hi) 14 j = C20.a (swapRows 14) j := by decide +kernel
private theorem row15 : ∀ j, (lo*hi) 15 j = C20.a (swapRows 15) j := by decide +kernel
private theorem row16 : ∀ j, (lo*hi) 16 j = C20.a (swapRows 16) j := by decide +kernel
private theorem row17 : ∀ j, (lo*hi) 17 j = C20.a (swapRows 17) j := by decide +kernel
private theorem row18 : ∀ j, (lo*hi) 18 j = C20.a (swapRows 18) j := by decide +kernel
private theorem row19 : ∀ j, (lo*hi) 19 j = C20.a (swapRows 19) j := by decide +kernel
private theorem row20 : ∀ j, (lo*hi) 20 j = C20.a (swapRows 20) j := by decide +kernel
private theorem row21 : ∀ j, (lo*hi) 21 j = C20.a (swapRows 21) j := by decide +kernel
private theorem row22 : ∀ j, (lo*hi) 22 j = C20.a (swapRows 22) j := by decide +kernel
private theorem row23 : ∀ j, (lo*hi) 23 j = C20.a (swapRows 23) j := by decide +kernel
private theorem row24 : ∀ j, (lo*hi) 24 j = C20.a (swapRows 24) j := by decide +kernel
private theorem row25 : ∀ j, (lo*hi) 25 j = C20.a (swapRows 25) j := by decide +kernel
private theorem row26 : ∀ j, (lo*hi) 26 j = C20.a (swapRows 26) j := by decide +kernel
private theorem row27 : ∀ j, (lo*hi) 27 j = C20.a (swapRows 27) j := by decide +kernel
private theorem row28 : ∀ j, (lo*hi) 28 j = C20.a (swapRows 28) j := by decide +kernel
private theorem row29 : ∀ j, (lo*hi) 29 j = C20.a (swapRows 29) j := by decide +kernel
private theorem row30 : ∀ j, (lo*hi) 30 j = C20.a (swapRows 30) j := by decide +kernel
private theorem row31 : ∀ j, (lo*hi) 31 j = C20.a (swapRows 31) j := by decide +kernel
private theorem row32 : ∀ j, (lo*hi) 32 j = C20.a (swapRows 32) j := by decide +kernel

private theorem lu : lo * hi = C20.a.submatrix swapRows id := by
  ext i j
  fin_cases i
  · exact row0 j
  · exact row1 j
  · exact row2 j
  · exact row3 j
  · exact row4 j
  · exact row5 j
  · exact row6 j
  · exact row7 j
  · exact row8 j
  · exact row9 j
  · exact row10 j
  · exact row11 j
  · exact row12 j
  · exact row13 j
  · exact row14 j
  · exact row15 j
  · exact row16 j
  · exact row17 j
  · exact row18 j
  · exact row19 j
  · exact row20 j
  · exact row21 j
  · exact row22 j
  · exact row23 j
  · exact row24 j
  · exact row25 j
  · exact row26 j
  · exact row27 j
  · exact row28 j
  · exact row29 j
  · exact row30 j
  · exact row31 j
  · exact row32 j

theorem sampled : (jac .product20 F).det = 85 := by
  rw [C20.ca_all,factor_det _ lo hi lower upper lu]
  decide +kernel

end MultiplicationBudget.Rank32.Minors.Sample20
