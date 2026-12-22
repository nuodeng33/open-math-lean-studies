module

public import Minors.Factor
import all MatrixCertificates.MultiplicationRank32Cert16

/-! The triangular factors certify the sampled determinant. The
matrix on the right is the checked jet array from the legacy proof. -/
@[expose] public section

namespace MultiplicationBudget.Rank32.Minors.Sample16

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def lo0 : Fin 33 → F := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo1 : Fin 33 → F := ![11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo2 : Fin 33 → F := ![17,26,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo3 : Fin 33 → F := ![48,20,78,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo4 : Fin 33 → F := ![78,62,82,39,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo5 : Fin 33 → F := ![89,97,39,91,87,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo6 : Fin 33 → F := ![83,97,40,13,36,42,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo7 : Fin 33 → F := ![49,76,84,19,99,99,20,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo8 : Fin 33 → F := ![11,3,14,84,5,72,23,58,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo9 : Fin 33 → F := ![68,68,21,7,15,29,43,24,63,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo10 : Fin 33 → F := ![50,70,3,76,34,55,84,23,100,22,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo11 : Fin 33 → F := ![95,21,53,97,47,28,17,97,60,97,65,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo12 : Fin 33 → F := ![60,40,72,69,24,2,26,91,44,22,1,11,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo13 : Fin 33 → F := ![57,21,17,76,76,80,21,41,49,70,63,89,14,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo14 : Fin 33 → F := ![76,55,33,17,9,58,97,24,74,29,64,51,60,46,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo15 : Fin 33 → F := ![93,40,72,46,39,16,97,11,69,11,21,88,50,68,93,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo16 : Fin 33 → F := ![48,88,50,28,90,86,96,76,37,55,99,17,84,9,83,100,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo17 : Fin 33 → F := ![66,48,17,23,68,33,39,47,68,60,65,24,2,40,69,79,20,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo18 : Fin 33 → F := ![11,54,29,20,46,14,21,72,13,48,48,43,72,4,6,85,44,32,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo19 : Fin 33 → F := ![22,97,2,50,15,31,46,14,98,46,34,6,36,100,51,58,63,81,80,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo20 : Fin 33 → F := ![87,9,55,33,12,80,37,91,40,88,98,65,88,66,99,70,76,48,10,9,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo21 : Fin 33 → F := ![7,53,19,32,48,10,75,33,74,93,12,87,78,19,45,5,59,23,78,77,68,1,0,0,0,0,0,0,0,0,0,0,0]
private def lo22 : Fin 33 → F := ![24,55,15,35,86,85,35,46,19,80,57,47,54,6,39,81,73,38,89,0,63,34,1,0,0,0,0,0,0,0,0,0,0]
private def lo23 : Fin 33 → F := ![84,16,28,43,42,21,73,39,22,60,7,84,35,29,21,39,77,55,74,66,88,26,61,1,0,0,0,0,0,0,0,0,0]
private def lo24 : Fin 33 → F := ![81,46,72,85,71,49,93,55,35,1,73,71,42,12,9,8,35,36,21,11,9,92,82,52,1,0,0,0,0,0,0,0,0]
private def lo25 : Fin 33 → F := ![86,15,3,3,75,47,25,65,77,77,26,57,9,67,40,0,97,93,50,36,70,51,66,37,88,1,0,0,0,0,0,0,0]
private def lo26 : Fin 33 → F := ![68,28,27,100,84,80,25,81,8,34,47,1,92,62,78,52,27,85,53,35,90,12,65,84,30,84,1,0,0,0,0,0,0]
private def lo27 : Fin 33 → F := ![48,27,61,22,57,14,65,99,80,39,35,92,45,82,23,82,70,47,32,53,39,2,90,64,3,83,42,1,0,0,0,0,0]
private def lo28 : Fin 33 → F := ![0,62,66,31,57,86,31,11,45,76,4,72,25,83,15,3,9,26,11,68,69,84,13,58,70,36,38,65,1,0,0,0,0]
private def lo29 : Fin 33 → F := ![56,72,93,57,89,25,2,67,89,99,37,88,55,98,56,10,8,85,14,77,83,49,78,48,53,66,43,49,66,1,0,0,0]
private def lo30 : Fin 33 → F := ![98,42,9,5,59,9,55,73,31,35,63,98,55,27,63,49,80,5,46,55,48,17,56,12,79,87,44,75,55,14,1,0,0]
private def lo31 : Fin 33 → F := ![73,97,21,82,97,39,0,75,49,19,97,1,13,90,92,27,92,19,40,48,24,78,64,10,60,24,5,88,55,90,88,1,0]
private def lo32 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15,48,88,98,32,1]

private def lowerData : M := ![lo0,lo1,lo2,lo3,lo4,lo5,lo6,lo7,lo8,lo9,lo10,lo11,lo12,lo13,lo14,lo15,lo16,lo17,lo18,lo19,lo20,lo21,lo22,lo23,lo24,lo25,lo26,lo27,lo28,lo29,lo30,lo31,lo32]

private def hi0 : Fin 33 → F := ![88,90,15,76,26,24,47,90,37,73,56,19,2,52,48,5,29,68,55,92,69,46,20,34,33,50,67,1,32,80,87,80,84]
private def hi1 : Fin 33 → F := ![0,72,67,2,18,40,42,74,62,70,76,85,70,82,25,66,88,45,87,17,67,26,86,33,17,12,5,91,53,48,31,71,56]
private def hi2 : Fin 33 → F := ![0,0,93,8,70,7,35,95,13,33,51,27,34,31,83,12,74,48,36,100,95,77,85,48,68,64,30,42,100,39,17,66,90]
private def hi3 : Fin 33 → F := ![0,0,0,97,22,87,59,1,66,63,69,58,80,95,64,39,39,2,79,68,0,27,62,62,92,0,36,8,10,100,5,70,89]
private def hi4 : Fin 33 → F := ![0,0,0,0,58,76,60,4,90,80,13,51,69,97,72,59,27,77,97,87,5,96,42,100,79,39,24,19,75,75,12,70,92]
private def hi5 : Fin 33 → F := ![0,0,0,0,0,94,31,68,15,57,78,79,23,61,45,98,86,76,12,25,53,72,100,16,8,32,34,95,73,80,50,51,33]
private def hi6 : Fin 33 → F := ![0,0,0,0,0,0,32,58,58,30,90,22,13,12,36,12,52,90,10,96,47,66,63,19,80,11,5,86,89,94,4,65,55]
private def hi7 : Fin 33 → F := ![0,0,0,0,0,0,0,44,8,61,88,54,31,68,56,64,92,84,64,71,57,81,9,30,76,41,22,85,93,22,97,98,58]
private def hi8 : Fin 33 → F := ![0,0,0,0,0,0,0,0,23,49,81,46,1,92,39,80,90,45,17,98,52,96,91,8,12,27,84,67,42,52,63,70,2]
private def hi9 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,32,46,33,70,12,5,16,47,11,72,56,49,36,45,6,40,8,15,8,9,24,62,11,62]
private def hi10 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,55,52,35,73,58,3,95,31,64,67,75,2,84,54,81,30,58,9,29,5,9,74,57]
private def hi11 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,40,55,2,74,51,9,92,75,79,15,50,19,88,60,37,62,87,22,73,88,50,59]
private def hi12 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,10,93,68,46,8,76,24,26,68,83,33,47,51,78,20,36,9,56,31,24,38]
private def hi13 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,72,99,86,51,74,48,7,43,6,78,8,62,4,91,19,85,70,40,97,33]
private def hi14 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,45,3,53,65,60,19,100,75,68,72,6,6,82,54,77,72,22,12,29]
private def hi15 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,93,70,61,13,42,7,17,15,9,98,48,58,27,8,50,85,89]
private def hi16 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,81,80,51,0,53,30,42,83,65,80,92,45,95,57,15,13]
private def hi17 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,81,4,3,8,76,84,46,23,44,59,99,7,64,12,23]
private def hi18 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17,54,54,56,89,88,48,23,80,36,71,76,49,69,24]
private def hi19 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,67,50,9,80,68,51,17,39,4,35,15,59,58]
private def hi20 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,65,40,16,19,55,31,52,42,39,68,37,50]
private def hi21 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,54,93,55,67,32,19,83,17,55,88,12]
private def hi22 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,32,98,10,44,7,59,38,80,47,51]
private def hi23 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,82,58,60,92,65,43,21,74,27,34]
private def hi24 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,99,85,47,85,63,95,62,91,96]
private def hi25 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85,84,58,71,7,43,75,55]
private def hi26 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,9,100,28,92,14,46]
private def hi27 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,80,84,87,10,30]
private def hi28 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,15,90,28,72]
private def hi29 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,31,8,21]
private def hi30 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,91,83,60]
private def hi31 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,0]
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

private theorem row0 : ∀ j, (lo*hi) 0 j = C16.a (swapRows 0) j := by decide +kernel
private theorem row1 : ∀ j, (lo*hi) 1 j = C16.a (swapRows 1) j := by decide +kernel
private theorem row2 : ∀ j, (lo*hi) 2 j = C16.a (swapRows 2) j := by decide +kernel
private theorem row3 : ∀ j, (lo*hi) 3 j = C16.a (swapRows 3) j := by decide +kernel
private theorem row4 : ∀ j, (lo*hi) 4 j = C16.a (swapRows 4) j := by decide +kernel
private theorem row5 : ∀ j, (lo*hi) 5 j = C16.a (swapRows 5) j := by decide +kernel
private theorem row6 : ∀ j, (lo*hi) 6 j = C16.a (swapRows 6) j := by decide +kernel
private theorem row7 : ∀ j, (lo*hi) 7 j = C16.a (swapRows 7) j := by decide +kernel
private theorem row8 : ∀ j, (lo*hi) 8 j = C16.a (swapRows 8) j := by decide +kernel
private theorem row9 : ∀ j, (lo*hi) 9 j = C16.a (swapRows 9) j := by decide +kernel
private theorem row10 : ∀ j, (lo*hi) 10 j = C16.a (swapRows 10) j := by decide +kernel
private theorem row11 : ∀ j, (lo*hi) 11 j = C16.a (swapRows 11) j := by decide +kernel
private theorem row12 : ∀ j, (lo*hi) 12 j = C16.a (swapRows 12) j := by decide +kernel
private theorem row13 : ∀ j, (lo*hi) 13 j = C16.a (swapRows 13) j := by decide +kernel
private theorem row14 : ∀ j, (lo*hi) 14 j = C16.a (swapRows 14) j := by decide +kernel
private theorem row15 : ∀ j, (lo*hi) 15 j = C16.a (swapRows 15) j := by decide +kernel
private theorem row16 : ∀ j, (lo*hi) 16 j = C16.a (swapRows 16) j := by decide +kernel
private theorem row17 : ∀ j, (lo*hi) 17 j = C16.a (swapRows 17) j := by decide +kernel
private theorem row18 : ∀ j, (lo*hi) 18 j = C16.a (swapRows 18) j := by decide +kernel
private theorem row19 : ∀ j, (lo*hi) 19 j = C16.a (swapRows 19) j := by decide +kernel
private theorem row20 : ∀ j, (lo*hi) 20 j = C16.a (swapRows 20) j := by decide +kernel
private theorem row21 : ∀ j, (lo*hi) 21 j = C16.a (swapRows 21) j := by decide +kernel
private theorem row22 : ∀ j, (lo*hi) 22 j = C16.a (swapRows 22) j := by decide +kernel
private theorem row23 : ∀ j, (lo*hi) 23 j = C16.a (swapRows 23) j := by decide +kernel
private theorem row24 : ∀ j, (lo*hi) 24 j = C16.a (swapRows 24) j := by decide +kernel
private theorem row25 : ∀ j, (lo*hi) 25 j = C16.a (swapRows 25) j := by decide +kernel
private theorem row26 : ∀ j, (lo*hi) 26 j = C16.a (swapRows 26) j := by decide +kernel
private theorem row27 : ∀ j, (lo*hi) 27 j = C16.a (swapRows 27) j := by decide +kernel
private theorem row28 : ∀ j, (lo*hi) 28 j = C16.a (swapRows 28) j := by decide +kernel
private theorem row29 : ∀ j, (lo*hi) 29 j = C16.a (swapRows 29) j := by decide +kernel
private theorem row30 : ∀ j, (lo*hi) 30 j = C16.a (swapRows 30) j := by decide +kernel
private theorem row31 : ∀ j, (lo*hi) 31 j = C16.a (swapRows 31) j := by decide +kernel
private theorem row32 : ∀ j, (lo*hi) 32 j = C16.a (swapRows 32) j := by decide +kernel

private theorem lu : lo * hi = C16.a.submatrix swapRows id := by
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

theorem sampled : (jac .square16 F).det = 35 := by
  rw [C16.ca_all,factor_det _ lo hi lower upper lu]
  decide +kernel

end MultiplicationBudget.Rank32.Minors.Sample16
