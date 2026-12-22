module

public import Minors.Factor
import all MatrixCertificates.MultiplicationRank32Cert24

/-! The triangular factors certify the sampled determinant. The
matrix on the right is the checked jet array from the legacy proof. -/
@[expose] public section

namespace MultiplicationBudget.Rank32.Minors.Sample24

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def lo0 : Fin 33 → F := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo1 : Fin 33 → F := ![90,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo2 : Fin 33 → F := ![44,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo3 : Fin 33 → F := ![97,69,29,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo4 : Fin 33 → F := ![69,85,82,89,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo5 : Fin 33 → F := ![16,62,78,3,20,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo6 : Fin 33 → F := ![30,27,54,35,88,47,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo7 : Fin 33 → F := ![94,83,100,15,19,72,39,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo8 : Fin 33 → F := ![73,26,19,26,99,49,50,18,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo9 : Fin 33 → F := ![82,19,65,85,21,15,23,96,31,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo10 : Fin 33 → F := ![82,67,29,82,75,12,2,76,38,15,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo11 : Fin 33 → F := ![75,10,2,81,22,64,82,9,73,45,46,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo12 : Fin 33 → F := ![58,96,21,75,1,52,25,8,32,67,87,96,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo13 : Fin 33 → F := ![55,1,45,97,66,25,98,68,5,60,57,88,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo14 : Fin 33 → F := ![7,76,76,4,39,72,33,61,45,51,8,46,8,37,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo15 : Fin 33 → F := ![22,9,45,79,86,7,70,34,80,69,22,24,91,32,50,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo16 : Fin 33 → F := ![53,88,59,66,20,96,98,76,60,62,6,62,66,21,53,62,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo17 : Fin 33 → F := ![61,75,15,11,74,43,27,20,48,15,82,71,54,43,100,60,48,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo18 : Fin 33 → F := ![24,75,42,35,1,79,18,14,51,87,60,100,89,6,71,5,35,69,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo19 : Fin 33 → F := ![27,60,85,20,67,78,99,92,80,54,3,98,37,43,6,58,45,4,82,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo20 : Fin 33 → F := ![65,49,65,16,95,28,92,35,72,76,59,66,19,83,1,49,28,59,87,32,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo21 : Fin 33 → F := ![99,44,67,44,44,51,2,5,37,24,6,96,36,74,9,19,35,47,76,93,85,1,0,0,0,0,0,0,0,0,0,0,0]
private def lo22 : Fin 33 → F := ![8,49,28,33,62,15,10,37,73,28,6,84,90,28,37,23,63,98,74,7,100,54,1,0,0,0,0,0,0,0,0,0,0]
private def lo23 : Fin 33 → F := ![38,12,45,45,98,37,37,44,79,81,12,42,96,36,21,52,97,31,10,30,40,96,32,1,0,0,0,0,0,0,0,0,0]
private def lo24 : Fin 33 → F := ![28,24,13,89,19,96,47,69,54,40,64,63,97,2,0,63,77,50,85,39,39,51,9,24,1,0,0,0,0,0,0,0,0]
private def lo25 : Fin 33 → F := ![71,71,87,35,15,95,97,5,5,33,13,57,1,62,28,47,18,67,75,78,15,31,30,97,72,1,0,0,0,0,0,0,0]
private def lo26 : Fin 33 → F := ![47,46,2,43,82,68,100,27,86,44,63,40,26,95,0,65,52,87,30,90,97,35,10,99,56,58,1,0,0,0,0,0,0]
private def lo27 : Fin 33 → F := ![11,38,86,48,6,55,82,39,37,91,49,38,91,39,70,65,64,59,25,33,93,13,71,13,98,35,21,1,0,0,0,0,0]
private def lo28 : Fin 33 → F := ![0,17,10,62,36,7,99,56,15,82,82,11,22,13,10,57,65,63,44,48,20,81,53,75,37,43,63,54,1,0,0,0,0]
private def lo29 : Fin 33 → F := ![78,44,58,32,34,86,34,18,10,38,36,0,86,65,22,2,15,73,12,23,33,96,91,78,75,52,97,89,86,1,0,0,0]
private def lo30 : Fin 33 → F := ![81,23,7,99,9,6,90,16,86,42,40,6,39,31,56,97,4,71,5,10,42,96,76,23,79,26,25,35,17,32,1,0,0]
private def lo31 : Fin 33 → F := ![64,63,4,11,96,28,19,12,88,71,62,61,30,29,99,26,69,6,44,55,82,15,2,18,83,32,62,74,64,39,45,1,0]
private def lo32 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,12,32,35,32,1]

private def lowerData : M := ![lo0,lo1,lo2,lo3,lo4,lo5,lo6,lo7,lo8,lo9,lo10,lo11,lo12,lo13,lo14,lo15,lo16,lo17,lo18,lo19,lo20,lo21,lo22,lo23,lo24,lo25,lo26,lo27,lo28,lo29,lo30,lo31,lo32]

private def hi0 : Fin 33 → F := ![92,39,5,59,76,8,33,46,84,62,78,3,96,10,58,64,28,45,59,65,60,82,17,39,23,93,62,1,32,80,87,63,43]
private def hi1 : Fin 33 → F := ![0,90,37,25,88,47,4,46,86,46,88,78,91,53,79,62,70,76,66,5,51,17,1,41,24,14,27,12,50,91,26,83,37]
private def hi2 : Fin 33 → F := ![0,0,38,35,69,21,35,91,75,66,26,65,66,36,2,83,35,64,35,37,61,17,9,46,100,55,31,10,10,76,87,11,74]
private def hi3 : Fin 33 → F := ![0,0,0,18,53,52,59,45,95,79,45,82,62,24,15,6,38,72,41,87,0,15,8,35,41,36,82,99,27,82,37,76,72]
private def hi4 : Fin 33 → F := ![0,0,0,0,31,15,75,57,61,62,63,28,62,19,5,43,6,90,61,96,64,6,87,36,84,86,68,88,19,7,52,16,22]
private def hi5 : Fin 33 → F := ![0,0,0,0,0,45,63,28,18,85,86,17,36,25,45,64,37,99,69,34,77,26,81,59,58,68,94,40,0,10,1,82,36]
private def hi6 : Fin 33 → F := ![0,0,0,0,0,0,76,78,35,4,13,11,58,2,8,39,69,76,67,66,50,85,61,92,91,18,39,57,94,20,86,0,91]
private def hi7 : Fin 33 → F := ![0,0,0,0,0,0,0,28,77,23,21,23,61,57,83,38,10,18,9,45,32,11,71,68,24,59,60,54,42,11,47,69,12]
private def hi8 : Fin 33 → F := ![0,0,0,0,0,0,0,0,27,57,96,34,26,27,4,10,63,97,79,78,96,79,28,2,3,86,4,33,61,79,52,48,73]
private def hi9 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,84,75,52,41,77,7,58,91,96,16,1,98,14,45,57,86,31,35,52,55,6,30,92,88]
private def hi10 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,37,29,72,85,36,6,26,11,14,98,60,86,11,90,71,23,31,100,47,66,76,84,39]
private def hi11 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,100,70,71,46,70,96,63,91,46,14,85,98,3,90,95,80,32,35,5,81,85,26]
private def hi12 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,96,76,91,70,65,86,10,14,42,38,26,36,68,1,12,8,75,74,59,57,41]
private def hi13 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,38,53,99,91,28,1,15,94,96,10,31,21,53,5,75,73,50,12,14,35]
private def hi14 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,71,42,16,48,62,24,99,28,18,30,39,89,17,100,55,27,91,92]
private def hi15 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,58,77,85,29,33,38,72,12,17,0,99,1,3,61,56,36,69]
private def hi16 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,97,30,10,75,13,56,37,32,70,48,65,97,39,69,46,61]
private def hi17 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,24,3,2,3,21,92,22,3,95,18,94,96,27,25,32]
private def hi18 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,41,77,35,79,65,83,62,61,99,73,72,71,91,25,16]
private def hi19 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,30,34,72,62,83,7,41,93,48,66,100,92,52]
private def hi20 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,88,0,82,48,91,86,28,82,79,76,39,29]
private def hi21 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,98,33,16,62,37,21,37,54,23,68,32,64]
private def hi22 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,18,36,85,90,97,0,57,10,13,91]
private def hi23 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,55,48,49,5,32,80,13,50,71,63]
private def hi24 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,50,16,46,49,56,22,30,0]
private def hi25 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,98,59,30,87,24,6,49]
private def hi26 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,85,86,100,53,63,91]
private def hi27 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,84,64,95,80,15,54]
private def hi28 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,16,27,58,80]
private def hi29 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,67,65,63]
private def hi30 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,99,31]
private def hi31 : Fin 33 → F := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,29]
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

private theorem row0 : ∀ j, (lo*hi) 0 j = C24.a (swapRows 0) j := by decide +kernel
private theorem row1 : ∀ j, (lo*hi) 1 j = C24.a (swapRows 1) j := by decide +kernel
private theorem row2 : ∀ j, (lo*hi) 2 j = C24.a (swapRows 2) j := by decide +kernel
private theorem row3 : ∀ j, (lo*hi) 3 j = C24.a (swapRows 3) j := by decide +kernel
private theorem row4 : ∀ j, (lo*hi) 4 j = C24.a (swapRows 4) j := by decide +kernel
private theorem row5 : ∀ j, (lo*hi) 5 j = C24.a (swapRows 5) j := by decide +kernel
private theorem row6 : ∀ j, (lo*hi) 6 j = C24.a (swapRows 6) j := by decide +kernel
private theorem row7 : ∀ j, (lo*hi) 7 j = C24.a (swapRows 7) j := by decide +kernel
private theorem row8 : ∀ j, (lo*hi) 8 j = C24.a (swapRows 8) j := by decide +kernel
private theorem row9 : ∀ j, (lo*hi) 9 j = C24.a (swapRows 9) j := by decide +kernel
private theorem row10 : ∀ j, (lo*hi) 10 j = C24.a (swapRows 10) j := by decide +kernel
private theorem row11 : ∀ j, (lo*hi) 11 j = C24.a (swapRows 11) j := by decide +kernel
private theorem row12 : ∀ j, (lo*hi) 12 j = C24.a (swapRows 12) j := by decide +kernel
private theorem row13 : ∀ j, (lo*hi) 13 j = C24.a (swapRows 13) j := by decide +kernel
private theorem row14 : ∀ j, (lo*hi) 14 j = C24.a (swapRows 14) j := by decide +kernel
private theorem row15 : ∀ j, (lo*hi) 15 j = C24.a (swapRows 15) j := by decide +kernel
private theorem row16 : ∀ j, (lo*hi) 16 j = C24.a (swapRows 16) j := by decide +kernel
private theorem row17 : ∀ j, (lo*hi) 17 j = C24.a (swapRows 17) j := by decide +kernel
private theorem row18 : ∀ j, (lo*hi) 18 j = C24.a (swapRows 18) j := by decide +kernel
private theorem row19 : ∀ j, (lo*hi) 19 j = C24.a (swapRows 19) j := by decide +kernel
private theorem row20 : ∀ j, (lo*hi) 20 j = C24.a (swapRows 20) j := by decide +kernel
private theorem row21 : ∀ j, (lo*hi) 21 j = C24.a (swapRows 21) j := by decide +kernel
private theorem row22 : ∀ j, (lo*hi) 22 j = C24.a (swapRows 22) j := by decide +kernel
private theorem row23 : ∀ j, (lo*hi) 23 j = C24.a (swapRows 23) j := by decide +kernel
private theorem row24 : ∀ j, (lo*hi) 24 j = C24.a (swapRows 24) j := by decide +kernel
private theorem row25 : ∀ j, (lo*hi) 25 j = C24.a (swapRows 25) j := by decide +kernel
private theorem row26 : ∀ j, (lo*hi) 26 j = C24.a (swapRows 26) j := by decide +kernel
private theorem row27 : ∀ j, (lo*hi) 27 j = C24.a (swapRows 27) j := by decide +kernel
private theorem row28 : ∀ j, (lo*hi) 28 j = C24.a (swapRows 28) j := by decide +kernel
private theorem row29 : ∀ j, (lo*hi) 29 j = C24.a (swapRows 29) j := by decide +kernel
private theorem row30 : ∀ j, (lo*hi) 30 j = C24.a (swapRows 30) j := by decide +kernel
private theorem row31 : ∀ j, (lo*hi) 31 j = C24.a (swapRows 31) j := by decide +kernel
private theorem row32 : ∀ j, (lo*hi) 32 j = C24.a (swapRows 32) j := by decide +kernel

private theorem lu : lo * hi = C24.a.submatrix swapRows id := by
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

theorem sampled : (jac .product24 F).det = 83 := by
  rw [C24.ca_all,factor_det _ lo hi lower upper lu]
  decide +kernel

end MultiplicationBudget.Rank32.Minors.Sample24
