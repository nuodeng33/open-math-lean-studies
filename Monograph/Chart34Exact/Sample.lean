module

public import Chart34Exact.Factor
import all Extensions.MultiplicationRank

/-! LU certificate for the 34-weight sample matrix, after a single row swap. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def lo0 : Fin 33 → Mod := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo1 : Fin 33 → Mod := ![18,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo2 : Fin 33 → Mod := ![25,30,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo3 : Fin 33 → Mod := ![58,84,82,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo4 : Fin 33 → Mod := ![43,83,74,23,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo5 : Fin 33 → Mod := ![93,33,38,63,73,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo6 : Fin 33 → Mod := ![52,12,56,70,18,42,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo7 : Fin 33 → Mod := ![21,70,91,0,83,89,43,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo8 : Fin 33 → Mod := ![98,68,18,6,71,81,26,46,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo9 : Fin 33 → Mod := ![92,51,25,74,12,52,96,56,26,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo10 : Fin 33 → Mod := ![15,98,35,78,67,82,69,6,73,98,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo11 : Fin 33 → Mod := ![58,4,47,90,79,1,9,46,24,66,35,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo12 : Fin 33 → Mod := ![74,37,27,6,58,46,39,93,2,73,100,71,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo13 : Fin 33 → Mod := ![42,12,31,26,69,15,5,82,34,26,81,40,98,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo14 : Fin 33 → Mod := ![1,38,89,28,79,46,24,35,96,58,82,81,64,43,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo15 : Fin 33 → Mod := ![35,52,13,26,16,52,34,15,78,25,61,39,23,78,76,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo16 : Fin 33 → Mod := ![45,32,74,14,21,84,19,70,31,46,90,78,71,61,27,76,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo17 : Fin 33 → Mod := ![75,39,20,52,13,0,27,76,42,9,36,43,36,42,87,61,88,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo18 : Fin 33 → Mod := ![26,47,37,79,41,51,69,99,10,82,40,59,26,31,48,89,100,12,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo19 : Fin 33 → Mod := ![62,32,89,6,66,73,37,69,9,23,58,48,64,95,93,30,66,50,92,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo20 : Fin 33 → Mod := ![40,33,53,43,72,44,14,77,34,65,43,14,46,3,100,41,74,19,95,24,1,0,0,0,0,0,0,0,0,0,0,0,0]
private def lo21 : Fin 33 → Mod := ![81,71,15,44,77,26,91,48,55,9,84,89,72,86,95,56,48,5,86,13,59,1,0,0,0,0,0,0,0,0,0,0,0]
private def lo22 : Fin 33 → Mod := ![83,78,27,56,41,29,74,75,77,72,7,47,95,100,72,61,19,75,33,47,81,35,1,0,0,0,0,0,0,0,0,0,0]
private def lo23 : Fin 33 → Mod := ![81,85,83,19,50,91,48,81,90,3,99,59,89,63,18,16,40,0,75,6,46,61,5,1,0,0,0,0,0,0,0,0,0]
private def lo24 : Fin 33 → Mod := ![83,44,77,73,38,59,100,41,61,40,39,23,66,82,86,29,91,55,84,82,66,24,40,70,1,0,0,0,0,0,0,0,0]
private def lo25 : Fin 33 → Mod := ![1,88,25,49,61,35,57,7,77,93,23,20,8,14,73,98,86,82,1,69,73,49,97,76,25,1,0,0,0,0,0,0,0]
private def lo26 : Fin 33 → Mod := ![52,5,70,59,91,90,36,7,86,43,2,69,46,30,56,0,27,5,88,24,59,69,87,56,47,12,1,0,0,0,0,0,0]
private def lo27 : Fin 33 → Mod := ![24,61,26,37,68,92,49,10,25,70,77,27,73,17,27,56,93,4,35,23,97,55,75,59,42,58,27,1,0,0,0,0,0]
private def lo28 : Fin 33 → Mod := ![52,94,45,80,83,34,6,3,63,74,50,51,86,7,49,1,100,45,80,90,52,26,67,39,17,98,15,86,1,0,0,0,0]
private def lo29 : Fin 33 → Mod := ![64,30,15,44,22,1,40,76,69,62,76,50,21,41,40,52,30,60,9,7,85,89,91,96,100,9,28,17,26,1,0,0,0]
private def lo30 : Fin 33 → Mod := ![42,22,26,52,90,39,39,76,21,20,11,86,25,92,83,53,59,74,100,98,17,45,89,75,26,67,39,32,54,39,1,0,0]
private def lo31 : Fin 33 → Mod := ![25,30,93,58,57,96,85,2,15,58,35,71,76,7,72,34,60,57,61,25,45,98,65,100,10,20,17,70,26,76,70,1,0]
private def lo32 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,30,85,67,27,32,1]

private def loData : M33 Mod := ![lo0,lo1,lo2,lo3,lo4,lo5,lo6,lo7,lo8,lo9,lo10,lo11,lo12,lo13,lo14,lo15,lo16,lo17,lo18,lo19,lo20,lo21,lo22,lo23,lo24,lo25,lo26,lo27,lo28,lo29,lo30,lo31,lo32]

private def hi0 : Fin 33 → Mod := ![86,51,16,99,37,32,14,25,62,65,93,47,19,97,68,55,91,86,25,23,43,71,23,29,59,62,1,32,14,16,64,83,12]
private def hi1 : Fin 33 → Mod := ![0,40,64,65,70,24,45,31,38,85,68,88,61,99,95,26,2,68,55,91,34,35,92,85,53,89,84,31,52,8,85,42,87]
private def hi2 : Fin 33 → Mod := ![0,0,4,70,6,74,74,25,64,20,82,29,78,26,46,68,99,91,25,0,1,76,86,32,8,64,82,90,13,45,31,4,21]
private def hi3 : Fin 33 → Mod := ![0,0,0,85,42,25,45,39,5,40,49,34,10,76,87,39,14,21,70,72,7,40,100,28,42,75,0,81,25,48,37,12,100]
private def hi4 : Fin 33 → Mod := ![0,0,0,0,60,94,35,76,44,7,42,20,78,61,87,10,25,73,60,44,41,16,38,20,0,84,48,56,25,60,41,23,82]
private def hi5 : Fin 33 → Mod := ![0,0,0,0,0,8,1,67,5,62,54,19,30,17,98,12,35,96,86,47,11,43,30,23,69,39,10,60,82,77,99,52,23]
private def hi6 : Fin 33 → Mod := ![0,0,0,0,0,0,15,16,32,34,38,46,18,34,23,60,58,67,53,23,28,41,15,65,42,89,34,94,89,27,58,92,88]
private def hi7 : Fin 33 → Mod := ![0,0,0,0,0,0,0,63,56,13,32,94,19,49,36,93,3,55,8,99,24,40,36,91,58,11,98,94,13,95,96,85,85]
private def hi8 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,66,71,29,17,77,86,87,14,23,31,50,70,89,22,41,27,71,10,73,82,7,50,6,76,55]
private def hi9 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,90,36,80,62,25,33,19,34,23,52,52,34,10,52,70,97,72,9,55,47,64,80,93,5]
private def hi10 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,83,99,66,2,86,35,28,72,77,19,86,87,21,93,53,47,44,23,25,41,16,7,92]
private def hi11 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,27,98,71,89,90,34,92,89,11,48,91,83,75,66,68,17,47,52,83,96,68,84]
private def hi12 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,51,38,84,73,63,86,30,73,99,3,61,21,22,96,64,93,71,53,69,77,34]
private def hi13 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,75,30,99,34,42,93,68,44,91,26,63,20,17,92,47,4,14,60,98,38]
private def hi14 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,21,40,65,78,96,81,89,84,85,91,78,37,53,97,37,83,73,28]
private def hi15 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,51,74,53,51,81,79,91,10,45,32,91,97,97,70,69,21,49]
private def hi16 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,80,49,70,8,26,57,1,65,66,50,61,45,38,28,96,7]
private def hi17 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,99,60,15,73,49,52,39,39,91,4,56,69,54,17,98,46]
private def hi18 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74,78,96,78,27,0,69,83,45,39,3,98,9,57,17]
private def hi19 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,46,40,3,75,16,37,80,76,91,94,90,91,92]
private def hi20 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53,68,74,3,31,39,51,5,45,83,12,9,11]
private def hi21 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,28,14,86,51,90,88,22,55,55,6,29]
private def hi22 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,67,84,82,17,31,14,25,63,54,91,89]
private def hi23 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,90,17,35,91,18,21,50,67,71]
private def hi24 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,56,22,75,94,83,28,48,55]
private def hi25 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,90,66,19,29,86,94,83]
private def hi26 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,88,70,27,51,13,63,59]
private def hi27 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,60,27,33,87,57]
private def hi28 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,62,57,55,40]
private def hi29 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,52,16,51]
private def hi30 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,83,91]
private def hi31 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,97,61]
private def hi32 : Fin 33 → Mod := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,82]

private def hiData : M33 Mod := ![hi0,hi1,hi2,hi3,hi4,hi5,hi6,hi7,hi8,hi9,hi10,hi11,hi12,hi13,hi14,hi15,hi16,hi17,hi18,hi19,hi20,hi21,hi22,hi23,hi24,hi25,hi26,hi27,hi28,hi29,hi30,hi31,hi32]

private def lower : M33 Mod := fun i j => if i < j then 0 else loData i j
private def upper : M33 Mod := fun i j => if j < i then 0 else hiData i j

private theorem lower_ok : lower.IsLowerTriangular := by
  intro i j h
  exact ite_eq_left (show i < j from h)

private theorem upper_ok : upper.IsUpperTriangular := by
  intro i j h
  exact ite_eq_left (show j < i from h)

private theorem row0 : ∀ j, (lower*upper) 0 j = Chart.a (swap 0) j := by decide +kernel
private theorem row1 : ∀ j, (lower*upper) 1 j = Chart.a (swap 1) j := by decide +kernel
private theorem row2 : ∀ j, (lower*upper) 2 j = Chart.a (swap 2) j := by decide +kernel
private theorem row3 : ∀ j, (lower*upper) 3 j = Chart.a (swap 3) j := by decide +kernel
private theorem row4 : ∀ j, (lower*upper) 4 j = Chart.a (swap 4) j := by decide +kernel
private theorem row5 : ∀ j, (lower*upper) 5 j = Chart.a (swap 5) j := by decide +kernel
private theorem row6 : ∀ j, (lower*upper) 6 j = Chart.a (swap 6) j := by decide +kernel
private theorem row7 : ∀ j, (lower*upper) 7 j = Chart.a (swap 7) j := by decide +kernel
private theorem row8 : ∀ j, (lower*upper) 8 j = Chart.a (swap 8) j := by decide +kernel
private theorem row9 : ∀ j, (lower*upper) 9 j = Chart.a (swap 9) j := by decide +kernel
private theorem row10 : ∀ j, (lower*upper) 10 j = Chart.a (swap 10) j := by decide +kernel
private theorem row11 : ∀ j, (lower*upper) 11 j = Chart.a (swap 11) j := by decide +kernel
private theorem row12 : ∀ j, (lower*upper) 12 j = Chart.a (swap 12) j := by decide +kernel
private theorem row13 : ∀ j, (lower*upper) 13 j = Chart.a (swap 13) j := by decide +kernel
private theorem row14 : ∀ j, (lower*upper) 14 j = Chart.a (swap 14) j := by decide +kernel
private theorem row15 : ∀ j, (lower*upper) 15 j = Chart.a (swap 15) j := by decide +kernel
private theorem row16 : ∀ j, (lower*upper) 16 j = Chart.a (swap 16) j := by decide +kernel
private theorem row17 : ∀ j, (lower*upper) 17 j = Chart.a (swap 17) j := by decide +kernel
private theorem row18 : ∀ j, (lower*upper) 18 j = Chart.a (swap 18) j := by decide +kernel
private theorem row19 : ∀ j, (lower*upper) 19 j = Chart.a (swap 19) j := by decide +kernel
private theorem row20 : ∀ j, (lower*upper) 20 j = Chart.a (swap 20) j := by decide +kernel
private theorem row21 : ∀ j, (lower*upper) 21 j = Chart.a (swap 21) j := by decide +kernel
private theorem row22 : ∀ j, (lower*upper) 22 j = Chart.a (swap 22) j := by decide +kernel
private theorem row23 : ∀ j, (lower*upper) 23 j = Chart.a (swap 23) j := by decide +kernel
private theorem row24 : ∀ j, (lower*upper) 24 j = Chart.a (swap 24) j := by decide +kernel
private theorem row25 : ∀ j, (lower*upper) 25 j = Chart.a (swap 25) j := by decide +kernel
private theorem row26 : ∀ j, (lower*upper) 26 j = Chart.a (swap 26) j := by decide +kernel
private theorem row27 : ∀ j, (lower*upper) 27 j = Chart.a (swap 27) j := by decide +kernel
private theorem row28 : ∀ j, (lower*upper) 28 j = Chart.a (swap 28) j := by decide +kernel
private theorem row29 : ∀ j, (lower*upper) 29 j = Chart.a (swap 29) j := by decide +kernel
private theorem row30 : ∀ j, (lower*upper) 30 j = Chart.a (swap 30) j := by decide +kernel
private theorem row31 : ∀ j, (lower*upper) 31 j = Chart.a (swap 31) j := by decide +kernel
private theorem row32 : ∀ j, (lower*upper) 32 j = Chart.a (swap 32) j := by decide +kernel

private theorem product_checked : lower * upper = Chart.a.submatrix swap id := by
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

theorem sampled : (sampleJac Mod).det = 66 := by
  rw [Chart.amodel,swapped_factor _ lower upper lower_ok upper_ok product_checked]
  decide +kernel

end MultiplicationBudget.Chart.Exact34
