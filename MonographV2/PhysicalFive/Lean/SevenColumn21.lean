import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs21 : validShape 2 1 := by decide +kernel
private theorem row21_0 : validModel 2 1 0 := by decide +kernel
private theorem row21_1 : validModel 2 1 1 := by decide +kernel
private theorem row21_2 : validModel 2 1 2 := by decide +kernel
private theorem row21_3 : validModel 2 1 3 := by decide +kernel
private theorem row21_4 : validModel 2 1 4 := by decide +kernel
private theorem row21_5 : validModel 2 1 5 := by decide +kernel
private theorem row21_6 : validModel 2 1 6 := by decide +kernel
private theorem row21_7 : validModel 2 1 7 := by decide +kernel
private theorem row21_8 : validModel 2 1 8 := by decide +kernel
private theorem row21_9 : validModel 2 1 9 := by decide +kernel
private theorem row21_10 : validModel 2 1 10 := by decide +kernel
private theorem row21_11 : validModel 2 1 11 := by decide +kernel
private theorem row21_12 : validModel 2 1 12 := by decide +kernel
private theorem row21_13 : validModel 2 1 13 := by decide +kernel
private theorem row21_14 : validModel 2 1 14 := by decide +kernel
private theorem row21_15 : validModel 2 1 15 := by decide +kernel
private theorem row21_16 : validModel 2 1 16 := by decide +kernel
private theorem row21_17 : validModel 2 1 17 := by decide +kernel
private theorem row21_18 : validModel 2 1 18 := by decide +kernel
private theorem row21_19 : validModel 2 1 19 := by decide +kernel
private theorem row21_20 : validModel 2 1 20 := by decide +kernel
private theorem row21_21 : validModel 2 1 21 := by decide +kernel
private theorem row21_22 : validModel 2 1 22 := by decide +kernel
private theorem row21_23 : validModel 2 1 23 := by decide +kernel
private theorem row21_24 : validModel 2 1 24 := by decide +kernel
private theorem row21_25 : validModel 2 1 25 := by decide +kernel
private theorem row21_26 : validModel 2 1 26 := by decide +kernel
private theorem row21_27 : validModel 2 1 27 := by decide +kernel
private theorem row21_28 : validModel 2 1 28 := by decide +kernel
private theorem row21_29 : validModel 2 1 29 := by decide +kernel
private theorem row21_30 : validModel 2 1 30 := by decide +kernel
private theorem row21_31 : validModel 2 1 31 := by decide +kernel
private theorem row21_32 : validModel 2 1 32 := by decide +kernel
private theorem row21_33 : validModel 2 1 33 := by decide +kernel
private theorem row21_34 : validModel 2 1 34 := by decide +kernel
private theorem row21_35 : validModel 2 1 35 := by decide +kernel
private theorem row21_36 : validModel 2 1 36 := by decide +kernel
private theorem row21_37 : validModel 2 1 37 := by decide +kernel
private theorem row21_38 : validModel 2 1 38 := by decide +kernel

theorem point21 : LocalRow 2 1 := by
  refine close 2 1 ?_ obs21
  intro r
  fin_cases r
  · exact row21_0
  · exact row21_1
  · exact row21_2
  · exact row21_3
  · exact row21_4
  · exact row21_5
  · exact row21_6
  · exact row21_7
  · exact row21_8
  · exact row21_9
  · exact row21_10
  · exact row21_11
  · exact row21_12
  · exact row21_13
  · exact row21_14
  · exact row21_15
  · exact row21_16
  · exact row21_17
  · exact row21_18
  · exact row21_19
  · exact row21_20
  · exact row21_21
  · exact row21_22
  · exact row21_23
  · exact row21_24
  · exact row21_25
  · exact row21_26
  · exact row21_27
  · exact row21_28
  · exact row21_29
  · exact row21_30
  · exact row21_31
  · exact row21_32
  · exact row21_33
  · exact row21_34
  · exact row21_35
  · exact row21_36
  · exact row21_37
  · exact row21_38

#print axioms point21
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
