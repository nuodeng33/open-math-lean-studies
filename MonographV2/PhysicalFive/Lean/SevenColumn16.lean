import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs16 : validShape 1 6 := by decide +kernel
private theorem row16_0 : validModel 1 6 0 := by decide +kernel
private theorem row16_1 : validModel 1 6 1 := by decide +kernel
private theorem row16_2 : validModel 1 6 2 := by decide +kernel
private theorem row16_3 : validModel 1 6 3 := by decide +kernel
private theorem row16_4 : validModel 1 6 4 := by decide +kernel
private theorem row16_5 : validModel 1 6 5 := by decide +kernel
private theorem row16_6 : validModel 1 6 6 := by decide +kernel
private theorem row16_7 : validModel 1 6 7 := by decide +kernel
private theorem row16_8 : validModel 1 6 8 := by decide +kernel
private theorem row16_9 : validModel 1 6 9 := by decide +kernel
private theorem row16_10 : validModel 1 6 10 := by decide +kernel
private theorem row16_11 : validModel 1 6 11 := by decide +kernel
private theorem row16_12 : validModel 1 6 12 := by decide +kernel
private theorem row16_13 : validModel 1 6 13 := by decide +kernel
private theorem row16_14 : validModel 1 6 14 := by decide +kernel
private theorem row16_15 : validModel 1 6 15 := by decide +kernel
private theorem row16_16 : validModel 1 6 16 := by decide +kernel
private theorem row16_17 : validModel 1 6 17 := by decide +kernel
private theorem row16_18 : validModel 1 6 18 := by decide +kernel
private theorem row16_19 : validModel 1 6 19 := by decide +kernel
private theorem row16_20 : validModel 1 6 20 := by decide +kernel
private theorem row16_21 : validModel 1 6 21 := by decide +kernel
private theorem row16_22 : validModel 1 6 22 := by decide +kernel
private theorem row16_23 : validModel 1 6 23 := by decide +kernel
private theorem row16_24 : validModel 1 6 24 := by decide +kernel
private theorem row16_25 : validModel 1 6 25 := by decide +kernel
private theorem row16_26 : validModel 1 6 26 := by decide +kernel
private theorem row16_27 : validModel 1 6 27 := by decide +kernel
private theorem row16_28 : validModel 1 6 28 := by decide +kernel
private theorem row16_29 : validModel 1 6 29 := by decide +kernel
private theorem row16_30 : validModel 1 6 30 := by decide +kernel
private theorem row16_31 : validModel 1 6 31 := by decide +kernel
private theorem row16_32 : validModel 1 6 32 := by decide +kernel
private theorem row16_33 : validModel 1 6 33 := by decide +kernel
private theorem row16_34 : validModel 1 6 34 := by decide +kernel
private theorem row16_35 : validModel 1 6 35 := by decide +kernel
private theorem row16_36 : validModel 1 6 36 := by decide +kernel
private theorem row16_37 : validModel 1 6 37 := by decide +kernel
private theorem row16_38 : validModel 1 6 38 := by decide +kernel

theorem point16 : LocalRow 1 6 := by
  refine close 1 6 ?_ obs16
  intro r
  fin_cases r
  · exact row16_0
  · exact row16_1
  · exact row16_2
  · exact row16_3
  · exact row16_4
  · exact row16_5
  · exact row16_6
  · exact row16_7
  · exact row16_8
  · exact row16_9
  · exact row16_10
  · exact row16_11
  · exact row16_12
  · exact row16_13
  · exact row16_14
  · exact row16_15
  · exact row16_16
  · exact row16_17
  · exact row16_18
  · exact row16_19
  · exact row16_20
  · exact row16_21
  · exact row16_22
  · exact row16_23
  · exact row16_24
  · exact row16_25
  · exact row16_26
  · exact row16_27
  · exact row16_28
  · exact row16_29
  · exact row16_30
  · exact row16_31
  · exact row16_32
  · exact row16_33
  · exact row16_34
  · exact row16_35
  · exact row16_36
  · exact row16_37
  · exact row16_38

#print axioms point16
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
