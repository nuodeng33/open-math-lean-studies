import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs14 : validShape 1 4 := by decide +kernel
private theorem row14_0 : validModel 1 4 0 := by decide +kernel
private theorem row14_1 : validModel 1 4 1 := by decide +kernel
private theorem row14_2 : validModel 1 4 2 := by decide +kernel
private theorem row14_3 : validModel 1 4 3 := by decide +kernel
private theorem row14_4 : validModel 1 4 4 := by decide +kernel
private theorem row14_5 : validModel 1 4 5 := by decide +kernel
private theorem row14_6 : validModel 1 4 6 := by decide +kernel
private theorem row14_7 : validModel 1 4 7 := by decide +kernel
private theorem row14_8 : validModel 1 4 8 := by decide +kernel
private theorem row14_9 : validModel 1 4 9 := by decide +kernel
private theorem row14_10 : validModel 1 4 10 := by decide +kernel
private theorem row14_11 : validModel 1 4 11 := by decide +kernel
private theorem row14_12 : validModel 1 4 12 := by decide +kernel
private theorem row14_13 : validModel 1 4 13 := by decide +kernel
private theorem row14_14 : validModel 1 4 14 := by decide +kernel
private theorem row14_15 : validModel 1 4 15 := by decide +kernel
private theorem row14_16 : validModel 1 4 16 := by decide +kernel
private theorem row14_17 : validModel 1 4 17 := by decide +kernel
private theorem row14_18 : validModel 1 4 18 := by decide +kernel
private theorem row14_19 : validModel 1 4 19 := by decide +kernel
private theorem row14_20 : validModel 1 4 20 := by decide +kernel
private theorem row14_21 : validModel 1 4 21 := by decide +kernel
private theorem row14_22 : validModel 1 4 22 := by decide +kernel
private theorem row14_23 : validModel 1 4 23 := by decide +kernel
private theorem row14_24 : validModel 1 4 24 := by decide +kernel
private theorem row14_25 : validModel 1 4 25 := by decide +kernel
private theorem row14_26 : validModel 1 4 26 := by decide +kernel
private theorem row14_27 : validModel 1 4 27 := by decide +kernel
private theorem row14_28 : validModel 1 4 28 := by decide +kernel
private theorem row14_29 : validModel 1 4 29 := by decide +kernel
private theorem row14_30 : validModel 1 4 30 := by decide +kernel
private theorem row14_31 : validModel 1 4 31 := by decide +kernel
private theorem row14_32 : validModel 1 4 32 := by decide +kernel
private theorem row14_33 : validModel 1 4 33 := by decide +kernel
private theorem row14_34 : validModel 1 4 34 := by decide +kernel
private theorem row14_35 : validModel 1 4 35 := by decide +kernel
private theorem row14_36 : validModel 1 4 36 := by decide +kernel
private theorem row14_37 : validModel 1 4 37 := by decide +kernel
private theorem row14_38 : validModel 1 4 38 := by decide +kernel

theorem point14 : LocalRow 1 4 := by
  refine close 1 4 ?_ obs14
  intro r
  fin_cases r
  · exact row14_0
  · exact row14_1
  · exact row14_2
  · exact row14_3
  · exact row14_4
  · exact row14_5
  · exact row14_6
  · exact row14_7
  · exact row14_8
  · exact row14_9
  · exact row14_10
  · exact row14_11
  · exact row14_12
  · exact row14_13
  · exact row14_14
  · exact row14_15
  · exact row14_16
  · exact row14_17
  · exact row14_18
  · exact row14_19
  · exact row14_20
  · exact row14_21
  · exact row14_22
  · exact row14_23
  · exact row14_24
  · exact row14_25
  · exact row14_26
  · exact row14_27
  · exact row14_28
  · exact row14_29
  · exact row14_30
  · exact row14_31
  · exact row14_32
  · exact row14_33
  · exact row14_34
  · exact row14_35
  · exact row14_36
  · exact row14_37
  · exact row14_38

#print axioms point14
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
