import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs23 : validShape 2 3 := by decide +kernel
private theorem row23_0 : validModel 2 3 0 := by decide +kernel
private theorem row23_1 : validModel 2 3 1 := by decide +kernel
private theorem row23_2 : validModel 2 3 2 := by decide +kernel
private theorem row23_3 : validModel 2 3 3 := by decide +kernel
private theorem row23_4 : validModel 2 3 4 := by decide +kernel
private theorem row23_5 : validModel 2 3 5 := by decide +kernel
private theorem row23_6 : validModel 2 3 6 := by decide +kernel
private theorem row23_7 : validModel 2 3 7 := by decide +kernel
private theorem row23_8 : validModel 2 3 8 := by decide +kernel
private theorem row23_9 : validModel 2 3 9 := by decide +kernel
private theorem row23_10 : validModel 2 3 10 := by decide +kernel
private theorem row23_11 : validModel 2 3 11 := by decide +kernel
private theorem row23_12 : validModel 2 3 12 := by decide +kernel
private theorem row23_13 : validModel 2 3 13 := by decide +kernel
private theorem row23_14 : validModel 2 3 14 := by decide +kernel
private theorem row23_15 : validModel 2 3 15 := by decide +kernel
private theorem row23_16 : validModel 2 3 16 := by decide +kernel
private theorem row23_17 : validModel 2 3 17 := by decide +kernel
private theorem row23_18 : validModel 2 3 18 := by decide +kernel
private theorem row23_19 : validModel 2 3 19 := by decide +kernel
private theorem row23_20 : validModel 2 3 20 := by decide +kernel
private theorem row23_21 : validModel 2 3 21 := by decide +kernel
private theorem row23_22 : validModel 2 3 22 := by decide +kernel
private theorem row23_23 : validModel 2 3 23 := by decide +kernel
private theorem row23_24 : validModel 2 3 24 := by decide +kernel
private theorem row23_25 : validModel 2 3 25 := by decide +kernel
private theorem row23_26 : validModel 2 3 26 := by decide +kernel
private theorem row23_27 : validModel 2 3 27 := by decide +kernel
private theorem row23_28 : validModel 2 3 28 := by decide +kernel
private theorem row23_29 : validModel 2 3 29 := by decide +kernel
private theorem row23_30 : validModel 2 3 30 := by decide +kernel
private theorem row23_31 : validModel 2 3 31 := by decide +kernel
private theorem row23_32 : validModel 2 3 32 := by decide +kernel
private theorem row23_33 : validModel 2 3 33 := by decide +kernel
private theorem row23_34 : validModel 2 3 34 := by decide +kernel
private theorem row23_35 : validModel 2 3 35 := by decide +kernel
private theorem row23_36 : validModel 2 3 36 := by decide +kernel
private theorem row23_37 : validModel 2 3 37 := by decide +kernel
private theorem row23_38 : validModel 2 3 38 := by decide +kernel

theorem point23 : LocalRow 2 3 := by
  refine close 2 3 ?_ obs23
  intro r
  fin_cases r
  · exact row23_0
  · exact row23_1
  · exact row23_2
  · exact row23_3
  · exact row23_4
  · exact row23_5
  · exact row23_6
  · exact row23_7
  · exact row23_8
  · exact row23_9
  · exact row23_10
  · exact row23_11
  · exact row23_12
  · exact row23_13
  · exact row23_14
  · exact row23_15
  · exact row23_16
  · exact row23_17
  · exact row23_18
  · exact row23_19
  · exact row23_20
  · exact row23_21
  · exact row23_22
  · exact row23_23
  · exact row23_24
  · exact row23_25
  · exact row23_26
  · exact row23_27
  · exact row23_28
  · exact row23_29
  · exact row23_30
  · exact row23_31
  · exact row23_32
  · exact row23_33
  · exact row23_34
  · exact row23_35
  · exact row23_36
  · exact row23_37
  · exact row23_38

#print axioms point23
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
