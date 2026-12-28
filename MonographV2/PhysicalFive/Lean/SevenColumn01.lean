import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs01 : validShape 0 1 := by decide +kernel
private theorem row01_0 : validModel 0 1 0 := by decide +kernel
private theorem row01_1 : validModel 0 1 1 := by decide +kernel
private theorem row01_2 : validModel 0 1 2 := by decide +kernel
private theorem row01_3 : validModel 0 1 3 := by decide +kernel
private theorem row01_4 : validModel 0 1 4 := by decide +kernel
private theorem row01_5 : validModel 0 1 5 := by decide +kernel
private theorem row01_6 : validModel 0 1 6 := by decide +kernel
private theorem row01_7 : validModel 0 1 7 := by decide +kernel
private theorem row01_8 : validModel 0 1 8 := by decide +kernel
private theorem row01_9 : validModel 0 1 9 := by decide +kernel
private theorem row01_10 : validModel 0 1 10 := by decide +kernel
private theorem row01_11 : validModel 0 1 11 := by decide +kernel
private theorem row01_12 : validModel 0 1 12 := by decide +kernel
private theorem row01_13 : validModel 0 1 13 := by decide +kernel
private theorem row01_14 : validModel 0 1 14 := by decide +kernel
private theorem row01_15 : validModel 0 1 15 := by decide +kernel
private theorem row01_16 : validModel 0 1 16 := by decide +kernel
private theorem row01_17 : validModel 0 1 17 := by decide +kernel
private theorem row01_18 : validModel 0 1 18 := by decide +kernel
private theorem row01_19 : validModel 0 1 19 := by decide +kernel
private theorem row01_20 : validModel 0 1 20 := by decide +kernel
private theorem row01_21 : validModel 0 1 21 := by decide +kernel
private theorem row01_22 : validModel 0 1 22 := by decide +kernel
private theorem row01_23 : validModel 0 1 23 := by decide +kernel
private theorem row01_24 : validModel 0 1 24 := by decide +kernel
private theorem row01_25 : validModel 0 1 25 := by decide +kernel
private theorem row01_26 : validModel 0 1 26 := by decide +kernel
private theorem row01_27 : validModel 0 1 27 := by decide +kernel
private theorem row01_28 : validModel 0 1 28 := by decide +kernel
private theorem row01_29 : validModel 0 1 29 := by decide +kernel
private theorem row01_30 : validModel 0 1 30 := by decide +kernel
private theorem row01_31 : validModel 0 1 31 := by decide +kernel
private theorem row01_32 : validModel 0 1 32 := by decide +kernel
private theorem row01_33 : validModel 0 1 33 := by decide +kernel
private theorem row01_34 : validModel 0 1 34 := by decide +kernel
private theorem row01_35 : validModel 0 1 35 := by decide +kernel
private theorem row01_36 : validModel 0 1 36 := by decide +kernel
private theorem row01_37 : validModel 0 1 37 := by decide +kernel
private theorem row01_38 : validModel 0 1 38 := by decide +kernel

theorem point01 : LocalRow 0 1 := by
  refine close 0 1 ?_ obs01
  intro r
  fin_cases r
  · exact row01_0
  · exact row01_1
  · exact row01_2
  · exact row01_3
  · exact row01_4
  · exact row01_5
  · exact row01_6
  · exact row01_7
  · exact row01_8
  · exact row01_9
  · exact row01_10
  · exact row01_11
  · exact row01_12
  · exact row01_13
  · exact row01_14
  · exact row01_15
  · exact row01_16
  · exact row01_17
  · exact row01_18
  · exact row01_19
  · exact row01_20
  · exact row01_21
  · exact row01_22
  · exact row01_23
  · exact row01_24
  · exact row01_25
  · exact row01_26
  · exact row01_27
  · exact row01_28
  · exact row01_29
  · exact row01_30
  · exact row01_31
  · exact row01_32
  · exact row01_33
  · exact row01_34
  · exact row01_35
  · exact row01_36
  · exact row01_37
  · exact row01_38

#print axioms point01
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
