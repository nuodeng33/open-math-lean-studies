import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs15 : validShape 1 5 := by decide +kernel
private theorem row15_0 : validModel 1 5 0 := by decide +kernel
private theorem row15_1 : validModel 1 5 1 := by decide +kernel
private theorem row15_2 : validModel 1 5 2 := by decide +kernel
private theorem row15_3 : validModel 1 5 3 := by decide +kernel
private theorem row15_4 : validModel 1 5 4 := by decide +kernel
private theorem row15_5 : validModel 1 5 5 := by decide +kernel
private theorem row15_6 : validModel 1 5 6 := by decide +kernel
private theorem row15_7 : validModel 1 5 7 := by decide +kernel
private theorem row15_8 : validModel 1 5 8 := by decide +kernel
private theorem row15_9 : validModel 1 5 9 := by decide +kernel
private theorem row15_10 : validModel 1 5 10 := by decide +kernel
private theorem row15_11 : validModel 1 5 11 := by decide +kernel
private theorem row15_12 : validModel 1 5 12 := by decide +kernel
private theorem row15_13 : validModel 1 5 13 := by decide +kernel
private theorem row15_14 : validModel 1 5 14 := by decide +kernel
private theorem row15_15 : validModel 1 5 15 := by decide +kernel
private theorem row15_16 : validModel 1 5 16 := by decide +kernel
private theorem row15_17 : validModel 1 5 17 := by decide +kernel
private theorem row15_18 : validModel 1 5 18 := by decide +kernel
private theorem row15_19 : validModel 1 5 19 := by decide +kernel
private theorem row15_20 : validModel 1 5 20 := by decide +kernel
private theorem row15_21 : validModel 1 5 21 := by decide +kernel
private theorem row15_22 : validModel 1 5 22 := by decide +kernel
private theorem row15_23 : validModel 1 5 23 := by decide +kernel
private theorem row15_24 : validModel 1 5 24 := by decide +kernel
private theorem row15_25 : validModel 1 5 25 := by decide +kernel
private theorem row15_26 : validModel 1 5 26 := by decide +kernel
private theorem row15_27 : validModel 1 5 27 := by decide +kernel
private theorem row15_28 : validModel 1 5 28 := by decide +kernel
private theorem row15_29 : validModel 1 5 29 := by decide +kernel
private theorem row15_30 : validModel 1 5 30 := by decide +kernel
private theorem row15_31 : validModel 1 5 31 := by decide +kernel
private theorem row15_32 : validModel 1 5 32 := by decide +kernel
private theorem row15_33 : validModel 1 5 33 := by decide +kernel
private theorem row15_34 : validModel 1 5 34 := by decide +kernel
private theorem row15_35 : validModel 1 5 35 := by decide +kernel
private theorem row15_36 : validModel 1 5 36 := by decide +kernel
private theorem row15_37 : validModel 1 5 37 := by decide +kernel
private theorem row15_38 : validModel 1 5 38 := by decide +kernel

theorem point15 : LocalRow 1 5 := by
  refine close 1 5 ?_ obs15
  intro r
  fin_cases r
  · exact row15_0
  · exact row15_1
  · exact row15_2
  · exact row15_3
  · exact row15_4
  · exact row15_5
  · exact row15_6
  · exact row15_7
  · exact row15_8
  · exact row15_9
  · exact row15_10
  · exact row15_11
  · exact row15_12
  · exact row15_13
  · exact row15_14
  · exact row15_15
  · exact row15_16
  · exact row15_17
  · exact row15_18
  · exact row15_19
  · exact row15_20
  · exact row15_21
  · exact row15_22
  · exact row15_23
  · exact row15_24
  · exact row15_25
  · exact row15_26
  · exact row15_27
  · exact row15_28
  · exact row15_29
  · exact row15_30
  · exact row15_31
  · exact row15_32
  · exact row15_33
  · exact row15_34
  · exact row15_35
  · exact row15_36
  · exact row15_37
  · exact row15_38

#print axioms point15
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
