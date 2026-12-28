import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs02 : validShape 0 2 := by decide +kernel
private theorem row02_0 : validModel 0 2 0 := by decide +kernel
private theorem row02_1 : validModel 0 2 1 := by decide +kernel
private theorem row02_2 : validModel 0 2 2 := by decide +kernel
private theorem row02_3 : validModel 0 2 3 := by decide +kernel
private theorem row02_4 : validModel 0 2 4 := by decide +kernel
private theorem row02_5 : validModel 0 2 5 := by decide +kernel
private theorem row02_6 : validModel 0 2 6 := by decide +kernel
private theorem row02_7 : validModel 0 2 7 := by decide +kernel
private theorem row02_8 : validModel 0 2 8 := by decide +kernel
private theorem row02_9 : validModel 0 2 9 := by decide +kernel
private theorem row02_10 : validModel 0 2 10 := by decide +kernel
private theorem row02_11 : validModel 0 2 11 := by decide +kernel
private theorem row02_12 : validModel 0 2 12 := by decide +kernel
private theorem row02_13 : validModel 0 2 13 := by decide +kernel
private theorem row02_14 : validModel 0 2 14 := by decide +kernel
private theorem row02_15 : validModel 0 2 15 := by decide +kernel
private theorem row02_16 : validModel 0 2 16 := by decide +kernel
private theorem row02_17 : validModel 0 2 17 := by decide +kernel
private theorem row02_18 : validModel 0 2 18 := by decide +kernel
private theorem row02_19 : validModel 0 2 19 := by decide +kernel
private theorem row02_20 : validModel 0 2 20 := by decide +kernel
private theorem row02_21 : validModel 0 2 21 := by decide +kernel
private theorem row02_22 : validModel 0 2 22 := by decide +kernel
private theorem row02_23 : validModel 0 2 23 := by decide +kernel
private theorem row02_24 : validModel 0 2 24 := by decide +kernel
private theorem row02_25 : validModel 0 2 25 := by decide +kernel
private theorem row02_26 : validModel 0 2 26 := by decide +kernel
private theorem row02_27 : validModel 0 2 27 := by decide +kernel
private theorem row02_28 : validModel 0 2 28 := by decide +kernel
private theorem row02_29 : validModel 0 2 29 := by decide +kernel
private theorem row02_30 : validModel 0 2 30 := by decide +kernel
private theorem row02_31 : validModel 0 2 31 := by decide +kernel
private theorem row02_32 : validModel 0 2 32 := by decide +kernel
private theorem row02_33 : validModel 0 2 33 := by decide +kernel
private theorem row02_34 : validModel 0 2 34 := by decide +kernel
private theorem row02_35 : validModel 0 2 35 := by decide +kernel
private theorem row02_36 : validModel 0 2 36 := by decide +kernel
private theorem row02_37 : validModel 0 2 37 := by decide +kernel
private theorem row02_38 : validModel 0 2 38 := by decide +kernel

theorem point02 : LocalRow 0 2 := by
  refine close 0 2 ?_ obs02
  intro r
  fin_cases r
  · exact row02_0
  · exact row02_1
  · exact row02_2
  · exact row02_3
  · exact row02_4
  · exact row02_5
  · exact row02_6
  · exact row02_7
  · exact row02_8
  · exact row02_9
  · exact row02_10
  · exact row02_11
  · exact row02_12
  · exact row02_13
  · exact row02_14
  · exact row02_15
  · exact row02_16
  · exact row02_17
  · exact row02_18
  · exact row02_19
  · exact row02_20
  · exact row02_21
  · exact row02_22
  · exact row02_23
  · exact row02_24
  · exact row02_25
  · exact row02_26
  · exact row02_27
  · exact row02_28
  · exact row02_29
  · exact row02_30
  · exact row02_31
  · exact row02_32
  · exact row02_33
  · exact row02_34
  · exact row02_35
  · exact row02_36
  · exact row02_37
  · exact row02_38

#print axioms point02
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
