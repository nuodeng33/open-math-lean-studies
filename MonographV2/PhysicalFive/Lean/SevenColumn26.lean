import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs26 : validShape 2 6 := by decide +kernel
private theorem row26_0 : validModel 2 6 0 := by decide +kernel
private theorem row26_1 : validModel 2 6 1 := by decide +kernel
private theorem row26_2 : validModel 2 6 2 := by decide +kernel
private theorem row26_3 : validModel 2 6 3 := by decide +kernel
private theorem row26_4 : validModel 2 6 4 := by decide +kernel
private theorem row26_5 : validModel 2 6 5 := by decide +kernel
private theorem row26_6 : validModel 2 6 6 := by decide +kernel
private theorem row26_7 : validModel 2 6 7 := by decide +kernel
private theorem row26_8 : validModel 2 6 8 := by decide +kernel
private theorem row26_9 : validModel 2 6 9 := by decide +kernel
private theorem row26_10 : validModel 2 6 10 := by decide +kernel
private theorem row26_11 : validModel 2 6 11 := by decide +kernel
private theorem row26_12 : validModel 2 6 12 := by decide +kernel
private theorem row26_13 : validModel 2 6 13 := by decide +kernel
private theorem row26_14 : validModel 2 6 14 := by decide +kernel
private theorem row26_15 : validModel 2 6 15 := by decide +kernel
private theorem row26_16 : validModel 2 6 16 := by decide +kernel
private theorem row26_17 : validModel 2 6 17 := by decide +kernel
private theorem row26_18 : validModel 2 6 18 := by decide +kernel
private theorem row26_19 : validModel 2 6 19 := by decide +kernel
private theorem row26_20 : validModel 2 6 20 := by decide +kernel
private theorem row26_21 : validModel 2 6 21 := by decide +kernel
private theorem row26_22 : validModel 2 6 22 := by decide +kernel
private theorem row26_23 : validModel 2 6 23 := by decide +kernel
private theorem row26_24 : validModel 2 6 24 := by decide +kernel
private theorem row26_25 : validModel 2 6 25 := by decide +kernel
private theorem row26_26 : validModel 2 6 26 := by decide +kernel
private theorem row26_27 : validModel 2 6 27 := by decide +kernel
private theorem row26_28 : validModel 2 6 28 := by decide +kernel
private theorem row26_29 : validModel 2 6 29 := by decide +kernel
private theorem row26_30 : validModel 2 6 30 := by decide +kernel
private theorem row26_31 : validModel 2 6 31 := by decide +kernel
private theorem row26_32 : validModel 2 6 32 := by decide +kernel
private theorem row26_33 : validModel 2 6 33 := by decide +kernel
private theorem row26_34 : validModel 2 6 34 := by decide +kernel
private theorem row26_35 : validModel 2 6 35 := by decide +kernel
private theorem row26_36 : validModel 2 6 36 := by decide +kernel
private theorem row26_37 : validModel 2 6 37 := by decide +kernel
private theorem row26_38 : validModel 2 6 38 := by decide +kernel

theorem point26 : LocalRow 2 6 := by
  refine close 2 6 ?_ obs26
  intro r
  fin_cases r
  · exact row26_0
  · exact row26_1
  · exact row26_2
  · exact row26_3
  · exact row26_4
  · exact row26_5
  · exact row26_6
  · exact row26_7
  · exact row26_8
  · exact row26_9
  · exact row26_10
  · exact row26_11
  · exact row26_12
  · exact row26_13
  · exact row26_14
  · exact row26_15
  · exact row26_16
  · exact row26_17
  · exact row26_18
  · exact row26_19
  · exact row26_20
  · exact row26_21
  · exact row26_22
  · exact row26_23
  · exact row26_24
  · exact row26_25
  · exact row26_26
  · exact row26_27
  · exact row26_28
  · exact row26_29
  · exact row26_30
  · exact row26_31
  · exact row26_32
  · exact row26_33
  · exact row26_34
  · exact row26_35
  · exact row26_36
  · exact row26_37
  · exact row26_38

#print axioms point26
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
