import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs25 : validShape 2 5 := by decide +kernel
private theorem row25_0 : validModel 2 5 0 := by decide +kernel
private theorem row25_1 : validModel 2 5 1 := by decide +kernel
private theorem row25_2 : validModel 2 5 2 := by decide +kernel
private theorem row25_3 : validModel 2 5 3 := by decide +kernel
private theorem row25_4 : validModel 2 5 4 := by decide +kernel
private theorem row25_5 : validModel 2 5 5 := by decide +kernel
private theorem row25_6 : validModel 2 5 6 := by decide +kernel
private theorem row25_7 : validModel 2 5 7 := by decide +kernel
private theorem row25_8 : validModel 2 5 8 := by decide +kernel
private theorem row25_9 : validModel 2 5 9 := by decide +kernel
private theorem row25_10 : validModel 2 5 10 := by decide +kernel
private theorem row25_11 : validModel 2 5 11 := by decide +kernel
private theorem row25_12 : validModel 2 5 12 := by decide +kernel
private theorem row25_13 : validModel 2 5 13 := by decide +kernel
private theorem row25_14 : validModel 2 5 14 := by decide +kernel
private theorem row25_15 : validModel 2 5 15 := by decide +kernel
private theorem row25_16 : validModel 2 5 16 := by decide +kernel
private theorem row25_17 : validModel 2 5 17 := by decide +kernel
private theorem row25_18 : validModel 2 5 18 := by decide +kernel
private theorem row25_19 : validModel 2 5 19 := by decide +kernel
private theorem row25_20 : validModel 2 5 20 := by decide +kernel
private theorem row25_21 : validModel 2 5 21 := by decide +kernel
private theorem row25_22 : validModel 2 5 22 := by decide +kernel
private theorem row25_23 : validModel 2 5 23 := by decide +kernel
private theorem row25_24 : validModel 2 5 24 := by decide +kernel
private theorem row25_25 : validModel 2 5 25 := by decide +kernel
private theorem row25_26 : validModel 2 5 26 := by decide +kernel
private theorem row25_27 : validModel 2 5 27 := by decide +kernel
private theorem row25_28 : validModel 2 5 28 := by decide +kernel
private theorem row25_29 : validModel 2 5 29 := by decide +kernel
private theorem row25_30 : validModel 2 5 30 := by decide +kernel
private theorem row25_31 : validModel 2 5 31 := by decide +kernel
private theorem row25_32 : validModel 2 5 32 := by decide +kernel
private theorem row25_33 : validModel 2 5 33 := by decide +kernel
private theorem row25_34 : validModel 2 5 34 := by decide +kernel
private theorem row25_35 : validModel 2 5 35 := by decide +kernel
private theorem row25_36 : validModel 2 5 36 := by decide +kernel
private theorem row25_37 : validModel 2 5 37 := by decide +kernel
private theorem row25_38 : validModel 2 5 38 := by decide +kernel

theorem point25 : LocalRow 2 5 := by
  refine close 2 5 ?_ obs25
  intro r
  fin_cases r
  · exact row25_0
  · exact row25_1
  · exact row25_2
  · exact row25_3
  · exact row25_4
  · exact row25_5
  · exact row25_6
  · exact row25_7
  · exact row25_8
  · exact row25_9
  · exact row25_10
  · exact row25_11
  · exact row25_12
  · exact row25_13
  · exact row25_14
  · exact row25_15
  · exact row25_16
  · exact row25_17
  · exact row25_18
  · exact row25_19
  · exact row25_20
  · exact row25_21
  · exact row25_22
  · exact row25_23
  · exact row25_24
  · exact row25_25
  · exact row25_26
  · exact row25_27
  · exact row25_28
  · exact row25_29
  · exact row25_30
  · exact row25_31
  · exact row25_32
  · exact row25_33
  · exact row25_34
  · exact row25_35
  · exact row25_36
  · exact row25_37
  · exact row25_38

#print axioms point25
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
