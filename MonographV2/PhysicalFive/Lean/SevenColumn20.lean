import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs20 : validShape 2 0 := by decide +kernel
private theorem row20_0 : validModel 2 0 0 := by decide +kernel
private theorem row20_1 : validModel 2 0 1 := by decide +kernel
private theorem row20_2 : validModel 2 0 2 := by decide +kernel
private theorem row20_3 : validModel 2 0 3 := by decide +kernel
private theorem row20_4 : validModel 2 0 4 := by decide +kernel
private theorem row20_5 : validModel 2 0 5 := by decide +kernel
private theorem row20_6 : validModel 2 0 6 := by decide +kernel
private theorem row20_7 : validModel 2 0 7 := by decide +kernel
private theorem row20_8 : validModel 2 0 8 := by decide +kernel
private theorem row20_9 : validModel 2 0 9 := by decide +kernel
private theorem row20_10 : validModel 2 0 10 := by decide +kernel
private theorem row20_11 : validModel 2 0 11 := by decide +kernel
private theorem row20_12 : validModel 2 0 12 := by decide +kernel
private theorem row20_13 : validModel 2 0 13 := by decide +kernel
private theorem row20_14 : validModel 2 0 14 := by decide +kernel
private theorem row20_15 : validModel 2 0 15 := by decide +kernel
private theorem row20_16 : validModel 2 0 16 := by decide +kernel
private theorem row20_17 : validModel 2 0 17 := by decide +kernel
private theorem row20_18 : validModel 2 0 18 := by decide +kernel
private theorem row20_19 : validModel 2 0 19 := by decide +kernel
private theorem row20_20 : validModel 2 0 20 := by decide +kernel
private theorem row20_21 : validModel 2 0 21 := by decide +kernel
private theorem row20_22 : validModel 2 0 22 := by decide +kernel
private theorem row20_23 : validModel 2 0 23 := by decide +kernel
private theorem row20_24 : validModel 2 0 24 := by decide +kernel
private theorem row20_25 : validModel 2 0 25 := by decide +kernel
private theorem row20_26 : validModel 2 0 26 := by decide +kernel
private theorem row20_27 : validModel 2 0 27 := by decide +kernel
private theorem row20_28 : validModel 2 0 28 := by decide +kernel
private theorem row20_29 : validModel 2 0 29 := by decide +kernel
private theorem row20_30 : validModel 2 0 30 := by decide +kernel
private theorem row20_31 : validModel 2 0 31 := by decide +kernel
private theorem row20_32 : validModel 2 0 32 := by decide +kernel
private theorem row20_33 : validModel 2 0 33 := by decide +kernel
private theorem row20_34 : validModel 2 0 34 := by decide +kernel
private theorem row20_35 : validModel 2 0 35 := by decide +kernel
private theorem row20_36 : validModel 2 0 36 := by decide +kernel
private theorem row20_37 : validModel 2 0 37 := by decide +kernel
private theorem row20_38 : validModel 2 0 38 := by decide +kernel

theorem point20 : LocalRow 2 0 := by
  refine close 2 0 ?_ obs20
  intro r
  fin_cases r
  · exact row20_0
  · exact row20_1
  · exact row20_2
  · exact row20_3
  · exact row20_4
  · exact row20_5
  · exact row20_6
  · exact row20_7
  · exact row20_8
  · exact row20_9
  · exact row20_10
  · exact row20_11
  · exact row20_12
  · exact row20_13
  · exact row20_14
  · exact row20_15
  · exact row20_16
  · exact row20_17
  · exact row20_18
  · exact row20_19
  · exact row20_20
  · exact row20_21
  · exact row20_22
  · exact row20_23
  · exact row20_24
  · exact row20_25
  · exact row20_26
  · exact row20_27
  · exact row20_28
  · exact row20_29
  · exact row20_30
  · exact row20_31
  · exact row20_32
  · exact row20_33
  · exact row20_34
  · exact row20_35
  · exact row20_36
  · exact row20_37
  · exact row20_38

#print axioms point20
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
