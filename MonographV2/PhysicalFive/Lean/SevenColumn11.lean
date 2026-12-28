import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs11 : validShape 1 1 := by decide +kernel
private theorem row11_0 : validModel 1 1 0 := by decide +kernel
private theorem row11_1 : validModel 1 1 1 := by decide +kernel
private theorem row11_2 : validModel 1 1 2 := by decide +kernel
private theorem row11_3 : validModel 1 1 3 := by decide +kernel
private theorem row11_4 : validModel 1 1 4 := by decide +kernel
private theorem row11_5 : validModel 1 1 5 := by decide +kernel
private theorem row11_6 : validModel 1 1 6 := by decide +kernel
private theorem row11_7 : validModel 1 1 7 := by decide +kernel
private theorem row11_8 : validModel 1 1 8 := by decide +kernel
private theorem row11_9 : validModel 1 1 9 := by decide +kernel
private theorem row11_10 : validModel 1 1 10 := by decide +kernel
private theorem row11_11 : validModel 1 1 11 := by decide +kernel
private theorem row11_12 : validModel 1 1 12 := by decide +kernel
private theorem row11_13 : validModel 1 1 13 := by decide +kernel
private theorem row11_14 : validModel 1 1 14 := by decide +kernel
private theorem row11_15 : validModel 1 1 15 := by decide +kernel
private theorem row11_16 : validModel 1 1 16 := by decide +kernel
private theorem row11_17 : validModel 1 1 17 := by decide +kernel
private theorem row11_18 : validModel 1 1 18 := by decide +kernel
private theorem row11_19 : validModel 1 1 19 := by decide +kernel
private theorem row11_20 : validModel 1 1 20 := by decide +kernel
private theorem row11_21 : validModel 1 1 21 := by decide +kernel
private theorem row11_22 : validModel 1 1 22 := by decide +kernel
private theorem row11_23 : validModel 1 1 23 := by decide +kernel
private theorem row11_24 : validModel 1 1 24 := by decide +kernel
private theorem row11_25 : validModel 1 1 25 := by decide +kernel
private theorem row11_26 : validModel 1 1 26 := by decide +kernel
private theorem row11_27 : validModel 1 1 27 := by decide +kernel
private theorem row11_28 : validModel 1 1 28 := by decide +kernel
private theorem row11_29 : validModel 1 1 29 := by decide +kernel
private theorem row11_30 : validModel 1 1 30 := by decide +kernel
private theorem row11_31 : validModel 1 1 31 := by decide +kernel
private theorem row11_32 : validModel 1 1 32 := by decide +kernel
private theorem row11_33 : validModel 1 1 33 := by decide +kernel
private theorem row11_34 : validModel 1 1 34 := by decide +kernel
private theorem row11_35 : validModel 1 1 35 := by decide +kernel
private theorem row11_36 : validModel 1 1 36 := by decide +kernel
private theorem row11_37 : validModel 1 1 37 := by decide +kernel
private theorem row11_38 : validModel 1 1 38 := by decide +kernel

theorem point11 : LocalRow 1 1 := by
  refine close 1 1 ?_ obs11
  intro r
  fin_cases r
  · exact row11_0
  · exact row11_1
  · exact row11_2
  · exact row11_3
  · exact row11_4
  · exact row11_5
  · exact row11_6
  · exact row11_7
  · exact row11_8
  · exact row11_9
  · exact row11_10
  · exact row11_11
  · exact row11_12
  · exact row11_13
  · exact row11_14
  · exact row11_15
  · exact row11_16
  · exact row11_17
  · exact row11_18
  · exact row11_19
  · exact row11_20
  · exact row11_21
  · exact row11_22
  · exact row11_23
  · exact row11_24
  · exact row11_25
  · exact row11_26
  · exact row11_27
  · exact row11_28
  · exact row11_29
  · exact row11_30
  · exact row11_31
  · exact row11_32
  · exact row11_33
  · exact row11_34
  · exact row11_35
  · exact row11_36
  · exact row11_37
  · exact row11_38

#print axioms point11
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
