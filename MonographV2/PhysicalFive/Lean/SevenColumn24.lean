import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs24 : validShape 2 4 := by decide +kernel
private theorem row24_0 : validModel 2 4 0 := by decide +kernel
private theorem row24_1 : validModel 2 4 1 := by decide +kernel
private theorem row24_2 : validModel 2 4 2 := by decide +kernel
private theorem row24_3 : validModel 2 4 3 := by decide +kernel
private theorem row24_4 : validModel 2 4 4 := by decide +kernel
private theorem row24_5 : validModel 2 4 5 := by decide +kernel
private theorem row24_6 : validModel 2 4 6 := by decide +kernel
private theorem row24_7 : validModel 2 4 7 := by decide +kernel
private theorem row24_8 : validModel 2 4 8 := by decide +kernel
private theorem row24_9 : validModel 2 4 9 := by decide +kernel
private theorem row24_10 : validModel 2 4 10 := by decide +kernel
private theorem row24_11 : validModel 2 4 11 := by decide +kernel
private theorem row24_12 : validModel 2 4 12 := by decide +kernel
private theorem row24_13 : validModel 2 4 13 := by decide +kernel
private theorem row24_14 : validModel 2 4 14 := by decide +kernel
private theorem row24_15 : validModel 2 4 15 := by decide +kernel
private theorem row24_16 : validModel 2 4 16 := by decide +kernel
private theorem row24_17 : validModel 2 4 17 := by decide +kernel
private theorem row24_18 : validModel 2 4 18 := by decide +kernel
private theorem row24_19 : validModel 2 4 19 := by decide +kernel
private theorem row24_20 : validModel 2 4 20 := by decide +kernel
private theorem row24_21 : validModel 2 4 21 := by decide +kernel
private theorem row24_22 : validModel 2 4 22 := by decide +kernel
private theorem row24_23 : validModel 2 4 23 := by decide +kernel
private theorem row24_24 : validModel 2 4 24 := by decide +kernel
private theorem row24_25 : validModel 2 4 25 := by decide +kernel
private theorem row24_26 : validModel 2 4 26 := by decide +kernel
private theorem row24_27 : validModel 2 4 27 := by decide +kernel
private theorem row24_28 : validModel 2 4 28 := by decide +kernel
private theorem row24_29 : validModel 2 4 29 := by decide +kernel
private theorem row24_30 : validModel 2 4 30 := by decide +kernel
private theorem row24_31 : validModel 2 4 31 := by decide +kernel
private theorem row24_32 : validModel 2 4 32 := by decide +kernel
private theorem row24_33 : validModel 2 4 33 := by decide +kernel
private theorem row24_34 : validModel 2 4 34 := by decide +kernel
private theorem row24_35 : validModel 2 4 35 := by decide +kernel
private theorem row24_36 : validModel 2 4 36 := by decide +kernel
private theorem row24_37 : validModel 2 4 37 := by decide +kernel
private theorem row24_38 : validModel 2 4 38 := by decide +kernel

theorem point24 : LocalRow 2 4 := by
  refine close 2 4 ?_ obs24
  intro r
  fin_cases r
  · exact row24_0
  · exact row24_1
  · exact row24_2
  · exact row24_3
  · exact row24_4
  · exact row24_5
  · exact row24_6
  · exact row24_7
  · exact row24_8
  · exact row24_9
  · exact row24_10
  · exact row24_11
  · exact row24_12
  · exact row24_13
  · exact row24_14
  · exact row24_15
  · exact row24_16
  · exact row24_17
  · exact row24_18
  · exact row24_19
  · exact row24_20
  · exact row24_21
  · exact row24_22
  · exact row24_23
  · exact row24_24
  · exact row24_25
  · exact row24_26
  · exact row24_27
  · exact row24_28
  · exact row24_29
  · exact row24_30
  · exact row24_31
  · exact row24_32
  · exact row24_33
  · exact row24_34
  · exact row24_35
  · exact row24_36
  · exact row24_37
  · exact row24_38

#print axioms point24
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
