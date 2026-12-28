import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs04 : validShape 0 4 := by decide +kernel
private theorem row04_0 : validModel 0 4 0 := by decide +kernel
private theorem row04_1 : validModel 0 4 1 := by decide +kernel
private theorem row04_2 : validModel 0 4 2 := by decide +kernel
private theorem row04_3 : validModel 0 4 3 := by decide +kernel
private theorem row04_4 : validModel 0 4 4 := by decide +kernel
private theorem row04_5 : validModel 0 4 5 := by decide +kernel
private theorem row04_6 : validModel 0 4 6 := by decide +kernel
private theorem row04_7 : validModel 0 4 7 := by decide +kernel
private theorem row04_8 : validModel 0 4 8 := by decide +kernel
private theorem row04_9 : validModel 0 4 9 := by decide +kernel
private theorem row04_10 : validModel 0 4 10 := by decide +kernel
private theorem row04_11 : validModel 0 4 11 := by decide +kernel
private theorem row04_12 : validModel 0 4 12 := by decide +kernel
private theorem row04_13 : validModel 0 4 13 := by decide +kernel
private theorem row04_14 : validModel 0 4 14 := by decide +kernel
private theorem row04_15 : validModel 0 4 15 := by decide +kernel
private theorem row04_16 : validModel 0 4 16 := by decide +kernel
private theorem row04_17 : validModel 0 4 17 := by decide +kernel
private theorem row04_18 : validModel 0 4 18 := by decide +kernel
private theorem row04_19 : validModel 0 4 19 := by decide +kernel
private theorem row04_20 : validModel 0 4 20 := by decide +kernel
private theorem row04_21 : validModel 0 4 21 := by decide +kernel
private theorem row04_22 : validModel 0 4 22 := by decide +kernel
private theorem row04_23 : validModel 0 4 23 := by decide +kernel
private theorem row04_24 : validModel 0 4 24 := by decide +kernel
private theorem row04_25 : validModel 0 4 25 := by decide +kernel
private theorem row04_26 : validModel 0 4 26 := by decide +kernel
private theorem row04_27 : validModel 0 4 27 := by decide +kernel
private theorem row04_28 : validModel 0 4 28 := by decide +kernel
private theorem row04_29 : validModel 0 4 29 := by decide +kernel
private theorem row04_30 : validModel 0 4 30 := by decide +kernel
private theorem row04_31 : validModel 0 4 31 := by decide +kernel
private theorem row04_32 : validModel 0 4 32 := by decide +kernel
private theorem row04_33 : validModel 0 4 33 := by decide +kernel
private theorem row04_34 : validModel 0 4 34 := by decide +kernel
private theorem row04_35 : validModel 0 4 35 := by decide +kernel
private theorem row04_36 : validModel 0 4 36 := by decide +kernel
private theorem row04_37 : validModel 0 4 37 := by decide +kernel
private theorem row04_38 : validModel 0 4 38 := by decide +kernel

theorem point04 : LocalRow 0 4 := by
  refine close 0 4 ?_ obs04
  intro r
  fin_cases r
  · exact row04_0
  · exact row04_1
  · exact row04_2
  · exact row04_3
  · exact row04_4
  · exact row04_5
  · exact row04_6
  · exact row04_7
  · exact row04_8
  · exact row04_9
  · exact row04_10
  · exact row04_11
  · exact row04_12
  · exact row04_13
  · exact row04_14
  · exact row04_15
  · exact row04_16
  · exact row04_17
  · exact row04_18
  · exact row04_19
  · exact row04_20
  · exact row04_21
  · exact row04_22
  · exact row04_23
  · exact row04_24
  · exact row04_25
  · exact row04_26
  · exact row04_27
  · exact row04_28
  · exact row04_29
  · exact row04_30
  · exact row04_31
  · exact row04_32
  · exact row04_33
  · exact row04_34
  · exact row04_35
  · exact row04_36
  · exact row04_37
  · exact row04_38

#print axioms point04
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
