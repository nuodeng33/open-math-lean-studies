import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs10 : validShape 1 0 := by decide +kernel
private theorem row10_0 : validModel 1 0 0 := by decide +kernel
private theorem row10_1 : validModel 1 0 1 := by decide +kernel
private theorem row10_2 : validModel 1 0 2 := by decide +kernel
private theorem row10_3 : validModel 1 0 3 := by decide +kernel
private theorem row10_4 : validModel 1 0 4 := by decide +kernel
private theorem row10_5 : validModel 1 0 5 := by decide +kernel
private theorem row10_6 : validModel 1 0 6 := by decide +kernel
private theorem row10_7 : validModel 1 0 7 := by decide +kernel
private theorem row10_8 : validModel 1 0 8 := by decide +kernel
private theorem row10_9 : validModel 1 0 9 := by decide +kernel
private theorem row10_10 : validModel 1 0 10 := by decide +kernel
private theorem row10_11 : validModel 1 0 11 := by decide +kernel
private theorem row10_12 : validModel 1 0 12 := by decide +kernel
private theorem row10_13 : validModel 1 0 13 := by decide +kernel
private theorem row10_14 : validModel 1 0 14 := by decide +kernel
private theorem row10_15 : validModel 1 0 15 := by decide +kernel
private theorem row10_16 : validModel 1 0 16 := by decide +kernel
private theorem row10_17 : validModel 1 0 17 := by decide +kernel
private theorem row10_18 : validModel 1 0 18 := by decide +kernel
private theorem row10_19 : validModel 1 0 19 := by decide +kernel
private theorem row10_20 : validModel 1 0 20 := by decide +kernel
private theorem row10_21 : validModel 1 0 21 := by decide +kernel
private theorem row10_22 : validModel 1 0 22 := by decide +kernel
private theorem row10_23 : validModel 1 0 23 := by decide +kernel
private theorem row10_24 : validModel 1 0 24 := by decide +kernel
private theorem row10_25 : validModel 1 0 25 := by decide +kernel
private theorem row10_26 : validModel 1 0 26 := by decide +kernel
private theorem row10_27 : validModel 1 0 27 := by decide +kernel
private theorem row10_28 : validModel 1 0 28 := by decide +kernel
private theorem row10_29 : validModel 1 0 29 := by decide +kernel
private theorem row10_30 : validModel 1 0 30 := by decide +kernel
private theorem row10_31 : validModel 1 0 31 := by decide +kernel
private theorem row10_32 : validModel 1 0 32 := by decide +kernel
private theorem row10_33 : validModel 1 0 33 := by decide +kernel
private theorem row10_34 : validModel 1 0 34 := by decide +kernel
private theorem row10_35 : validModel 1 0 35 := by decide +kernel
private theorem row10_36 : validModel 1 0 36 := by decide +kernel
private theorem row10_37 : validModel 1 0 37 := by decide +kernel
private theorem row10_38 : validModel 1 0 38 := by decide +kernel

theorem point10 : LocalRow 1 0 := by
  refine close 1 0 ?_ obs10
  intro r
  fin_cases r
  · exact row10_0
  · exact row10_1
  · exact row10_2
  · exact row10_3
  · exact row10_4
  · exact row10_5
  · exact row10_6
  · exact row10_7
  · exact row10_8
  · exact row10_9
  · exact row10_10
  · exact row10_11
  · exact row10_12
  · exact row10_13
  · exact row10_14
  · exact row10_15
  · exact row10_16
  · exact row10_17
  · exact row10_18
  · exact row10_19
  · exact row10_20
  · exact row10_21
  · exact row10_22
  · exact row10_23
  · exact row10_24
  · exact row10_25
  · exact row10_26
  · exact row10_27
  · exact row10_28
  · exact row10_29
  · exact row10_30
  · exact row10_31
  · exact row10_32
  · exact row10_33
  · exact row10_34
  · exact row10_35
  · exact row10_36
  · exact row10_37
  · exact row10_38

#print axioms point10
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
