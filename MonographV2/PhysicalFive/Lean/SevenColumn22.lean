import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs22 : validShape 2 2 := by decide +kernel
private theorem row22_0 : validModel 2 2 0 := by decide +kernel
private theorem row22_1 : validModel 2 2 1 := by decide +kernel
private theorem row22_2 : validModel 2 2 2 := by decide +kernel
private theorem row22_3 : validModel 2 2 3 := by decide +kernel
private theorem row22_4 : validModel 2 2 4 := by decide +kernel
private theorem row22_5 : validModel 2 2 5 := by decide +kernel
private theorem row22_6 : validModel 2 2 6 := by decide +kernel
private theorem row22_7 : validModel 2 2 7 := by decide +kernel
private theorem row22_8 : validModel 2 2 8 := by decide +kernel
private theorem row22_9 : validModel 2 2 9 := by decide +kernel
private theorem row22_10 : validModel 2 2 10 := by decide +kernel
private theorem row22_11 : validModel 2 2 11 := by decide +kernel
private theorem row22_12 : validModel 2 2 12 := by decide +kernel
private theorem row22_13 : validModel 2 2 13 := by decide +kernel
private theorem row22_14 : validModel 2 2 14 := by decide +kernel
private theorem row22_15 : validModel 2 2 15 := by decide +kernel
private theorem row22_16 : validModel 2 2 16 := by decide +kernel
private theorem row22_17 : validModel 2 2 17 := by decide +kernel
private theorem row22_18 : validModel 2 2 18 := by decide +kernel
private theorem row22_19 : validModel 2 2 19 := by decide +kernel
private theorem row22_20 : validModel 2 2 20 := by decide +kernel
private theorem row22_21 : validModel 2 2 21 := by decide +kernel
private theorem row22_22 : validModel 2 2 22 := by decide +kernel
private theorem row22_23 : validModel 2 2 23 := by decide +kernel
private theorem row22_24 : validModel 2 2 24 := by decide +kernel
private theorem row22_25 : validModel 2 2 25 := by decide +kernel
private theorem row22_26 : validModel 2 2 26 := by decide +kernel
private theorem row22_27 : validModel 2 2 27 := by decide +kernel
private theorem row22_28 : validModel 2 2 28 := by decide +kernel
private theorem row22_29 : validModel 2 2 29 := by decide +kernel
private theorem row22_30 : validModel 2 2 30 := by decide +kernel
private theorem row22_31 : validModel 2 2 31 := by decide +kernel
private theorem row22_32 : validModel 2 2 32 := by decide +kernel
private theorem row22_33 : validModel 2 2 33 := by decide +kernel
private theorem row22_34 : validModel 2 2 34 := by decide +kernel
private theorem row22_35 : validModel 2 2 35 := by decide +kernel
private theorem row22_36 : validModel 2 2 36 := by decide +kernel
private theorem row22_37 : validModel 2 2 37 := by decide +kernel
private theorem row22_38 : validModel 2 2 38 := by decide +kernel

theorem point22 : LocalRow 2 2 := by
  refine close 2 2 ?_ obs22
  intro r
  fin_cases r
  · exact row22_0
  · exact row22_1
  · exact row22_2
  · exact row22_3
  · exact row22_4
  · exact row22_5
  · exact row22_6
  · exact row22_7
  · exact row22_8
  · exact row22_9
  · exact row22_10
  · exact row22_11
  · exact row22_12
  · exact row22_13
  · exact row22_14
  · exact row22_15
  · exact row22_16
  · exact row22_17
  · exact row22_18
  · exact row22_19
  · exact row22_20
  · exact row22_21
  · exact row22_22
  · exact row22_23
  · exact row22_24
  · exact row22_25
  · exact row22_26
  · exact row22_27
  · exact row22_28
  · exact row22_29
  · exact row22_30
  · exact row22_31
  · exact row22_32
  · exact row22_33
  · exact row22_34
  · exact row22_35
  · exact row22_36
  · exact row22_37
  · exact row22_38

#print axioms point22
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
