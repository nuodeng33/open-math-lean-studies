import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs06 : validShape 0 6 := by decide +kernel
private theorem row06_0 : validModel 0 6 0 := by decide +kernel
private theorem row06_1 : validModel 0 6 1 := by decide +kernel
private theorem row06_2 : validModel 0 6 2 := by decide +kernel
private theorem row06_3 : validModel 0 6 3 := by decide +kernel
private theorem row06_4 : validModel 0 6 4 := by decide +kernel
private theorem row06_5 : validModel 0 6 5 := by decide +kernel
private theorem row06_6 : validModel 0 6 6 := by decide +kernel
private theorem row06_7 : validModel 0 6 7 := by decide +kernel
private theorem row06_8 : validModel 0 6 8 := by decide +kernel
private theorem row06_9 : validModel 0 6 9 := by decide +kernel
private theorem row06_10 : validModel 0 6 10 := by decide +kernel
private theorem row06_11 : validModel 0 6 11 := by decide +kernel
private theorem row06_12 : validModel 0 6 12 := by decide +kernel
private theorem row06_13 : validModel 0 6 13 := by decide +kernel
private theorem row06_14 : validModel 0 6 14 := by decide +kernel
private theorem row06_15 : validModel 0 6 15 := by decide +kernel
private theorem row06_16 : validModel 0 6 16 := by decide +kernel
private theorem row06_17 : validModel 0 6 17 := by decide +kernel
private theorem row06_18 : validModel 0 6 18 := by decide +kernel
private theorem row06_19 : validModel 0 6 19 := by decide +kernel
private theorem row06_20 : validModel 0 6 20 := by decide +kernel
private theorem row06_21 : validModel 0 6 21 := by decide +kernel
private theorem row06_22 : validModel 0 6 22 := by decide +kernel
private theorem row06_23 : validModel 0 6 23 := by decide +kernel
private theorem row06_24 : validModel 0 6 24 := by decide +kernel
private theorem row06_25 : validModel 0 6 25 := by decide +kernel
private theorem row06_26 : validModel 0 6 26 := by decide +kernel
private theorem row06_27 : validModel 0 6 27 := by decide +kernel
private theorem row06_28 : validModel 0 6 28 := by decide +kernel
private theorem row06_29 : validModel 0 6 29 := by decide +kernel
private theorem row06_30 : validModel 0 6 30 := by decide +kernel
private theorem row06_31 : validModel 0 6 31 := by decide +kernel
private theorem row06_32 : validModel 0 6 32 := by decide +kernel
private theorem row06_33 : validModel 0 6 33 := by decide +kernel
private theorem row06_34 : validModel 0 6 34 := by decide +kernel
private theorem row06_35 : validModel 0 6 35 := by decide +kernel
private theorem row06_36 : validModel 0 6 36 := by decide +kernel
private theorem row06_37 : validModel 0 6 37 := by decide +kernel
private theorem row06_38 : validModel 0 6 38 := by decide +kernel

theorem point06 : LocalRow 0 6 := by
  refine close 0 6 ?_ obs06
  intro r
  fin_cases r
  · exact row06_0
  · exact row06_1
  · exact row06_2
  · exact row06_3
  · exact row06_4
  · exact row06_5
  · exact row06_6
  · exact row06_7
  · exact row06_8
  · exact row06_9
  · exact row06_10
  · exact row06_11
  · exact row06_12
  · exact row06_13
  · exact row06_14
  · exact row06_15
  · exact row06_16
  · exact row06_17
  · exact row06_18
  · exact row06_19
  · exact row06_20
  · exact row06_21
  · exact row06_22
  · exact row06_23
  · exact row06_24
  · exact row06_25
  · exact row06_26
  · exact row06_27
  · exact row06_28
  · exact row06_29
  · exact row06_30
  · exact row06_31
  · exact row06_32
  · exact row06_33
  · exact row06_34
  · exact row06_35
  · exact row06_36
  · exact row06_37
  · exact row06_38

#print axioms point06
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
