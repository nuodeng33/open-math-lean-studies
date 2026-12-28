import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs05 : validShape 0 5 := by decide +kernel
private theorem row05_0 : validModel 0 5 0 := by decide +kernel
private theorem row05_1 : validModel 0 5 1 := by decide +kernel
private theorem row05_2 : validModel 0 5 2 := by decide +kernel
private theorem row05_3 : validModel 0 5 3 := by decide +kernel
private theorem row05_4 : validModel 0 5 4 := by decide +kernel
private theorem row05_5 : validModel 0 5 5 := by decide +kernel
private theorem row05_6 : validModel 0 5 6 := by decide +kernel
private theorem row05_7 : validModel 0 5 7 := by decide +kernel
private theorem row05_8 : validModel 0 5 8 := by decide +kernel
private theorem row05_9 : validModel 0 5 9 := by decide +kernel
private theorem row05_10 : validModel 0 5 10 := by decide +kernel
private theorem row05_11 : validModel 0 5 11 := by decide +kernel
private theorem row05_12 : validModel 0 5 12 := by decide +kernel
private theorem row05_13 : validModel 0 5 13 := by decide +kernel
private theorem row05_14 : validModel 0 5 14 := by decide +kernel
private theorem row05_15 : validModel 0 5 15 := by decide +kernel
private theorem row05_16 : validModel 0 5 16 := by decide +kernel
private theorem row05_17 : validModel 0 5 17 := by decide +kernel
private theorem row05_18 : validModel 0 5 18 := by decide +kernel
private theorem row05_19 : validModel 0 5 19 := by decide +kernel
private theorem row05_20 : validModel 0 5 20 := by decide +kernel
private theorem row05_21 : validModel 0 5 21 := by decide +kernel
private theorem row05_22 : validModel 0 5 22 := by decide +kernel
private theorem row05_23 : validModel 0 5 23 := by decide +kernel
private theorem row05_24 : validModel 0 5 24 := by decide +kernel
private theorem row05_25 : validModel 0 5 25 := by decide +kernel
private theorem row05_26 : validModel 0 5 26 := by decide +kernel
private theorem row05_27 : validModel 0 5 27 := by decide +kernel
private theorem row05_28 : validModel 0 5 28 := by decide +kernel
private theorem row05_29 : validModel 0 5 29 := by decide +kernel
private theorem row05_30 : validModel 0 5 30 := by decide +kernel
private theorem row05_31 : validModel 0 5 31 := by decide +kernel
private theorem row05_32 : validModel 0 5 32 := by decide +kernel
private theorem row05_33 : validModel 0 5 33 := by decide +kernel
private theorem row05_34 : validModel 0 5 34 := by decide +kernel
private theorem row05_35 : validModel 0 5 35 := by decide +kernel
private theorem row05_36 : validModel 0 5 36 := by decide +kernel
private theorem row05_37 : validModel 0 5 37 := by decide +kernel
private theorem row05_38 : validModel 0 5 38 := by decide +kernel

theorem point05 : LocalRow 0 5 := by
  refine close 0 5 ?_ obs05
  intro r
  fin_cases r
  · exact row05_0
  · exact row05_1
  · exact row05_2
  · exact row05_3
  · exact row05_4
  · exact row05_5
  · exact row05_6
  · exact row05_7
  · exact row05_8
  · exact row05_9
  · exact row05_10
  · exact row05_11
  · exact row05_12
  · exact row05_13
  · exact row05_14
  · exact row05_15
  · exact row05_16
  · exact row05_17
  · exact row05_18
  · exact row05_19
  · exact row05_20
  · exact row05_21
  · exact row05_22
  · exact row05_23
  · exact row05_24
  · exact row05_25
  · exact row05_26
  · exact row05_27
  · exact row05_28
  · exact row05_29
  · exact row05_30
  · exact row05_31
  · exact row05_32
  · exact row05_33
  · exact row05_34
  · exact row05_35
  · exact row05_36
  · exact row05_37
  · exact row05_38

#print axioms point05
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
