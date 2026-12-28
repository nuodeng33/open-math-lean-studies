import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs12 : validShape 1 2 := by decide +kernel
private theorem row12_0 : validModel 1 2 0 := by decide +kernel
private theorem row12_1 : validModel 1 2 1 := by decide +kernel
private theorem row12_2 : validModel 1 2 2 := by decide +kernel
private theorem row12_3 : validModel 1 2 3 := by decide +kernel
private theorem row12_4 : validModel 1 2 4 := by decide +kernel
private theorem row12_5 : validModel 1 2 5 := by decide +kernel
private theorem row12_6 : validModel 1 2 6 := by decide +kernel
private theorem row12_7 : validModel 1 2 7 := by decide +kernel
private theorem row12_8 : validModel 1 2 8 := by decide +kernel
private theorem row12_9 : validModel 1 2 9 := by decide +kernel
private theorem row12_10 : validModel 1 2 10 := by decide +kernel
private theorem row12_11 : validModel 1 2 11 := by decide +kernel
private theorem row12_12 : validModel 1 2 12 := by decide +kernel
private theorem row12_13 : validModel 1 2 13 := by decide +kernel
private theorem row12_14 : validModel 1 2 14 := by decide +kernel
private theorem row12_15 : validModel 1 2 15 := by decide +kernel
private theorem row12_16 : validModel 1 2 16 := by decide +kernel
private theorem row12_17 : validModel 1 2 17 := by decide +kernel
private theorem row12_18 : validModel 1 2 18 := by decide +kernel
private theorem row12_19 : validModel 1 2 19 := by decide +kernel
private theorem row12_20 : validModel 1 2 20 := by decide +kernel
private theorem row12_21 : validModel 1 2 21 := by decide +kernel
private theorem row12_22 : validModel 1 2 22 := by decide +kernel
private theorem row12_23 : validModel 1 2 23 := by decide +kernel
private theorem row12_24 : validModel 1 2 24 := by decide +kernel
private theorem row12_25 : validModel 1 2 25 := by decide +kernel
private theorem row12_26 : validModel 1 2 26 := by decide +kernel
private theorem row12_27 : validModel 1 2 27 := by decide +kernel
private theorem row12_28 : validModel 1 2 28 := by decide +kernel
private theorem row12_29 : validModel 1 2 29 := by decide +kernel
private theorem row12_30 : validModel 1 2 30 := by decide +kernel
private theorem row12_31 : validModel 1 2 31 := by decide +kernel
private theorem row12_32 : validModel 1 2 32 := by decide +kernel
private theorem row12_33 : validModel 1 2 33 := by decide +kernel
private theorem row12_34 : validModel 1 2 34 := by decide +kernel
private theorem row12_35 : validModel 1 2 35 := by decide +kernel
private theorem row12_36 : validModel 1 2 36 := by decide +kernel
private theorem row12_37 : validModel 1 2 37 := by decide +kernel
private theorem row12_38 : validModel 1 2 38 := by decide +kernel

theorem point12 : LocalRow 1 2 := by
  refine close 1 2 ?_ obs12
  intro r
  fin_cases r
  · exact row12_0
  · exact row12_1
  · exact row12_2
  · exact row12_3
  · exact row12_4
  · exact row12_5
  · exact row12_6
  · exact row12_7
  · exact row12_8
  · exact row12_9
  · exact row12_10
  · exact row12_11
  · exact row12_12
  · exact row12_13
  · exact row12_14
  · exact row12_15
  · exact row12_16
  · exact row12_17
  · exact row12_18
  · exact row12_19
  · exact row12_20
  · exact row12_21
  · exact row12_22
  · exact row12_23
  · exact row12_24
  · exact row12_25
  · exact row12_26
  · exact row12_27
  · exact row12_28
  · exact row12_29
  · exact row12_30
  · exact row12_31
  · exact row12_32
  · exact row12_33
  · exact row12_34
  · exact row12_35
  · exact row12_36
  · exact row12_37
  · exact row12_38

#print axioms point12
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
