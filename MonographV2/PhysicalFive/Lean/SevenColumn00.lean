import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs00 : validShape 0 0 := by decide +kernel
private theorem row00_0 : validModel 0 0 0 := by decide +kernel
private theorem row00_1 : validModel 0 0 1 := by decide +kernel
private theorem row00_2 : validModel 0 0 2 := by decide +kernel
private theorem row00_3 : validModel 0 0 3 := by decide +kernel
private theorem row00_4 : validModel 0 0 4 := by decide +kernel
private theorem row00_5 : validModel 0 0 5 := by decide +kernel
private theorem row00_6 : validModel 0 0 6 := by decide +kernel
private theorem row00_7 : validModel 0 0 7 := by decide +kernel
private theorem row00_8 : validModel 0 0 8 := by decide +kernel
private theorem row00_9 : validModel 0 0 9 := by decide +kernel
private theorem row00_10 : validModel 0 0 10 := by decide +kernel
private theorem row00_11 : validModel 0 0 11 := by decide +kernel
private theorem row00_12 : validModel 0 0 12 := by decide +kernel
private theorem row00_13 : validModel 0 0 13 := by decide +kernel
private theorem row00_14 : validModel 0 0 14 := by decide +kernel
private theorem row00_15 : validModel 0 0 15 := by decide +kernel
private theorem row00_16 : validModel 0 0 16 := by decide +kernel
private theorem row00_17 : validModel 0 0 17 := by decide +kernel
private theorem row00_18 : validModel 0 0 18 := by decide +kernel
private theorem row00_19 : validModel 0 0 19 := by decide +kernel
private theorem row00_20 : validModel 0 0 20 := by decide +kernel
private theorem row00_21 : validModel 0 0 21 := by decide +kernel
private theorem row00_22 : validModel 0 0 22 := by decide +kernel
private theorem row00_23 : validModel 0 0 23 := by decide +kernel
private theorem row00_24 : validModel 0 0 24 := by decide +kernel
private theorem row00_25 : validModel 0 0 25 := by decide +kernel
private theorem row00_26 : validModel 0 0 26 := by decide +kernel
private theorem row00_27 : validModel 0 0 27 := by decide +kernel
private theorem row00_28 : validModel 0 0 28 := by decide +kernel
private theorem row00_29 : validModel 0 0 29 := by decide +kernel
private theorem row00_30 : validModel 0 0 30 := by decide +kernel
private theorem row00_31 : validModel 0 0 31 := by decide +kernel
private theorem row00_32 : validModel 0 0 32 := by decide +kernel
private theorem row00_33 : validModel 0 0 33 := by decide +kernel
private theorem row00_34 : validModel 0 0 34 := by decide +kernel
private theorem row00_35 : validModel 0 0 35 := by decide +kernel
private theorem row00_36 : validModel 0 0 36 := by decide +kernel
private theorem row00_37 : validModel 0 0 37 := by decide +kernel
private theorem row00_38 : validModel 0 0 38 := by decide +kernel

theorem point00 : LocalRow 0 0 := by
  refine close 0 0 ?_ obs00
  intro r
  fin_cases r
  · exact row00_0
  · exact row00_1
  · exact row00_2
  · exact row00_3
  · exact row00_4
  · exact row00_5
  · exact row00_6
  · exact row00_7
  · exact row00_8
  · exact row00_9
  · exact row00_10
  · exact row00_11
  · exact row00_12
  · exact row00_13
  · exact row00_14
  · exact row00_15
  · exact row00_16
  · exact row00_17
  · exact row00_18
  · exact row00_19
  · exact row00_20
  · exact row00_21
  · exact row00_22
  · exact row00_23
  · exact row00_24
  · exact row00_25
  · exact row00_26
  · exact row00_27
  · exact row00_28
  · exact row00_29
  · exact row00_30
  · exact row00_31
  · exact row00_32
  · exact row00_33
  · exact row00_34
  · exact row00_35
  · exact row00_36
  · exact row00_37
  · exact row00_38

#print axioms point00
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
