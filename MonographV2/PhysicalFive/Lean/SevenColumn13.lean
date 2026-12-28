import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs13 : validShape 1 3 := by decide +kernel
private theorem row13_0 : validModel 1 3 0 := by decide +kernel
private theorem row13_1 : validModel 1 3 1 := by decide +kernel
private theorem row13_2 : validModel 1 3 2 := by decide +kernel
private theorem row13_3 : validModel 1 3 3 := by decide +kernel
private theorem row13_4 : validModel 1 3 4 := by decide +kernel
private theorem row13_5 : validModel 1 3 5 := by decide +kernel
private theorem row13_6 : validModel 1 3 6 := by decide +kernel
private theorem row13_7 : validModel 1 3 7 := by decide +kernel
private theorem row13_8 : validModel 1 3 8 := by decide +kernel
private theorem row13_9 : validModel 1 3 9 := by decide +kernel
private theorem row13_10 : validModel 1 3 10 := by decide +kernel
private theorem row13_11 : validModel 1 3 11 := by decide +kernel
private theorem row13_12 : validModel 1 3 12 := by decide +kernel
private theorem row13_13 : validModel 1 3 13 := by decide +kernel
private theorem row13_14 : validModel 1 3 14 := by decide +kernel
private theorem row13_15 : validModel 1 3 15 := by decide +kernel
private theorem row13_16 : validModel 1 3 16 := by decide +kernel
private theorem row13_17 : validModel 1 3 17 := by decide +kernel
private theorem row13_18 : validModel 1 3 18 := by decide +kernel
private theorem row13_19 : validModel 1 3 19 := by decide +kernel
private theorem row13_20 : validModel 1 3 20 := by decide +kernel
private theorem row13_21 : validModel 1 3 21 := by decide +kernel
private theorem row13_22 : validModel 1 3 22 := by decide +kernel
private theorem row13_23 : validModel 1 3 23 := by decide +kernel
private theorem row13_24 : validModel 1 3 24 := by decide +kernel
private theorem row13_25 : validModel 1 3 25 := by decide +kernel
private theorem row13_26 : validModel 1 3 26 := by decide +kernel
private theorem row13_27 : validModel 1 3 27 := by decide +kernel
private theorem row13_28 : validModel 1 3 28 := by decide +kernel
private theorem row13_29 : validModel 1 3 29 := by decide +kernel
private theorem row13_30 : validModel 1 3 30 := by decide +kernel
private theorem row13_31 : validModel 1 3 31 := by decide +kernel
private theorem row13_32 : validModel 1 3 32 := by decide +kernel
private theorem row13_33 : validModel 1 3 33 := by decide +kernel
private theorem row13_34 : validModel 1 3 34 := by decide +kernel
private theorem row13_35 : validModel 1 3 35 := by decide +kernel
private theorem row13_36 : validModel 1 3 36 := by decide +kernel
private theorem row13_37 : validModel 1 3 37 := by decide +kernel
private theorem row13_38 : validModel 1 3 38 := by decide +kernel

theorem point13 : LocalRow 1 3 := by
  refine close 1 3 ?_ obs13
  intro r
  fin_cases r
  · exact row13_0
  · exact row13_1
  · exact row13_2
  · exact row13_3
  · exact row13_4
  · exact row13_5
  · exact row13_6
  · exact row13_7
  · exact row13_8
  · exact row13_9
  · exact row13_10
  · exact row13_11
  · exact row13_12
  · exact row13_13
  · exact row13_14
  · exact row13_15
  · exact row13_16
  · exact row13_17
  · exact row13_18
  · exact row13_19
  · exact row13_20
  · exact row13_21
  · exact row13_22
  · exact row13_23
  · exact row13_24
  · exact row13_25
  · exact row13_26
  · exact row13_27
  · exact row13_28
  · exact row13_29
  · exact row13_30
  · exact row13_31
  · exact row13_32
  · exact row13_33
  · exact row13_34
  · exact row13_35
  · exact row13_36
  · exact row13_37
  · exact row13_38

#print axioms point13
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
