import SevenColumnCheck

/-! Certified ordinary, contact and mixed response row for one scale and one pair of marks. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option Elab.async false

private theorem obs03 : validShape 0 3 := by decide +kernel
private theorem row03_0 : validModel 0 3 0 := by decide +kernel
private theorem row03_1 : validModel 0 3 1 := by decide +kernel
private theorem row03_2 : validModel 0 3 2 := by decide +kernel
private theorem row03_3 : validModel 0 3 3 := by decide +kernel
private theorem row03_4 : validModel 0 3 4 := by decide +kernel
private theorem row03_5 : validModel 0 3 5 := by decide +kernel
private theorem row03_6 : validModel 0 3 6 := by decide +kernel
private theorem row03_7 : validModel 0 3 7 := by decide +kernel
private theorem row03_8 : validModel 0 3 8 := by decide +kernel
private theorem row03_9 : validModel 0 3 9 := by decide +kernel
private theorem row03_10 : validModel 0 3 10 := by decide +kernel
private theorem row03_11 : validModel 0 3 11 := by decide +kernel
private theorem row03_12 : validModel 0 3 12 := by decide +kernel
private theorem row03_13 : validModel 0 3 13 := by decide +kernel
private theorem row03_14 : validModel 0 3 14 := by decide +kernel
private theorem row03_15 : validModel 0 3 15 := by decide +kernel
private theorem row03_16 : validModel 0 3 16 := by decide +kernel
private theorem row03_17 : validModel 0 3 17 := by decide +kernel
private theorem row03_18 : validModel 0 3 18 := by decide +kernel
private theorem row03_19 : validModel 0 3 19 := by decide +kernel
private theorem row03_20 : validModel 0 3 20 := by decide +kernel
private theorem row03_21 : validModel 0 3 21 := by decide +kernel
private theorem row03_22 : validModel 0 3 22 := by decide +kernel
private theorem row03_23 : validModel 0 3 23 := by decide +kernel
private theorem row03_24 : validModel 0 3 24 := by decide +kernel
private theorem row03_25 : validModel 0 3 25 := by decide +kernel
private theorem row03_26 : validModel 0 3 26 := by decide +kernel
private theorem row03_27 : validModel 0 3 27 := by decide +kernel
private theorem row03_28 : validModel 0 3 28 := by decide +kernel
private theorem row03_29 : validModel 0 3 29 := by decide +kernel
private theorem row03_30 : validModel 0 3 30 := by decide +kernel
private theorem row03_31 : validModel 0 3 31 := by decide +kernel
private theorem row03_32 : validModel 0 3 32 := by decide +kernel
private theorem row03_33 : validModel 0 3 33 := by decide +kernel
private theorem row03_34 : validModel 0 3 34 := by decide +kernel
private theorem row03_35 : validModel 0 3 35 := by decide +kernel
private theorem row03_36 : validModel 0 3 36 := by decide +kernel
private theorem row03_37 : validModel 0 3 37 := by decide +kernel
private theorem row03_38 : validModel 0 3 38 := by decide +kernel

theorem point03 : LocalRow 0 3 := by
  refine close 0 3 ?_ obs03
  intro r
  fin_cases r
  · exact row03_0
  · exact row03_1
  · exact row03_2
  · exact row03_3
  · exact row03_4
  · exact row03_5
  · exact row03_6
  · exact row03_7
  · exact row03_8
  · exact row03_9
  · exact row03_10
  · exact row03_11
  · exact row03_12
  · exact row03_13
  · exact row03_14
  · exact row03_15
  · exact row03_16
  · exact row03_17
  · exact row03_18
  · exact row03_19
  · exact row03_20
  · exact row03_21
  · exact row03_22
  · exact row03_23
  · exact row03_24
  · exact row03_25
  · exact row03_26
  · exact row03_27
  · exact row03_28
  · exact row03_29
  · exact row03_30
  · exact row03_31
  · exact row03_32
  · exact row03_33
  · exact row03_34
  · exact row03_35
  · exact row03_36
  · exact row03_37
  · exact row03_38

#print axioms point03
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
