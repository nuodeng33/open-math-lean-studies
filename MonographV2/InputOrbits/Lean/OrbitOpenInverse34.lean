import OrbitOpenRows34A

namespace MF25.FullOrbit.Degree34
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

theorem inverse_table : A * B = 1 := by
  ext i j
  fin_cases i
  · exact inverse_0 j
  · exact inverse_1 j
  · exact inverse_2 j
  · exact inverse_3 j
  · exact inverse_4 j
  · exact inverse_5 j
  · exact inverse_6 j
  · exact inverse_7 j
  · exact inverse_8 j
  · exact inverse_9 j
  · exact inverse_10 j
  · exact inverse_11 j
  · exact inverse_12 j
  · exact inverse_13 j
  · exact inverse_14 j
  · exact inverse_15 j
  · exact inverse_16 j
  · exact inverse_17 j
  · exact inverse_18 j
  · exact inverse_19 j
  · exact inverse_20 j
  · exact inverse_21 j
  · exact inverse_22 j
  · exact inverse_23 j
  · exact inverse_24 j
  · exact inverse_25 j
  · exact inverse_26 j
  · exact inverse_27 j
  · exact inverse_28 j
  · exact inverse_29 j
  · exact inverse_30 j
  · exact inverse_31 j
  · exact inverse_32 j
  · exact inverse_33 j
  · exact inverse_34 j
#print axioms inverse_table
end
end MF25.FullOrbit.Degree34
