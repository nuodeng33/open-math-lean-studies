import OrbitOpenRows56A
import OrbitOpenRows56B
import OrbitOpenRows56C

namespace MF25.FullOrbit.Degree56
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
  · exact inverse_35 j
  · exact inverse_36 j
  · exact inverse_37 j
  · exact inverse_38 j
  · exact inverse_39 j
  · exact inverse_40 j
  · exact inverse_41 j
  · exact inverse_42 j
  · exact inverse_43 j
  · exact inverse_44 j
  · exact inverse_45 j
  · exact inverse_46 j
  · exact inverse_47 j
  · exact inverse_48 j
  · exact inverse_49 j
  · exact inverse_50 j
  · exact inverse_51 j
  · exact inverse_52 j
  · exact inverse_53 j
  · exact inverse_54 j
  · exact inverse_55 j
  · exact inverse_56 j
#print axioms inverse_table
end
end MF25.FullOrbit.Degree56
