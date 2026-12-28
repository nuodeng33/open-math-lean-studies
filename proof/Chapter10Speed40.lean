module

public import Chapter10SpeedTable
public import StructureCompetition.Physical45.FiveTables.Fast40Done

/-! Read column 15 of the verified inverse and evaluate all four
translated shape rows of the same physical chart. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section
namespace Fast40
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

theorem full_matrix : Jmod 2293 1008 1085 = Chapter10.FiveInverse.C40.A := by
 rw [exactJ]
 have h : J=Chapter10.FiveInverse.C40.A := by
  ext i j;fin_cases i
  · exact correct0 j
  · exact correct1 j
  · exact correct2 j
  · exact correct3 j
  · exact correct4 j
  · exact correct5 j
  · exact correct6 j
  · exact correct7 j
  · exact correct8 j
  · exact correct9 j
  · exact correct10 j
  · exact correct11 j
  · exact correct12 j
  · exact correct13 j
  · exact correct14 j
  · exact correct15 j
  · exact correct16 j
  · exact correct17 j
  · exact correct18 j
  · exact correct19 j
  · exact correct20 j
  · exact correct21 j
  · exact correct22 j
  · exact correct23 j
  · exact correct24 j
  · exact correct25 j
  · exact correct26 j
  · exact correct27 j
  · exact correct28 j
  · exact correct29 j
  · exact correct30 j
  · exact correct31 j
  · exact correct32 j
  · exact correct33 j
  · exact correct34 j
  · exact correct35 j
  · exact correct36 j
  · exact correct37 j
  · exact correct38 j
 exact h

theorem radial_test : pairTest 2293 1008 1085 (pairValues 0) := by
  refine certify_pair full_matrix Chapter10.FiveInverse.C40.inverse L2293M1008.tab R2293M1085.tab ?_ _ ?_
  · exact tableShape_eq _ _ _ 2293 1008 1085 _ (lit2293_1008_1085_ok 0)
      _ _ L2293M1008.exact_table R2293M1085.exact_table
  · decide +kernel

#print axioms radial_test
end Fast40
end
end StructureCompetition.Physical45.Radial.FiveReduction
