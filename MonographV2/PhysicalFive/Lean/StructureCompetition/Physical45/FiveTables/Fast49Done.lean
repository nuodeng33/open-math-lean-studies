module
public import StructureCompetition.Physical45.FiveTables.Fast49Exact
public import StructureCompetition.Physical45.FiveTables.Fast49B0
public import StructureCompetition.Physical45.FiveTables.Fast49B1
public import StructureCompetition.Physical45.FiveTables.Fast49B2
public import StructureCompetition.Physical45.FiveTables.Fast49B3
public import StructureCompetition.Physical45.FiveTables.Fast49B4
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast49
noncomputable section
theorem complete : (Jmod 2293 1549 1085).det≠0 := by
 rw [exactJ]
 have h : J=Chapter10.FiveInverse.C49.A := by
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
 rw [h];exact Chapter10.FiveInverse.C49.fullrank
#print axioms complete
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast49
