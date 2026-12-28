module

public import SignBudget.Stretch
public import SignCompetition.Circuit
public import SignCompetition.Gaps
public import SignCompetition.Zero
public import SignCompetition.Bridge
public import SevenSectionFinal
public import Chapter10PrintedBoxes

@[expose] public section

#print axioms SignBudget.Stretch.expand_fits
#print axioms SignCompetition.program_feasible
#print axioms SignCompetition.compile
#print axioms SignCompetition.freeze
#print axioms SignCompetition.worst_gap
#print axioms SignCompetition.minimax
#print axioms SignCompetition.original_minimax
#print axioms SignCompetition.full_interval
#print axioms SignCompetition.Zero.error
#print axioms SignCompetition.Zero.fixed_excess
#print axioms SignCompetition.Four.robust_tracks
#print axioms SignCompetition.Four.robust_all_gaps
#print axioms StructureCompetition.SevenMarks.Data.full_bounds
#print axioms Chapter10.WeakJacobian.Paper.SquareChart.all_regular_pairs
#print axioms StructureCompetition.Physical45.frame_injective
#print axioms StructureCompetition.Physical45.Radial.FiveReduction.printed_boxes
