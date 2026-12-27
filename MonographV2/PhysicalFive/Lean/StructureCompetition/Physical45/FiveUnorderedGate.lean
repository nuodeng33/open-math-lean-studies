module
public import StructureCompetition.Physical45.FiveAssembleGate
public import StructureCompetition.Physical45.FiveSwap
public import StructureCompetition.Physical45.FiveTables.Fast0Done
public import StructureCompetition.Physical45.FiveTables.Fast1Done
public import StructureCompetition.Physical45.FiveTables.Fast2Done
public import StructureCompetition.Physical45.FiveTables.Fast3Done
public import StructureCompetition.Physical45.FiveTables.Fast5Done
public import StructureCompetition.Physical45.FiveTables.Fast6Done
public import StructureCompetition.Physical45.FiveTables.Fast7Done
public import StructureCompetition.Physical45.FiveTables.Fast10Done
public import StructureCompetition.Physical45.FiveTables.Fast11Done
public import StructureCompetition.Physical45.FiveTables.Fast15Done
public import StructureCompetition.Physical45.FiveTables.Fast20Done
public import StructureCompetition.Physical45.FiveTables.Fast21Done
public import StructureCompetition.Physical45.FiveTables.Fast22Done
public import StructureCompetition.Physical45.FiveTables.Fast23Done
public import StructureCompetition.Physical45.FiveTables.Fast25Done
public import StructureCompetition.Physical45.FiveTables.Fast26Done
public import StructureCompetition.Physical45.FiveTables.Fast27Done
public import StructureCompetition.Physical45.FiveTables.Fast30Done
public import StructureCompetition.Physical45.FiveTables.Fast31Done
public import StructureCompetition.Physical45.FiveTables.Fast35Done
public import StructureCompetition.Physical45.FiveTables.Fast40Done
public import StructureCompetition.Physical45.FiveTables.Fast41Done
public import StructureCompetition.Physical45.FiveTables.Fast42Done
public import StructureCompetition.Physical45.FiveTables.Fast43Done
public import StructureCompetition.Physical45.FiveTables.Fast45Done
public import StructureCompetition.Physical45.FiveTables.Fast46Done
public import StructureCompetition.Physical45.FiveTables.Fast47Done
public import StructureCompetition.Physical45.FiveTables.Fast50Done
public import StructureCompetition.Physical45.FiveTables.Fast51Done
public import StructureCompetition.Physical45.FiveTables.Fast55Done
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section
theorem unordered_finite_gate : FiniteGate := assemble_finite
 Fast0.complete
 Fast1.complete
 Fast2.complete
 Fast3.complete
 (rank_of_swapped Fast0.complete)
 Fast5.complete
 Fast6.complete
 Fast7.complete
 (rank_of_swapped Fast1.complete)
 (rank_of_swapped Fast5.complete)
 Fast10.complete
 Fast11.complete
 (rank_of_swapped Fast2.complete)
 (rank_of_swapped Fast6.complete)
 (rank_of_swapped Fast10.complete)
 Fast15.complete
 (rank_of_swapped Fast3.complete)
 (rank_of_swapped Fast7.complete)
 (rank_of_swapped Fast11.complete)
 (rank_of_swapped Fast15.complete)
 Fast20.complete
 Fast21.complete
 Fast22.complete
 Fast23.complete
 (rank_of_swapped Fast20.complete)
 Fast25.complete
 Fast26.complete
 Fast27.complete
 (rank_of_swapped Fast21.complete)
 (rank_of_swapped Fast25.complete)
 Fast30.complete
 Fast31.complete
 (rank_of_swapped Fast22.complete)
 (rank_of_swapped Fast26.complete)
 (rank_of_swapped Fast30.complete)
 Fast35.complete
 (rank_of_swapped Fast23.complete)
 (rank_of_swapped Fast27.complete)
 (rank_of_swapped Fast31.complete)
 (rank_of_swapped Fast35.complete)
 Fast40.complete
 Fast41.complete
 Fast42.complete
 Fast43.complete
 (rank_of_swapped Fast40.complete)
 Fast45.complete
 Fast46.complete
 Fast47.complete
 (rank_of_swapped Fast41.complete)
 (rank_of_swapped Fast45.complete)
 Fast50.complete
 Fast51.complete
 (rank_of_swapped Fast42.complete)
 (rank_of_swapped Fast46.complete)
 (rank_of_swapped Fast50.complete)
 Fast55.complete
 (rank_of_swapped Fast43.complete)
 (rank_of_swapped Fast47.complete)
 (rank_of_swapped Fast51.complete)
 (rank_of_swapped Fast55.complete)
theorem five_real_ten_without_duplicates (v:Cubic):Nat.card StrictPhysicalFiber=10 ∧ ∀ z : StrictPhysicalFiber, ∃ s : ℝ→Normal, AnalyticAt ℝ s 0 ∧ Branch (system v) (nil fiveTarget) 0 (unchart z.1) s := all_ten_branches_of_finite unordered_finite_gate v
#print axioms five_real_ten_without_duplicates
end
end StructureCompetition.Physical45.Radial.FiveReduction
