module
public import StructureCompetition.Physical45.FiveAssembleGate
public import StructureCompetition.Physical45.FiveTables.Fast0Done
public import StructureCompetition.Physical45.FiveTables.Fast1Done
public import StructureCompetition.Physical45.FiveTables.Fast2Done
public import StructureCompetition.Physical45.FiveTables.Fast3Done
public import StructureCompetition.Physical45.FiveTables.Fast4Done
public import StructureCompetition.Physical45.FiveTables.Fast5Done
public import StructureCompetition.Physical45.FiveTables.Fast6Done
public import StructureCompetition.Physical45.FiveTables.Fast7Done
public import StructureCompetition.Physical45.FiveTables.Fast8Done
public import StructureCompetition.Physical45.FiveTables.Fast9Done
public import StructureCompetition.Physical45.FiveTables.Fast10Done
public import StructureCompetition.Physical45.FiveTables.Fast11Done
public import StructureCompetition.Physical45.FiveTables.Fast12Done
public import StructureCompetition.Physical45.FiveTables.Fast13Done
public import StructureCompetition.Physical45.FiveTables.Fast14Done
public import StructureCompetition.Physical45.FiveTables.Fast15Done
public import StructureCompetition.Physical45.FiveTables.Fast16Done
public import StructureCompetition.Physical45.FiveTables.Fast17Done
public import StructureCompetition.Physical45.FiveTables.Fast18Done
public import StructureCompetition.Physical45.FiveTables.Fast19Done
public import StructureCompetition.Physical45.FiveTables.Fast20Done
public import StructureCompetition.Physical45.FiveTables.Fast21Done
public import StructureCompetition.Physical45.FiveTables.Fast22Done
public import StructureCompetition.Physical45.FiveTables.Fast23Done
public import StructureCompetition.Physical45.FiveTables.Fast24Done
public import StructureCompetition.Physical45.FiveTables.Fast25Done
public import StructureCompetition.Physical45.FiveTables.Fast26Done
public import StructureCompetition.Physical45.FiveTables.Fast27Done
public import StructureCompetition.Physical45.FiveTables.Fast28Done
public import StructureCompetition.Physical45.FiveTables.Fast29Done
public import StructureCompetition.Physical45.FiveTables.Fast30Done
public import StructureCompetition.Physical45.FiveTables.Fast31Done
public import StructureCompetition.Physical45.FiveTables.Fast32Done
public import StructureCompetition.Physical45.FiveTables.Fast33Done
public import StructureCompetition.Physical45.FiveTables.Fast34Done
public import StructureCompetition.Physical45.FiveTables.Fast35Done
public import StructureCompetition.Physical45.FiveTables.Fast36Done
public import StructureCompetition.Physical45.FiveTables.Fast37Done
public import StructureCompetition.Physical45.FiveTables.Fast38Done
public import StructureCompetition.Physical45.FiveTables.Fast39Done
public import StructureCompetition.Physical45.FiveTables.Fast40Done
public import StructureCompetition.Physical45.FiveTables.Fast41Done
public import StructureCompetition.Physical45.FiveTables.Fast42Done
public import StructureCompetition.Physical45.FiveTables.Fast43Done
public import StructureCompetition.Physical45.FiveTables.Fast44Done
public import StructureCompetition.Physical45.FiveTables.Fast45Done
public import StructureCompetition.Physical45.FiveTables.Fast46Done
public import StructureCompetition.Physical45.FiveTables.Fast47Done
public import StructureCompetition.Physical45.FiveTables.Fast48Done
public import StructureCompetition.Physical45.FiveTables.Fast49Done
public import StructureCompetition.Physical45.FiveTables.Fast50Done
public import StructureCompetition.Physical45.FiveTables.Fast51Done
public import StructureCompetition.Physical45.FiveTables.Fast52Done
public import StructureCompetition.Physical45.FiveTables.Fast53Done
public import StructureCompetition.Physical45.FiveTables.Fast54Done
public import StructureCompetition.Physical45.FiveTables.Fast55Done
public import StructureCompetition.Physical45.FiveTables.Fast56Done
public import StructureCompetition.Physical45.FiveTables.Fast57Done
public import StructureCompetition.Physical45.FiveTables.Fast58Done
public import StructureCompetition.Physical45.FiveTables.Fast59Done
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open StructureCompetition.Marks45 StructureCompetition.Transition45
noncomputable section
theorem verified_finite_gate : FiniteGate := assemble_finite
 Fast0.complete
 Fast1.complete
 Fast2.complete
 Fast3.complete
 Fast4.complete
 Fast5.complete
 Fast6.complete
 Fast7.complete
 Fast8.complete
 Fast9.complete
 Fast10.complete
 Fast11.complete
 Fast12.complete
 Fast13.complete
 Fast14.complete
 Fast15.complete
 Fast16.complete
 Fast17.complete
 Fast18.complete
 Fast19.complete
 Fast20.complete
 Fast21.complete
 Fast22.complete
 Fast23.complete
 Fast24.complete
 Fast25.complete
 Fast26.complete
 Fast27.complete
 Fast28.complete
 Fast29.complete
 Fast30.complete
 Fast31.complete
 Fast32.complete
 Fast33.complete
 Fast34.complete
 Fast35.complete
 Fast36.complete
 Fast37.complete
 Fast38.complete
 Fast39.complete
 Fast40.complete
 Fast41.complete
 Fast42.complete
 Fast43.complete
 Fast44.complete
 Fast45.complete
 Fast46.complete
 Fast47.complete
 Fast48.complete
 Fast49.complete
 Fast50.complete
 Fast51.complete
 Fast52.complete
 Fast53.complete
 Fast54.complete
 Fast55.complete
 Fast56.complete
 Fast57.complete
 Fast58.complete
 Fast59.complete

theorem five_real_ten_analytic (v:Cubic) : Nat.card StrictPhysicalFiber=10 ∧ ∀ z : StrictPhysicalFiber, ∃ s : ℝ→Normal, AnalyticAt ℝ s 0 ∧ Branch (system v) (nil fiveTarget) 0 (unchart z.1) s := all_ten_branches_of_finite verified_finite_gate v
#print axioms five_real_ten_analytic
end
end StructureCompetition.Physical45.Radial.FiveReduction
