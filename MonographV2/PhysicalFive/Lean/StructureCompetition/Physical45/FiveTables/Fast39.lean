module
public import StructureCompetition.Physical45.FiveTables.CacheL473M2399
public import StructureCompetition.Physical45.FiveTables.CacheR473M2022
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast39
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
def J (i j:Fin 39) : K := (fromSides ![473,1787,2545,2809,36,581,402,299,2916,2912,3] 2399 2022 (targetAt i) (colInput j) (L473M2399.tab j) (R473M2022.tab j) (address (slot i))).snd
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast39
