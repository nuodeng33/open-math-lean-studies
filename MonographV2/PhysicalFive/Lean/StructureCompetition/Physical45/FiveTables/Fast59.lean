module
public import StructureCompetition.Physical45.FiveTables.CacheL2293M2399
public import StructureCompetition.Physical45.FiveTables.CacheR2293M2022
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast59
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
def J (i j:Fin 39) : K := (fromSides ![2293,208,1829,2494,141,574,402,299,2916,2912,3] 2399 2022 (targetAt i) (colInput j) (L2293M2399.tab j) (R2293M2022.tab j) (address (slot i))).snd
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast59
