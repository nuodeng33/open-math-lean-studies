module
public import StructureCompetition.Physical45.FiveTables.CacheL151M2022
public import StructureCompetition.Physical45.FiveTables.CacheR151M1008
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast12
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
def J (i j:Fin 39) : K := (fromSides ![151,922,1460,531,2740,1762,402,299,2916,2912,3] 2022 1008 (targetAt i) (colInput j) (L151M2022.tab j) (R151M1008.tab j) (address (slot i))).snd
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast12
