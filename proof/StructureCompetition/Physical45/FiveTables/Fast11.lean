module
public import StructureCompetition.Physical45.FiveTables.CacheL151M1549
public import StructureCompetition.Physical45.FiveTables.CacheR151M2399
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast11
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000
def J (i j:Fin 39) : K := (fromSides ![151,922,1460,531,2740,1762,402,299,2916,2912,3] 1549 2399 (targetAt i) (colInput j) (L151M1549.tab j) (R151M2399.tab j) (address (slot i))).snd
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast11
