module
public import StructureCompetition.Physical45.FiveTables.CacheL2293M2022
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.L2293M2022
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
local instance decEqDualBlock1 : DecidableEq Dual := inferInstanceAs (DecidableEq (K × K))
theorem at8 : ∀ j:Fin 39, actual j 8 = tab j 8 := by decide +kernel
theorem at9 : ∀ j:Fin 39, actual j 9 = tab j 9 := by decide +kernel
theorem at10 : ∀ j:Fin 39, actual j 10 = tab j 10 := by decide +kernel
theorem at11 : ∀ j:Fin 39, actual j 11 = tab j 11 := by decide +kernel
theorem at12 : ∀ j:Fin 39, actual j 12 = tab j 12 := by decide +kernel
theorem at13 : ∀ j:Fin 39, actual j 13 = tab j 13 := by decide +kernel
theorem at14 : ∀ j:Fin 39, actual j 14 = tab j 14 := by decide +kernel
theorem at15 : ∀ j:Fin 39, actual j 15 = tab j 15 := by decide +kernel
#print axioms at8
end
end StructureCompetition.Physical45.Radial.FiveReduction.L2293M2022
