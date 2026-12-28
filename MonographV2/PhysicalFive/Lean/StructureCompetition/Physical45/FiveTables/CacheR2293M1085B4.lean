module
public import StructureCompetition.Physical45.FiveTables.CacheR2293M1085
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.R2293M1085
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
local instance decEqDualBlock4 : DecidableEq Dual := inferInstanceAs (DecidableEq (K × K))
theorem at32 : ∀ j:Fin 39, actual j 32 = tab j 32 := by decide +kernel
theorem at33 : ∀ j:Fin 39, actual j 33 = tab j 33 := by decide +kernel
theorem at34 : ∀ j:Fin 39, actual j 34 = tab j 34 := by decide +kernel
theorem at35 : ∀ j:Fin 39, actual j 35 = tab j 35 := by decide +kernel
theorem at36 : ∀ j:Fin 39, actual j 36 = tab j 36 := by decide +kernel
theorem at37 : ∀ j:Fin 39, actual j 37 = tab j 37 := by decide +kernel
theorem at38 : ∀ j:Fin 39, actual j 38 = tab j 38 := by decide +kernel
theorem at39 : ∀ j:Fin 39, actual j 39 = tab j 39 := by decide +kernel
#print axioms at32
end
end StructureCompetition.Physical45.Radial.FiveReduction.R2293M1085
