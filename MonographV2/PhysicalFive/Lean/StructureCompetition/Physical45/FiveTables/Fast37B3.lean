module
public import StructureCompetition.Physical45.FiveTables.Fast37
public import StructureCompetition.Physical45.FiveTables.FiveInverse37
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast37
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
theorem correct24 : ∀ j:Fin 39,J 24 j=Chapter10.FiveInverse.C37.A 24 j := by
 unfold J
 rw [show address (slot 24)=7 by rfl]
 rw [show targetAt 24=0 by rfl]
 decide +kernel
theorem correct25 : ∀ j:Fin 39,J 25 j=Chapter10.FiveInverse.C37.A 25 j := by
 unfold J
 rw [show address (slot 25)=19 by rfl]
 rw [show targetAt 25=0 by rfl]
 decide +kernel
theorem correct26 : ∀ j:Fin 39,J 26 j=Chapter10.FiveInverse.C37.A 26 j := by
 unfold J
 rw [show address (slot 26)=31 by rfl]
 rw [show targetAt 26=0 by rfl]
 decide +kernel
theorem correct27 : ∀ j:Fin 39,J 27 j=Chapter10.FiveInverse.C37.A 27 j := by
 unfold J
 rw [show address (slot 27)=43 by rfl]
 rw [show targetAt 27=targetMod 7 by rfl,target_exact]
 decide +kernel
theorem correct28 : ∀ j:Fin 39,J 28 j=Chapter10.FiveInverse.C37.A 28 j := by
 unfold J
 rw [show address (slot 28)=8 by rfl]
 rw [show targetAt 28=0 by rfl]
 decide +kernel
theorem correct29 : ∀ j:Fin 39,J 29 j=Chapter10.FiveInverse.C37.A 29 j := by
 unfold J
 rw [show address (slot 29)=20 by rfl]
 rw [show targetAt 29=0 by rfl]
 decide +kernel
theorem correct30 : ∀ j:Fin 39,J 30 j=Chapter10.FiveInverse.C37.A 30 j := by
 unfold J
 rw [show address (slot 30)=32 by rfl]
 rw [show targetAt 30=0 by rfl]
 decide +kernel
theorem correct31 : ∀ j:Fin 39,J 31 j=Chapter10.FiveInverse.C37.A 31 j := by
 unfold J
 rw [show address (slot 31)=44 by rfl]
 rw [show targetAt 31=targetMod 8 by rfl,target_exact]
 decide +kernel
#print axioms correct24
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast37
