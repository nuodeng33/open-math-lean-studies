module
public import StructureCompetition.Physical45.FiveTables.Fast43
public import StructureCompetition.Physical45.FiveTables.FiveInverse43
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast43
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
theorem correct32 : ∀ j:Fin 39,J 32 j=Chapter10.FiveInverse.C43.A 32 j := by
 unfold J
 rw [show address (slot 32)=9 by rfl]
 rw [show targetAt 32=0 by rfl]
 decide +kernel
theorem correct33 : ∀ j:Fin 39,J 33 j=Chapter10.FiveInverse.C43.A 33 j := by
 unfold J
 rw [show address (slot 33)=21 by rfl]
 rw [show targetAt 33=0 by rfl]
 decide +kernel
theorem correct34 : ∀ j:Fin 39,J 34 j=Chapter10.FiveInverse.C43.A 34 j := by
 unfold J
 rw [show address (slot 34)=33 by rfl]
 rw [show targetAt 34=0 by rfl]
 decide +kernel
theorem correct35 : ∀ j:Fin 39,J 35 j=Chapter10.FiveInverse.C43.A 35 j := by
 unfold J
 rw [show address (slot 35)=45 by rfl]
 rw [show targetAt 35=targetMod 9 by rfl,target_exact]
 decide +kernel
theorem correct36 : ∀ j:Fin 39,J 36 j=Chapter10.FiveInverse.C43.A 36 j := by
 unfold J
 rw [show address (slot 36)=10 by rfl]
 rw [show targetAt 36=0 by rfl]
 decide +kernel
theorem correct37 : ∀ j:Fin 39,J 37 j=Chapter10.FiveInverse.C43.A 37 j := by
 unfold J
 rw [show address (slot 37)=22 by rfl]
 rw [show targetAt 37=0 by rfl]
 decide +kernel
theorem correct38 : ∀ j:Fin 39,J 38 j=Chapter10.FiveInverse.C43.A 38 j := by
 unfold J
 rw [show address (slot 38)=34 by rfl]
 rw [show targetAt 38=0 by rfl]
 decide +kernel
#print axioms correct32
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast43
