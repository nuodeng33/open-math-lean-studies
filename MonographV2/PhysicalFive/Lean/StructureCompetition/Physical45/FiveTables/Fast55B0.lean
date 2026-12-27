module
public import StructureCompetition.Physical45.FiveTables.Fast55
public import StructureCompetition.Physical45.FiveTables.FiveInverse55
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast55
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
theorem correct0 : ∀ j:Fin 39,J 0 j=Chapter10.FiveInverse.C55.A 0 j := by
 unfold J
 rw [show address (slot 0)=36 by rfl]
 rw [show targetAt 0=targetMod 0 by rfl,target_exact]
 decide +kernel
theorem correct1 : ∀ j:Fin 39,J 1 j=Chapter10.FiveInverse.C55.A 1 j := by
 unfold J
 rw [show address (slot 1)=13 by rfl]
 rw [show targetAt 1=0 by rfl]
 decide +kernel
theorem correct2 : ∀ j:Fin 39,J 2 j=Chapter10.FiveInverse.C55.A 2 j := by
 unfold J
 rw [show address (slot 2)=25 by rfl]
 rw [show targetAt 2=0 by rfl]
 decide +kernel
theorem correct3 : ∀ j:Fin 39,J 3 j=Chapter10.FiveInverse.C55.A 3 j := by
 unfold J
 rw [show address (slot 3)=37 by rfl]
 rw [show targetAt 3=targetMod 1 by rfl,target_exact]
 decide +kernel
theorem correct4 : ∀ j:Fin 39,J 4 j=Chapter10.FiveInverse.C55.A 4 j := by
 unfold J
 rw [show address (slot 4)=2 by rfl]
 rw [show targetAt 4=0 by rfl]
 decide +kernel
theorem correct5 : ∀ j:Fin 39,J 5 j=Chapter10.FiveInverse.C55.A 5 j := by
 unfold J
 rw [show address (slot 5)=14 by rfl]
 rw [show targetAt 5=0 by rfl]
 decide +kernel
theorem correct6 : ∀ j:Fin 39,J 6 j=Chapter10.FiveInverse.C55.A 6 j := by
 unfold J
 rw [show address (slot 6)=26 by rfl]
 rw [show targetAt 6=0 by rfl]
 decide +kernel
theorem correct7 : ∀ j:Fin 39,J 7 j=Chapter10.FiveInverse.C55.A 7 j := by
 unfold J
 rw [show address (slot 7)=38 by rfl]
 rw [show targetAt 7=targetMod 2 by rfl,target_exact]
 decide +kernel
#print axioms correct0
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast55
