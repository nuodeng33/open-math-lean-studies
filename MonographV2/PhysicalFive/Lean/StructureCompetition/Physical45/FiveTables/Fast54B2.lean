module
public import StructureCompetition.Physical45.FiveTables.Fast54
public import StructureCompetition.Physical45.FiveTables.FiveInverse54
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast54
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
theorem correct16 : ∀ j:Fin 39,J 16 j=Chapter10.FiveInverse.C54.A 16 j := by
 unfold J
 rw [show address (slot 16)=5 by rfl]
 rw [show targetAt 16=0 by rfl]
 decide +kernel
theorem correct17 : ∀ j:Fin 39,J 17 j=Chapter10.FiveInverse.C54.A 17 j := by
 unfold J
 rw [show address (slot 17)=17 by rfl]
 rw [show targetAt 17=0 by rfl]
 decide +kernel
theorem correct18 : ∀ j:Fin 39,J 18 j=Chapter10.FiveInverse.C54.A 18 j := by
 unfold J
 rw [show address (slot 18)=29 by rfl]
 rw [show targetAt 18=0 by rfl]
 decide +kernel
theorem correct19 : ∀ j:Fin 39,J 19 j=Chapter10.FiveInverse.C54.A 19 j := by
 unfold J
 rw [show address (slot 19)=41 by rfl]
 rw [show targetAt 19=targetMod 5 by rfl,target_exact]
 decide +kernel
theorem correct20 : ∀ j:Fin 39,J 20 j=Chapter10.FiveInverse.C54.A 20 j := by
 unfold J
 rw [show address (slot 20)=6 by rfl]
 rw [show targetAt 20=0 by rfl]
 decide +kernel
theorem correct21 : ∀ j:Fin 39,J 21 j=Chapter10.FiveInverse.C54.A 21 j := by
 unfold J
 rw [show address (slot 21)=18 by rfl]
 rw [show targetAt 21=0 by rfl]
 decide +kernel
theorem correct22 : ∀ j:Fin 39,J 22 j=Chapter10.FiveInverse.C54.A 22 j := by
 unfold J
 rw [show address (slot 22)=30 by rfl]
 rw [show targetAt 22=0 by rfl]
 decide +kernel
theorem correct23 : ∀ j:Fin 39,J 23 j=Chapter10.FiveInverse.C54.A 23 j := by
 unfold J
 rw [show address (slot 23)=42 by rfl]
 rw [show targetAt 23=targetMod 6 by rfl,target_exact]
 decide +kernel
#print axioms correct16
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast54
