module
public import StructureCompetition.Physical45.FiveTables.Fast46
public import StructureCompetition.Physical45.FiveTables.FiveInverse46
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast46
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
theorem correct8 : ∀ j:Fin 39,J 8 j=Chapter10.FiveInverse.C46.A 8 j := by
 unfold J
 rw [show address (slot 8)=3 by rfl]
 rw [show targetAt 8=0 by rfl]
 decide +kernel
theorem correct9 : ∀ j:Fin 39,J 9 j=Chapter10.FiveInverse.C46.A 9 j := by
 unfold J
 rw [show address (slot 9)=15 by rfl]
 rw [show targetAt 9=0 by rfl]
 decide +kernel
theorem correct10 : ∀ j:Fin 39,J 10 j=Chapter10.FiveInverse.C46.A 10 j := by
 unfold J
 rw [show address (slot 10)=27 by rfl]
 rw [show targetAt 10=0 by rfl]
 decide +kernel
theorem correct11 : ∀ j:Fin 39,J 11 j=Chapter10.FiveInverse.C46.A 11 j := by
 unfold J
 rw [show address (slot 11)=39 by rfl]
 rw [show targetAt 11=targetMod 3 by rfl,target_exact]
 decide +kernel
theorem correct12 : ∀ j:Fin 39,J 12 j=Chapter10.FiveInverse.C46.A 12 j := by
 unfold J
 rw [show address (slot 12)=4 by rfl]
 rw [show targetAt 12=0 by rfl]
 decide +kernel
theorem correct13 : ∀ j:Fin 39,J 13 j=Chapter10.FiveInverse.C46.A 13 j := by
 unfold J
 rw [show address (slot 13)=16 by rfl]
 rw [show targetAt 13=0 by rfl]
 decide +kernel
theorem correct14 : ∀ j:Fin 39,J 14 j=Chapter10.FiveInverse.C46.A 14 j := by
 unfold J
 rw [show address (slot 14)=28 by rfl]
 rw [show targetAt 14=0 by rfl]
 decide +kernel
theorem correct15 : ∀ j:Fin 39,J 15 j=Chapter10.FiveInverse.C46.A 15 j := by
 unfold J
 rw [show address (slot 15)=40 by rfl]
 rw [show targetAt 15=targetMod 4 by rfl,target_exact]
 decide +kernel
#print axioms correct8
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast46
