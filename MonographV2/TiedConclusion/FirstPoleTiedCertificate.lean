import FirstPoleTiedFinalReduction
import NW019T.Final
import TiedBig.All

/-! Exclusion of the tied leading point in residue characteristic 31.

The eleven original equations enter via the equality of the two lists of
generators. The five other ideals enter through the archived unit proofs.
No ideal-membership hypothesis remains in the point exclusion.
-/
namespace MultiplicationBudget.BReflection.Balanced

open GeometricMass.Peak
set_option maxRecDepth 65000
set_option maxHeartbeats 16000000

theorem main_actual : Central.mainInput := by
  have h := TransferWide.System019.sys019_reflection_balanced_complete_main_unit_ideal
  rw [TransferWide.System019.ReviewCut.inputs_equal] at h
  exact h

theorem no_tied : ¬At31 tiedPoint :=
  no_tied_of_units TiedBig.allUnits main_actual

#print axioms main_actual
#print axioms no_tied

end MultiplicationBudget.BReflection.Balanced
