module
public import TiedBig.Words
import TiedBig.Bridge
import NW041.Final

namespace MultiplicationBudget.BReflection.TiedBig
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem origin041 : prior041 = MultiplicationBudget.BReflection.TransferWide.System041.orig := rfl

public theorem unit041 : (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ rawIdeal 31 9 512 rows041 := by
  apply from041
  rw [origin041]
  exact MultiplicationBudget.BReflection.TransferWide.System041.sys041_reflection_balanced_complete_pdb00_unit_ideal

#print axioms unit041
end MultiplicationBudget.BReflection.TiedBig
