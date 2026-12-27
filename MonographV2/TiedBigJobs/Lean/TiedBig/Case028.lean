module
public import TiedBig.Words
import TiedBig.Bridge
import NW028.Final

namespace MultiplicationBudget.BReflection.TiedBig
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem origin028 : prior028 = MultiplicationBudget.BReflection.TransferWide.System028.orig := rfl

public theorem unit028 : (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ rawIdeal 31 9 512 rows028 := by
  apply from028
  rw [origin028]
  exact MultiplicationBudget.BReflection.TransferWide.System028.sys028_reflection_balanced_complete_nab00_unit_ideal

#print axioms unit028
end MultiplicationBudget.BReflection.TiedBig
