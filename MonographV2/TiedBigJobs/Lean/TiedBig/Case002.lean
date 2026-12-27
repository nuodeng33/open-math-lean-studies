module
public import TiedBig.Words
import TiedBig.Bridge
import CF002.Final

namespace MultiplicationBudget.BReflection.TiedBig
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem origin002 : prior002 = MultiplicationBudget.BReflection.System002.orig := rfl

public theorem unit002 : (1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ rawIdeal 31 10 512 rows002 := by
  apply from002
  rw [origin002]
  exact MultiplicationBudget.BReflection.System002.sys002_reflection_balanced_complete_au00g_unit_ideal

#print axioms unit002
end MultiplicationBudget.BReflection.TiedBig
