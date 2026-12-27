module
public import TiedBig.Words
import TiedBig.Bridge
import CF003.Final

namespace MultiplicationBudget.BReflection.TiedBig
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem origin003 : prior003 = MultiplicationBudget.BReflection.System003.orig := rfl

public theorem unit003 : (1 : MvPolynomial (Fin 10) (ZMod 31)) ∈ rawIdeal 31 10 512 rows003 := by
  apply from003
  rw [origin003]
  exact MultiplicationBudget.BReflection.System003.sys003_reflection_balanced_complete_au00r_unit_ideal

#print axioms unit003
end MultiplicationBudget.BReflection.TiedBig
