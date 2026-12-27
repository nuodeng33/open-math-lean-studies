module
public import TiedBig.Words
import TiedBig.Bridge
import NW020.Final

namespace MultiplicationBudget.BReflection.TiedBig
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem origin020 : prior020 = MultiplicationBudget.BReflection.TransferWide.System020.orig := rfl

public theorem unit020 : (1 : MvPolynomial (Fin 9) (ZMod 31)) ∈ rawIdeal 31 9 512 rows020 := by
  apply from020
  rw [origin020]
  exact MultiplicationBudget.BReflection.TransferWide.System020.sys020_reflection_balanced_complete_mb00_unit_ideal

#print axioms unit020
end MultiplicationBudget.BReflection.TiedBig
