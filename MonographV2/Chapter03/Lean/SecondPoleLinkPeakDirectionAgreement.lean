import SecondPoleLinkPeakDirectionArchive

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

/-- Compare all 834 nonzero terms after reduction modulo 31, including the
two switched even slots and all four re-ordered odd slots. -/
theorem checked (i : Fin 11) : test i=true := by
  fin_cases i <;> decide +kernel

#print axioms checked

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
