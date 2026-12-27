import ActualFiniteUnique
import PencilActualMap
namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option linter.style.haveILetI false
def actualUnscaledFinite (c:Level) (f:Fin 31→PolySource) (hs:Function.Injective (familySpecial f))
    (q:PencilPrimes f hs) : Prop :=
  letI := pencilBaseAlgebra f (polySub_injective f hs)
  letI := q.property.1
  ∀ j:Fin 31,∃ a:Localization.AtPrime q.val,primeToField q.val a=scale c trueParam trueNormalized j

end
end MultiplicationBudget.BReflection.Semilinear
