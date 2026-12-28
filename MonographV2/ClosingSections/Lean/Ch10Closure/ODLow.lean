import Ch10Closure.ODSeed

namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def litLow : List (List ℚ) := [[(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ)],[(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ)],[(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ)],[(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ)],[(0:ℚ),(0:ℚ),(1:ℚ)],[(0:ℚ),(1:ℚ)],[(1:ℚ)]]
theorem Low_eq : (odLow : List (List ℚ))=litLow := by decide +kernel
#print axioms Low_eq
end Ch10Closure.OneDirection
