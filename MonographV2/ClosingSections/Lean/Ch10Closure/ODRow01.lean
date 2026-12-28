import Ch10Closure.ODY

namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def brow01 : List ℚ := [(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),((1:ℚ)/4)]
 theorem row01_ok : |∑ j:Fin 43, (brow01.getD j.val 0)*(litY.getD j.val 0)| < (1:ℚ)/2^180 := by decide +kernel
#print axioms row01_ok
end Ch10Closure.OneDirection
