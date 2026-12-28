import Ch10Closure.ODSeed

namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def litL : List ℚ := [(0:ℚ),((34211546138040784000983911646110626253899963904034819170073555575825365854977855413:ℚ)/121416805764108066932466369176469931665150427440758720078238275608681517825325531136),((-1:ℚ)/2),(0:ℚ),(1:ℚ)]
theorem L_eq : odL center (1/2)=litL := by decide +kernel
#print axioms L_eq
end Ch10Closure.OneDirection
