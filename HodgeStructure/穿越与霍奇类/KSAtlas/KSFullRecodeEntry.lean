import KSFullRecodeTranspose

namespace KSRecode
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSAssembly (entry exit turnedB turnedC)
open KSBlock (emits receives)
open KSLane (out into)
open KSDeck (V)
open KSSeed (Period)
open KSSingle (move)
open KSArrow (slotAt)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)
  (s : Fin 6) (r p i : Bool) (z : V)

set_option maxHeartbeats 950000 in
theorem enter (h : slotAt s r = slotAt 4 i) :
    (switch s 4).comp (out (emits z r (entry X z s r p i))) =
      (out (emits (move s 4 z) i (entry X (move s 4 z) 4 i p i))).comp (summed s 4 Period) := by
  exact emitting s 4 r i z _ _ h (compatible s 4 r i z (KSSingle.entering L 4 p i) (X.enter p i))

set_option maxHeartbeats 950000 in
theorem enterDual (h : slotAt s r = slotAt 4 i) :
    (expanded s 4 Period).comp (into (receives z r (turnedB X z s r p i))) =
      (into (receives (move s 4 z) i (turnedB X (move s 4 z) 4 i p i))).comp (switch s 4) := by
  exact receiving s 4 r i z _ _ h
    (duals s 4 r i _ _ (compatible s 4 r i z (KSSingle.entering L 4 p i) (X.enter p i)))

end
end KSRecode