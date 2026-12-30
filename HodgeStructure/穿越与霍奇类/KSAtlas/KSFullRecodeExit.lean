import KSFullRecodeEntry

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
theorem leave (h : slotAt s r = slotAt 5 i) :
    (expanded s 5 Period).comp (into (receives z r (exit X z s r p i))) =
      (into (receives (move s 5 z) i (exit X (move s 5 z) 5 i p i))).comp (switch s 5) := by
  exact receiving s 5 r i z _ _ h (compatible s 5 r i z (KSSingle.leaving L 5 p i) (X.leave p i))

set_option maxHeartbeats 950000 in
theorem leaveDual (h : slotAt s r = slotAt 5 i) :
    (switch s 5).comp (out (emits z r (turnedC X z s r p i))) =
      (out (emits (move s 5 z) i (turnedC X (move s 5 z) 5 i p i))).comp (summed s 5 Period) := by
  exact emitting s 5 r i z _ _ h
    (duals s 5 r i _ _ (compatible s 5 r i z (KSSingle.leaving L 5 p i) (X.leave p i)))

end
end KSRecode