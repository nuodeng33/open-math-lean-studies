import KSFullSpineSource

namespace KSSpine
open KSRidge KSBlock KSLane KSAssembly
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ PairFibre FourFibre)
open KSPlane (admissible incoming outgoing ambient)
open KSSingle (move)
open KSRecode (switch)
open KSArrow (firstMixed lastMixed firstEdge lastEdge)
open KSLocal (Reflection)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
open KSPush (dual)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

variable (p j : Bool) (z : V)

theorem closing :
    (positive X).close p j z =
      (exiting (move 4 5 z) (KSPlane.pairing L (admissible 5) p) (pathC X p j)).comp
        (switch 4 5) :=
  congrArg (fun g => AddMonoidHom.comp g (switch 4 5))
    ((KSAssembly.direct X (move 4 5 z)).2.2 p j).2.2

theorem closingDual :
    (negative X).close p j z =
      (exiting (move 5 4 z) (dual (dual (ambient L (admissible 4) p))) (oppositeA X p j)).comp
        (switch 5 4) := by
  have h := (KSAssembly.opposite X (move 5 4 z)).1 p j
  unfold KSAssembly.last at h
  rw [Bool.not_not] at h
  exact congrArg (fun g => AddMonoidHom.comp g (switch 5 4)) h.2.2

theorem finish :
    ends 4 5 (positive X) p (KSPlane.pairing L (admissible 5) p)
      (pathC X p false) (pathC X p true) :=
  KSRidge.final _ _ _ _ _ _ _ ((KSAssembly.positiveAll X).2.2 p)
    (closing X p false) (closing X p true)

theorem finishDual :
    ends 5 4 (negative X) p (dual (dual (ambient L (admissible 4) p)))
      (oppositeA X p false) (oppositeA X p true) :=
  KSRidge.final _ _ _ _ _ _ _ ((KSAssembly.negativeAll X).1 p)
    (closingDual X p false) (closingDual X p true)

end
end KSSpine