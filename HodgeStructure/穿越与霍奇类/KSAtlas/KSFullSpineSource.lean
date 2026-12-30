import KSFullSpineMaps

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

variable (p i : Bool) (z : V)

theorem opening :
    (positive X).start p i z =
      entering z (ambient L (admissible 4) p) (pathA X p i) := by
  have h := (KSAssembly.direct X z).1 p i
  unfold KSAssembly.first at h
  rw [Bool.not_not] at h
  exact h.2.2

theorem openingDual :
    (negative X).start p i z =
      entering z (dual (ambient L (admissible 5) p)) (oppositeC X p i) := by
  have h := (KSAssembly.opposite X z).2.2 p i
  unfold KSAssembly.first at h
  rw [Bool.not_not] at h
  exact h.2.2

theorem start :
    begins 4 (positive X) p (ambient L (admissible 4) p)
      (pathA X p false) (pathA X p true) :=
  KSRidge.first _ _ _ _ _ _ ((KSAssembly.positiveAll X).1 p)
    (opening X p false) (opening X p true)

theorem startDual :
    begins 5 (negative X) p (dual (ambient L (admissible 5) p))
      (oppositeC X p false) (oppositeC X p true) :=
  KSRidge.first _ _ _ _ _ _ ((KSAssembly.negativeAll X).2.2 p)
    (openingDual X p false) (openingDual X p true)

end
end KSSpine