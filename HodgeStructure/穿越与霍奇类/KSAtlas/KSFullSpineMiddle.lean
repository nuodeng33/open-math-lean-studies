import KSFullSpineCrossing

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

variable (i j : Bool)

theorem center :
    let k := Reflection.which i j
    joins 4 5 (positive X) k false i j (KSPlane.between L (admissible k) i j)
      (pathB X i j false) (pathB X i j true) := by
  intro k
  exact KSRidge.middle 4 5 (positive X) k false i j _ _ _
    (locations i j).1 (locations i j).2 ((KSAssembly.positiveAll X).2.1 i j)
    (diagonal X i j false) (diagonal X i j true)

theorem centerDual :
    let k := Reflection.which i j
    joins 5 4 (negative X) k true j i
      ((dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i)))
      (oppositeB X i j false) (oppositeB X i j true) := by
  intro k
  exact KSRidge.middle 5 4 (negative X) k true j i _ _ _
    (locations i j).2 (locations i j).1 ((KSAssembly.negativeAll X).2.1 i j)
    (diagonalDual X i j false) (diagonalDual X i j true)

end
end KSSpine