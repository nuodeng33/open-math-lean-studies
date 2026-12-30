import KSFullSpineMiddle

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

def forward :=
  Diagram.maps 4 5 (positive X) ∧
  (∀ p, begins 4 (positive X) p (ambient L (admissible 4) p)
    (pathA X p false) (pathA X p true)) ∧
  (∀ i j, let k := Reflection.which i j
    joins 4 5 (positive X) k false i j (KSPlane.between L (admissible k) i j)
      (pathB X i j false) (pathB X i j true)) ∧
  (∀ p, ends 4 5 (positive X) p (KSPlane.pairing L (admissible 5) p)
    (pathC X p false) (pathC X p true))

def backward :=
  Diagram.maps 5 4 (negative X) ∧
  (∀ p, begins 5 (negative X) p (dual (ambient L (admissible 5) p))
    (oppositeC X p false) (oppositeC X p true)) ∧
  (∀ i j, let k := Reflection.which i j
    joins 5 4 (negative X) k true j i
      ((dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i)))
      (oppositeB X i j false) (oppositeB X i j true)) ∧
  (∀ p, ends 5 4 (negative X) p (dual (dual (ambient L (admissible 4) p)))
    (oppositeA X p false) (oppositeA X p true))

theorem twoSided : forward X ∧ backward X :=
  ⟨⟨direct X,start X,center X,finish X⟩,⟨reverse X,startDual X,centerDual X,finishDual X⟩⟩

end
end KSSpine