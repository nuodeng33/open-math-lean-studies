import KSFullSpineTarget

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

variable (i j p : Bool) (z : V)
open KSArrow (slotAt)

theorem locations :
    let k := Reflection.which i j
    slotAt k false = slotAt 4 i ∧ slotAt k true = slotAt 5 j :=
  ⟨(firstMixed i j).trans (firstEdge i).symm,(lastMixed i j).trans (lastEdge j).symm⟩

set_option maxHeartbeats 1200000 in
theorem diagonal :
    let k := Reflection.which i j
    (positive X).path i j p z =
      betweenCharts 4 5 k (KSBlock.crossing (move 4 k z) false
        (KSPlane.between L (admissible k) i j) (pathB X i j p)) := by
  intro k
  have a := KSRecode.enter X k false p i (move 4 k z) (locations i j).1
  have c := KSRecode.leave X k true p j (move 4 k z) (locations i j).2
  rw [KSRecode.atlas,KSSingle.self] at a
  rw [KSRecode.atlas] at c
  exact KSPorts.pass 4 5 k _ _ _ _ a c _
    ((KSAssembly.direct X (move 4 k z)).2.1 i j p).2.2

set_option maxHeartbeats 1200000 in
theorem diagonalDual :
    let k := Reflection.which i j
    (negative X).path j i p z =
      betweenCharts 5 4 k (KSBlock.crossing (move 5 k z) true
        ((dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i)))
        (oppositeB X i j p)) := by
  intro k
  have a := KSRecode.leaveDual X k true p j (move 5 k z) (locations i j).2
  have c := KSRecode.enterDual X k false p i (move 5 k z) (locations i j).1
  rw [KSRecode.atlas,KSSingle.self] at a
  rw [KSRecode.atlas] at c
  exact KSPorts.pass 5 4 k _ _ _ _ a c _
    ((KSAssembly.opposite X (move 5 k z)).2.1 i j p).2.2

end
end KSSpine