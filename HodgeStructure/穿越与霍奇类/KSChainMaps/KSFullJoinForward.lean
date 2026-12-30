import KSFullJoinAvailable

namespace KSJoin
open KSUnary KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible incoming outgoing ambient)
open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
open KSPush (a b c d dual convert)
open KSInflate (read)
open KSSingle (coords)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L) (m : Γ) (z : V)

def direct :=
  (∀ p i, early z (!i) (a X m z i) (b X m z 4 (!(!i)) p i)
      (read (ambient L (admissible 4) p) m z (pathA X p i))) ∧
  (∀ i j p, let k := Reflection.which i j
    middle z false (b X m z k false p i) (c X m z k true p j)
      (read (KSPlane.between L (admissible k) i j) m z (pathB X i j p))) ∧
  (∀ p i, late z i (c X m z 5 i p i) (d X m z i)
      (read (KSPlane.pairing L (admissible 5) p) m z (pathC X p i)))

theorem directAll : direct X m z := by
  refine ⟨?_,?_,?_⟩
  · intro p i
    exact firstCase z (!i) (first X m z i)
      (enter X m z 4 (!(!i)) p i (by rw [Bool.not_not,KSArrow.firstEdge])) _
      (fun n w => KSUnroll.twoA X m z n w p i)
  · intro i j p k
    exact middleCase z false (enter X m z k false p i (KSArrow.firstMixed i j))
      (leave X m z k true p j (KSArrow.lastMixed i j)) _
      (fun n w => KSUnroll.twoB X m z n w i j p)
  intro p i
  exact lastCase z i (leave X m z 5 i p i (KSArrow.lastEdge i)) (last X m z i) _
    (fun n w => KSUnroll.twoC X m z n w p i)

end
end KSJoin