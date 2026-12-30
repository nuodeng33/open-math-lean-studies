import KSFullJoinForward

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

open KSTurn (transpose)

def reverse :=
  (∀ p i, late z i
    (convert (transpose (KSDeck.incoming L (slots 4) i) (KSDeck.ambient L (slots 4) p))
      (b X m z 4 (!(!i)) p i))
    (convert (KSTurn.evaluation (KSDeck.incoming L (slots 4) i)) (a X m z i))
    (read (dual (dual (ambient L (admissible 4) p))) m z (oppositeA X p i))) ∧
  (∀ i j p, let k := Reflection.which i j
    middle z true
      (convert (transpose (KSDeck.ambient L (slots k) p) (KSDeck.outgoing L (slots k) j))
        (c X m z k true p j))
      (convert (transpose (KSDeck.incoming L (slots k) i) (KSDeck.ambient L (slots k) p))
        (b X m z k false p i))
      (read ((dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i)))
        m z (oppositeB X i j p))) ∧
  (∀ p i, early z (!i) (d X m z i)
    (convert (transpose (KSDeck.ambient L (slots 5) p) (KSDeck.outgoing L (slots 5) i))
      (c X m z 5 i p i))
    (read (dual (ambient L (admissible 5) p)) m z (oppositeC X p i)))

theorem reverseAll : reverse X m z := by
  refine ⟨?_,?_,?_⟩
  · intro p i
    apply lastCase
    · apply KSJoin.change
      rw [Bool.not_not]
      exact enter X m z 4 i p i (KSArrow.firstEdge i)
    · apply KSJoin.change
      exact first X m z i
    exact fun n w => KSUnroll.backA X m z n w p i
  · intro i j p k
    apply middleCase
    · apply KSJoin.change
      exact leave X m z k true p j (KSArrow.lastMixed i j)
    · apply KSJoin.change
      exact enter X m z k false p i (KSArrow.firstMixed i j)
    exact fun n w => KSUnroll.backB X m z n w i j p
  intro p i
  apply firstCase
  · exact last X m z i
  · apply KSJoin.change
    rw [Bool.not_not]
    exact leave X m z 5 i p i (KSArrow.lastEdge i)
  exact fun n w => KSUnroll.backC X m z n w p i

end
end KSJoin