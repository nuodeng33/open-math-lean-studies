import KSFullPathsReverse

namespace KSPaths
open KSSheet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible)
open KSSingle (Twelve entering leaving)
open KSArrow (slotAt firstEdge lastEdge firstMixed lastMixed)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : Twelve L)

open KSDeck (slots incoming outgoing ambient)
open KSPlane (nerve)
open KSTurn (dual evaluation transpose equalClasses)

def reverse :=
  (∀ p, (nerve (dual (dual (ambient L (slots 4) p))).data).cech.EqualNonzero
      (oppositeA X p false) (oppositeA X p true)) ∧
  (∀ i j, let v := slots (Reflection.which i j)
    (nerve ((dual (outgoing L v j)).hom
       (dual (incoming L v i))).data).cech.EqualNonzero
        (oppositeB X i j false) (oppositeB X i j true)) ∧
  (∀ p, (nerve (dual (ambient L (slots 5) p)).data).cech.EqualNonzero
      (oppositeC X p false) (oppositeC X p true))

theorem dualPaired : reverse X := by
  refine ⟨?_,?_,fun p => equalClasses (readC X p false) (readC X p true)
    (KSDeck.targetEq L p) (KSDeck.targetNZ L p)⟩
  · intro p
    apply equalClasses (readA X p false) (readA X p true)
    · intro z h
      exact congrArg _ (KSDeck.sourceEq L p z h)
    intro q
    apply KSArrow.firstPresent L p false
    exact (evaluation (ambient L (slots 4) p)).faithful (q.trans (map_zero _).symm)
  intro i j v
  apply equalClasses (readB X i j false) (readB X i j true)
  · intro z h
    exact congrArg _ (KSDeck.viaEq L i j z h)
  intro q
  apply KSArrow.leftPresent L i j false
  exact (transpose (incoming L v i) (outgoing L v j)).faithful (q.trans (map_zero _).symm)

end
end KSPaths