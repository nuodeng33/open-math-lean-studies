import KSFullReadoutDirect

namespace KSReadout
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V slots)
open KSPlane (admissible incoming ambient outgoing pairing between)
open KSLocal (Reflection)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

open KSPush (dual)
open KSPaths (readA readB readC)

def reverse :=
  (∀ p, toDouble (dual (dual (ambient L (admissible 4) p)))
    (oppositeA X p false) (oppositeA X p true)) ∧
  (∀ i j, let k := Reflection.which i j
    through ((dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i))) true
      (oppositeB X i j false) (oppositeB X i j true)) ∧
  (∀ p, fromDouble (dual (ambient L (admissible 5) p))
    (oppositeC X p false) (oppositeC X p true))

theorem backward : reverse X := by
  obtain ⟨a,b,c⟩ := KSPaths.dualPaired X
  refine ⟨?_,?_,?_⟩
  · intro p
    let T := dual (dual (ambient L (admissible 4) p))
    unfold toDouble
    refine compared T _ ((T.actualIff _ _).mpr (readA X p false))
      ((T.actualIff _ _).mpr (readA X p true)) ?_ ?_ (fun z h => targetTest z h) (a p)
    · intro z h
      exact congrArg _ (KSDeck.sourceEq L p z h)
    intro z _ r
    apply (KSDeck.reversing L z).unitSource (slots 4) p 0
    exact (KSTurn.evaluation (KSDeck.ambient L (slots 4) p)).faithful
      (r.trans (map_zero _).symm)
  · intro i j k
    let T := (dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i))
    unfold through
    refine compared T _ ((T.actualIff _ _).mpr (readB X i j false))
      ((T.actualIff _ _).mpr (readB X i j true)) ?_ ?_
      (fun z h => middleTest z h true) (b i j)
    · intro z h
      exact congrArg _ (KSDeck.viaEq L i j z h)
    intro z h r
    apply KSReframe.mixedLive L i j z h
    exact (KSTurn.transpose (KSDeck.incoming L (slots k) i) (KSDeck.outgoing L (slots k) j)).faithful
      (r.trans (map_zero _).symm)
  intro p
  let T := dual (ambient L (admissible 5) p)
  unfold fromDouble
  exact compared T _ ((T.actualIff _ _).mpr (readC X p false))
    ((T.actualIff _ _).mpr (readC X p true))
    (KSDeck.targetEq L p) (fun z _ => KSReframe.finalLive L p z)
    (fun z h => sourceTest z h) (c p)

end
end KSReadout