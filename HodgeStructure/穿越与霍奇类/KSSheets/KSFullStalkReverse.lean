import KSFullStalkForward

namespace KSStalk
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V slots)
open KSPlane (admissible incoming ambient outgoing pairing between)
open KSLocal (Reflection)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

open KSPush (dual)

def reverse :=
  (∀ p, classes (dual (dual (ambient L (admissible 4) p))) 4
    (oppositeA X p false) (oppositeA X p true)) ∧
  (∀ i j, let k := Reflection.which i j
    classes ((dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i))) k
      (oppositeB X i j false) (oppositeB X i j true)) ∧
  (∀ p, classes (dual (ambient L (admissible 5) p)) 5 (oppositeC X p false) (oppositeC X p true))

theorem reversed : reverse X := by
  refine ⟨?_,?_,?_⟩
  · intro p
    let T := dual (dual (ambient L (admissible 4) p))
    apply identified T 4 ((T.actualIff _ _).mpr (KSPaths.readA X p false))
      ((T.actualIff _ _).mpr (KSPaths.readA X p true))
    · intro z h
      exact congrArg _ (KSDeck.sourceEq L p z h)
    intro z _ r
    apply (KSDeck.reversing L z).unitSource (slots 4) p 0
    exact (KSTurn.evaluation (KSDeck.ambient L (slots 4) p)).faithful
      (r.trans (map_zero _).symm)
  · intro i j k
    let T := (dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i))
    apply identified T k ((T.actualIff _ _).mpr (KSPaths.readB X i j false))
      ((T.actualIff _ _).mpr (KSPaths.readB X i j true))
    · intro z h
      exact congrArg _ (KSDeck.viaEq L i j z h)
    intro z h r
    apply KSReframe.mixedLive L i j z h
    exact (KSTurn.transpose (KSDeck.incoming L (slots k) i) (KSDeck.outgoing L (slots k) j)).faithful
      (r.trans (map_zero _).symm)
  intro p
  let T := dual (ambient L (admissible 5) p)
  exact identified T 5 ((T.actualIff _ _).mpr (KSPaths.readC X p false))
    ((T.actualIff _ _).mpr (KSPaths.readC X p true))
    (KSDeck.targetEq L p) (fun z _ => KSReframe.finalLive L p z)

end
end KSStalk