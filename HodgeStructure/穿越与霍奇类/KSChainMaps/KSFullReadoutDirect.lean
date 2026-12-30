import KSFullReadoutModel

namespace KSReadout
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V slots)
open KSPlane (admissible incoming ambient outgoing pairing between)
open KSLocal (Reflection)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

open KSPaths (present)

def direct :=
  (∀ p, fromDouble (ambient L (admissible 4) p) (pathA X p false) (pathA X p true)) ∧
  (∀ i j, let k := Reflection.which i j
    through (between L (admissible k) i j) false (pathB X i j false) (pathB X i j true)) ∧
  (∀ p, toDouble (pairing L (admissible 5) p) (pathC X p false) (pathC X p true))

theorem forward : direct X := by
  obtain ⟨h,t,u⟩ := present X
  obtain ⟨a,b,c⟩ := KSPaths.paired X
  refine ⟨?_,?_,?_⟩
  · intro p
    unfold fromDouble
    exact compared _ _ (h p false).2.2 (h p true).2.2 (KSDeck.sourceEq L p)
      (fun z _ => (KSDeck.reversing L z).unitSource _ p 0)
      (fun z e => sourceTest z e) (a p)
  · intro i j k
    unfold through
    exact compared _ _ (t i j false).2.2 (t i j true).2.2
      (KSDeck.viaEq L i j) (KSReframe.mixedLive L i j)
      (fun z e => middleTest z e false) (b i j)
  intro p
  unfold toDouble
  exact compared _ _ (u p false).2.2 (u p true).2.2 (KSDeck.targetEq L p)
    (fun z _ => KSReframe.finalLive L p z) (fun z e => targetTest z e) (c p)

end
end KSReadout