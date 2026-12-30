import KSFullStalkAlive

namespace KSStalk
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V slots)
open KSPlane (admissible incoming ambient outgoing pairing between)
open KSLocal (Reflection)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

def forward :=
  (∀ p, classes (ambient L (admissible 4) p) 4 (pathA X p false) (pathA X p true)) ∧
  (∀ i j, let k := Reflection.which i j
    classes (between L (admissible k) i j) k (pathB X i j false) (pathB X i j true)) ∧
  (∀ p, classes (pairing L (admissible 5) p) 5 (pathC X p false) (pathC X p true))

theorem forwards : forward X := by
  obtain ⟨h,t,u⟩ := KSPaths.present X
  refine ⟨?_,?_,?_⟩
  · intro p
    exact identified _ _ (h p false).2.2 (h p true).2.2 (KSDeck.sourceEq L p)
      (fun z _ => (KSDeck.reversing L z).unitSource _ p 0)
  · intro i j k
    exact identified _ _ (t i j false).2.2 (t i j true).2.2
      (KSDeck.viaEq L i j) (KSReframe.mixedLive L i j)
  intro p
  exact identified _ _ (u p false).2.2 (u p true).2.2 (KSDeck.targetEq L p)
    (fun z _ => KSReframe.finalLive L p z)

end
end KSStalk