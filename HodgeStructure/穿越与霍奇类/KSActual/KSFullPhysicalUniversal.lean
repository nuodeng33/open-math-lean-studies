import KSFullPhysicalTransport

namespace KSPhysical
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTurning (Twist)
open KSConvey (Ambient vertex scale)
open KSCarrier (Objects Arrows Relabel)
open KSRealign (stage stable bundle)

open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)
open KSMoved (chain checks singles footprint)
open KSLocal (Reflection)
open KSCarrier (carry)
variable (τ : Twist) {L : KSSeed.LatticeMap} (d : KSSingle.Twelve L)

include d in
theorem positive : ∃ x : Arrows (forward τ L), Effective τ 4 5 Reflection.which x := by
  obtain ⟨f⟩ := forwardIso τ L
  let a := directRegular L
  let b := KSCovering.forward d
  let c := directEdges d
  have y := footprint τ a b c _ (KSVisible.forward d)
  exact ⟨carry f (chain τ a b c),through f _ ⟨checks τ a b c _ (KSNetwork.paths d)
    (KSVisible.forward d),y,singles τ a b c _ y (KSLeading.forward d)⟩⟩

include d in
theorem negative : ∃ y : Arrows (backward τ L), Effective τ 5 4 KSVisible.swap y := by
  obtain ⟨f⟩ := backwardIso τ L
  let a := oppositeRegular L
  let b := KSCovering.backward d
  let c := oppositeEdges d
  have y := footprint τ a b c _ (KSVisible.backward d)
  exact ⟨carry f (chain τ a b c),through f _ ⟨checks τ a b c _ (KSNetwork.dualPaths d)
    (KSVisible.backward d),y,singles τ a b c _ y (KSLeading.backward d)⟩⟩

end
end KSPhysical