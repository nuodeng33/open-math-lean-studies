import KSFullPairPointAgreement

namespace KSPairPoint
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (fibre)
open KSProductOpen (values drop word level presheaf)
open KSContractSlot (take takeDrop)
open KSProjection (Domain)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}
variable {R : Type} [CommRing R] (φ : R →+* Local (pt k l p q))

theorem transported {M' N' : KSSite.Sheaves} (f : M ⟶ M') (g : N ⟶ N')
    (x : fibre k p M) (y : fibre l q N) :
    KSRawGerm.act φ (KSProductOpen.arrow f g) (pair φ x y) =
      pair φ (KSValuation.act k p f x) (KSValuation.act l q g y) := by
  obtain ⟨Ω,h,s,t,rfl,rfl⟩ := simultaneous x y
  rw [pairedAt]
  change KSRawGerm.act φ (KSProductOpen.arrow f g)
    (KSRawGerm.image φ (presheaf M N) h (word M N s t))=_
  erw [KSRawGerm.atGerm]
  change KSRawGerm.image φ (presheaf M' N') h
    (KSProductOpen.transport f g Ω (word M N s t))=_
  erw [KSProductOpen.transportWord]
  unfold take
  erw [KSValuation.atGerm,KSValuation.atGerm]
  exact (pairedAt φ h (KSProductOpen.applied f false Ω s)
    (KSProductOpen.applied g true Ω t)).symm

theorem firstProjection (a : KSContractSlot.Test l q N) (x : fibre k p M) (y : fibre l q N) :
    KSContractSlot.outputFirst M k p a (pair (value false k p (KSProjection.frame l q)) x y)=
      KSContractSlot.contract a x y := by
  obtain ⟨Ω,h,s,t,rfl,rfl⟩ := simultaneous x y
  erw [pairedAt (value false k p (KSProjection.frame l q)) h s t,pureAt,KSContractSlot.outputFirst]
  erw [KSRawDescend.read]
  exact KSContractSlot.wordFirst M k p a h s t

theorem secondProjection (a : KSContractSlot.Test k p M) (x : fibre k p M) (y : fibre l q N) :
    KSContractSlot.outputSecond N l q a (pair (value true l q (KSProjection.frame k p)) x y)=
      KSContractSlot.contract a y x := by
  obtain ⟨Ω,h,s,t,rfl,rfl⟩ := simultaneous x y
  erw [pairedAt (value true l q (KSProjection.frame k p)) h s t,pureAt,KSContractSlot.outputSecond]
  erw [KSRawDescend.read]
  exact KSContractSlot.wordSecond N l q a h s t

end
end KSPairPoint