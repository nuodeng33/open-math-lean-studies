import KSFullPairPointNatural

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

theorem four (x u : fibre k p M) (y v : fibre l q N) :
    ∃ U : Opened, ∃ h : pt k l p q ∈ U, ∃ s t m n, Sample x y h s t ∧ Sample u v h m n := by
  obtain ⟨O,a,s,t,e⟩ := simultaneous x y
  obtain ⟨P,b,m,n,d⟩ := simultaneous u v
  exact ⟨O ⊓ P,⟨a,b⟩,_,_,_,_,lowers inf_le_left e,lowers inf_le_right d⟩

theorem plus (x u : fibre k p M) (y : fibre l q N) :
    pair φ (x+u) y=pair φ x y+pair φ u y := by
  obtain ⟨O,h,s,t,r,_,⟨e,f⟩,a,_⟩ := four x u y y
  rw [←e,←a,←f,←KSContractSlot.takeAdd,pairedAt φ h,pairedAt φ h,pairedAt φ h]
  unfold pureAt word
  erw [KSBalanced.plus]
  exact KSRawGerm.germAdd _ _ _ _ _

theorem add (x : fibre k p M) (y v : fibre l q N) :
    pair φ x (y+v)=pair φ x y+pair φ x v := by
  obtain ⟨O,h,s,t,_,w,⟨e,f⟩,_,a⟩ := four x x y v
  rw [←e,←f,←a,←KSContractSlot.takeAdd,pairedAt φ h,pairedAt φ h,pairedAt φ h]
  unfold pureAt word
  erw [KSBalanced.sum]
  exact KSRawGerm.germAdd _ _ _ _ _

end
end KSPairPoint