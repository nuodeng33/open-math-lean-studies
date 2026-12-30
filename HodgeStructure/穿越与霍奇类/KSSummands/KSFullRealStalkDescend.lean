import KSFullRealStalkRing

namespace KSRealStalk
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open KSDeck (V planeMap)
open KSProjection (frame)
open KSValuation (fibre)
open KSPairPoint (pt)
open KSProductOpen (level values presheaf word)
open KSContractSlot (take)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}

theorem tensorRules (k l : Fin 6) (p q : V) (M N : KSSite.Sheaves) :
    KSBalanced.Law (first k l p q) (second k l p q)
      (RingHom.id (scalars k l p q)) (fun x : fibre k p M => fun y : fibre l q N => tensor x y) where
  add₁ x y v := KSPairPoint.plus _ x y v
  add₂ x y v := KSPairPoint.add _ x y v
  act₁ r x y := by
    obtain ⟨U,h,s,t,⟨rfl,rfl⟩⟩ := KSPairPoint.simultaneous x y
    obtain ⟨O,a,f,rfl⟩ := KSStem.scalarExists k r
    let J := U ⊓ around false O
    have h' : pt k l p q ∈ J := ⟨h,a⟩
    have e : J ≤ U := inf_le_left
    have m : side false J ≤ O := (upper false inf_le_right).trans (contains false O)
    rw [←KSStem.scalarRestrict k m (KSPairPoint.first h') f,
      ←KSContractSlot.takeDrop false M (KSPairPoint.first h') (KSPairPoint.first h) e s,
      ←KSContractSlot.takeDrop true N (KSPairPoint.second h') (KSPairPoint.second h) e t,
      ←KSContractSlot.takeSmul]
    unfold tensor
    erw [KSPairPoint.pairedAt (RingHom.id (scalars k l p q)) h',
      KSPairPoint.pairedAt (RingHom.id (scalars k l p q)) h']
    unfold KSPairPoint.pureAt word
    erw [KSBalanced.times]
    exact KSRawGerm.germSmul _ _ _ _ _ _
      (KSFlex.natural false k p (frame l q) h' _)
  act₂ r x y := by
    obtain ⟨U,h,s,t,⟨rfl,rfl⟩⟩ := KSPairPoint.simultaneous x y
    obtain ⟨O,a,f,rfl⟩ := KSStem.scalarExists l r
    let J := U ⊓ around true O
    have h' : pt k l p q ∈ J := ⟨h,a⟩
    have e : J ≤ U := inf_le_left
    have m : side true J ≤ O := (upper true inf_le_right).trans (contains true O)
    rw [←KSStem.scalarRestrict l m (KSPairPoint.second h') f,
      ←KSContractSlot.takeDrop false M (KSPairPoint.first h') (KSPairPoint.first h) e s,
      ←KSContractSlot.takeDrop true N (KSPairPoint.second h') (KSPairPoint.second h) e t,
      ←KSContractSlot.takeSmul]
    unfold tensor
    erw [KSPairPoint.pairedAt (RingHom.id (scalars k l p q)) h',
      KSPairPoint.pairedAt (RingHom.id (scalars k l p q)) h']
    unfold KSPairPoint.pureAt word
    erw [KSBalanced.prod]
    exact KSRawGerm.germSmul _ _ _ _ _ _
      (KSFlex.natural true l q (frame k p) h' _)

def send (k l : Fin 6) (p q : V) (M N : KSSite.Sheaves) :
    box k l p q M N →ₗ[scalars k l p q] raw k l p q M N :=
  KSBalanced.descend _ _ _ _ (tensorRules k l p q M N)

end
end KSRealStalk