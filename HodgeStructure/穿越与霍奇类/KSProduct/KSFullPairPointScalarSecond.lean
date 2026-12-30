import KSFullPairPointScalarFirst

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

open KSProjection (frame)
open KSPin (R)
variable (x : fibre k p M) (y : fibre l q N)

theorem scalarSecond (r : R q) :
    pair (value true l q (frame k p)) x (r • y) =
      r • pair (value true l q (frame k p)) x y := by
  obtain ⟨Ω,h,s,t,d⟩ := simultaneous x y
  obtain ⟨O,u,a,rfl⟩ := KSStem.scalarExists l r
  let Ψ := Ω ⊓ around true O
  have h' : pt k l p q ∈ Ψ := ⟨h,u⟩
  have i : Ψ ≤ Ω := inf_le_left
  have e : side true Ψ ≤ O := (upper true inf_le_right).trans (contains true O)
  have w := lowers (h:=h') i d
  let f := KSInvariant.cut e a
  have eq : KSStem.coefficient l (second h') f=KSStem.coefficient l u a :=
    KSStem.scalarRestrict l e _ _
  rw [←w.1,←w.2,←eq,← KSContractSlot.takeSmul]
  erw [pairedAt (value true l q (frame k p)) h',pairedAt (value true l q (frame k p)) h']
  unfold pureAt word
  erw [KSBalanced.prod]
  exact KSRawGerm.germSmul _ _ _ _ _ _ (KSFlex.natural true l q (frame k p) h' f)

def linearSecond (x : fibre k p M) :
    fibre l q N →ₗ[R q] KSRawGerm.fibre
      (value true l q (frame k p)) (presheaf M N) where
  toFun y := pair _ x y
  map_add' u v := add _ x u v
  map_smul' r y := scalarSecond x y r

end
end KSPairPoint