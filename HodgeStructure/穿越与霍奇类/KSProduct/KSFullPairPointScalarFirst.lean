import KSFullPairPointAddition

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

theorem scalarFirst (r : R p) :
    pair (value false k p (frame l q)) (r • x) y =
      r • pair (value false k p (frame l q)) x y := by
  obtain ⟨Ω,h,s,t,d⟩ := simultaneous x y
  obtain ⟨O,u,a,rfl⟩ := KSStem.scalarExists k r
  let Ψ := Ω ⊓ around false O
  have h' : pt k l p q ∈ Ψ := ⟨h,u⟩
  have i : Ψ ≤ Ω := inf_le_left
  have e : side false Ψ ≤ O := (upper false inf_le_right).trans (contains false O)
  have w := lowers (h:=h') i d
  let f := KSInvariant.cut e a
  have eq : KSStem.coefficient k (first h') f=KSStem.coefficient k u a :=
    KSStem.scalarRestrict k e _ _
  rw [←w.1,←w.2,←eq,← KSContractSlot.takeSmul]
  erw [pairedAt (value false k p (frame l q)) h',pairedAt (value false k p (frame l q)) h']
  unfold pureAt word
  erw [KSBalanced.times]
  exact KSRawGerm.germSmul _ _ _ _ _ _ (KSFlex.natural false k p (frame l q) h' f)

def linearFirst (y : fibre l q N) :
    fibre k p M →ₗ[R p] KSRawGerm.fibre
      (value false k p (frame l q)) (presheaf M N) where
  toFun x := pair _ x y
  map_add' u v := plus _ u v y
  map_smul' r x := scalarFirst x y r

end
end KSPairPoint