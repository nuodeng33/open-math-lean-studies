import KSFullPairPointScalarSecond

namespace KSEvaluateProduct
open CategoryTheory Opposite KSOctet KSFlex KSContractSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSProjection (frame)
open KSValuation (fibre)
open KSProductOpen (values drop word level)
open KSStem (coefficient)
open KSPin (const evaluate)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}
open KSProductOpen (presheaf transport)
variable {M' N' : KSSite.Sheaves} (f : M ⟶ M') (g : N ⟶ N')
    (a : Test l q N) (b : Test l q N')

def along := ∀ y, b (KSValuation.act l q g y)=a y

theorem slide (e : along g a b) (x : fibre k p M) (y : fibre l q N) :
    contract b (KSValuation.act k p f x) (KSValuation.act l q g y) =
      KSValuation.act k p f (contract a x y) := by
  rw [contract,e y,contract]
  exact (map_smul (KSValuation.act k p f).hom _ x).symm

theorem empty (x : fibre k p M) (y : fibre l q N) :
    contract 0 x y=0 := by
  rw [contract,LinearMap.zero_apply,map_zero,zero_smul]

theorem takeApply (d : Bool) (h : planeMap k p ∈ side d Ω) (x : values M d Ω) :
    take d M' k p h (KSProductOpen.applied f d Ω x) =
      KSValuation.act k p f (take d M k p h x) :=
  (KSValuation.atGerm k p f h x).symm

end
end KSEvaluateProduct