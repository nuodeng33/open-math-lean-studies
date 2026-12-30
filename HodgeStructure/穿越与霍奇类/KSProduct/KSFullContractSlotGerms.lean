import KSFullContractSlotValue

namespace KSContractSlot
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSProjection (frame)
open KSValuation (fibre)
open KSProductOpen (values drop word level)
open KSStem (coefficient)
open KSPin (const evaluate)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}

variable (b : Bool) (M : KSSite.Sheaves) (x : planeMap k p ∈ side b Ω)
    (y : planeMap k p ∈ side b Ψ)

def take (k : Fin 6) (p : V) (x : planeMap k p ∈ side b Ω)
    (u : values M b Ω) : fibre k p M :=
  KSValuation.image k p M x u

theorem takeAdd (u v : values M b Ω) :
    take b M k p x (u+v)=take b M k p x u+take b M k p x v :=
  map_add (TopCat.Presheaf.germ M.val.presheaf (side b Ω) (planeMap k p) x).hom u v

theorem takeSmul (u : values M b Ω) (s : KSInvariant.functions (side b Ω)) :
    take b M k p x (s • u)=coefficient k x s • take b M k p x u :=
  KSValuation.germSmul k p M x s u

theorem takeDrop (h : Ω ≤ Ψ) (u : values M b Ψ) :
    take b M k p x (drop M b h u)=take b M k p y u :=
  TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (upper b h)) _ x u

end
end KSContractSlot