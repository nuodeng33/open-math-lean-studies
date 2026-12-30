import KSFullRealStalkDescend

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

def purePair (x : fibre k p M) (y : fibre l q N) : box k l p q M N :=
  KSBalanced.pair (first k l p q) (second k l p q) x y

theorem sendPair (x : fibre k p M) (y : fibre l q N) :
    send k l p q M N (purePair x y)=tensor x y :=
  KSBalanced.point _ _ _ _ _ x y

variable (M N : KSSite.Sheaves) (h : pt k l p q ∈ Ω)

def atSection (s : values M false Ω) (t : values N true Ω) :=
  purePair (take false M k p (KSPairPoint.first h) s)
    (take true N l q (KSPairPoint.second h) t)

theorem respects : KSBalanced.Law (includeAt false Ω) (includeAt true Ω) (toLocal h)
    (atSection M N h) where
  add₁ := by
    intro s u t
    unfold atSection
    rw [KSContractSlot.takeAdd]
    exact KSBalanced.plus _ _ _ _ _
  add₂ := by
    intro s t u
    unfold atSection
    rw [KSContractSlot.takeAdd]
    exact KSBalanced.sum _ _ _ _ _
  act₁ := by
    intro r s t
    unfold atSection
    erw [KSContractSlot.takeSmul,←KSFlex.natural false k p (frame l q) h r]
    exact KSBalanced.times _ _ _ _ _
  act₂ := by
    intro r s t
    unfold atSection
    erw [KSContractSlot.takeSmul,←KSFlex.natural true l q (frame k p) h r]
    exact KSBalanced.prod _ _ _ _ _

def read : level M N Ω →ₛₗ[toLocal h] box k l p q M N :=
  KSBalanced.descend _ _ _ _ (respects M N h)

theorem atWord (s : values M false Ω) (t : values N true Ω) :
    read M N h (word M N s t)=atSection M N h s t :=
  KSBalanced.point _ _ _ _ _ s t

end
end KSRealStalk