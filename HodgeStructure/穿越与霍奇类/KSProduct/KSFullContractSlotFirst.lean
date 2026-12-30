import KSFullContractSlotGerms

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

variable (M : KSSite.Sheaves) (k : Fin 6) (p : V) (a : Test l q N)
    (h : base false k p l q ∈ Ω)

def getFirst (x : values M false Ω) (y : values N true Ω) :=
  contract a (take false M k p (KSFlex.live false k p (frame l q) h) x)
    (take true N l q (KSFlex.fixed false k p l q h) y)

theorem lawFirst :
    KSBalanced.Law (includeAt false Ω) (includeAt true Ω)
      (atSlice false k p (frame l q) h) (getFirst M k p a h) where
  add₁ := by
    intro x u y
    unfold getFirst
    rw [takeAdd,addFirst]
  add₂ := by
    intro x y v
    unfold getFirst
    rw [takeAdd,addSecond]
  act₁ := by
    intro r x y
    unfold getFirst
    erw [takeSmul,scaleFirst,atSliceLive]
  act₂ := by
    intro r x y
    unfold getFirst
    erw [takeSmul,scaleSecond,atFixed]

def readFirst : level M N Ω →ₛₗ[atSlice false k p (frame l q) h] fibre k p M :=
  KSBalanced.descend _ _ _ _ (lawFirst M k p a h)

theorem wordFirst (x : values M false Ω) (y : values N true Ω) :
    readFirst M k p a h (word M N x y) = getFirst M k p a h x y :=
  KSBalanced.point _ _ _ _ _ x y

end
end KSContractSlot