import KSFullContractSlotFirst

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
    (h : base true k p l q ∈ Ω)

def getSecond (x : values N false Ω) (y : values M true Ω) :=
  contract a (take true M k p (KSFlex.live true k p (frame l q) h) y)
    (take false N l q (KSFlex.fixed true k p l q h) x)

theorem lawSecond :
    KSBalanced.Law (includeAt false Ω) (includeAt true Ω)
      (atSlice true k p (frame l q) h) (getSecond M k p a h) where
  add₁ := by
    intro x u y
    unfold getSecond
    rw [takeAdd,addSecond]
  add₂ := by
    intro x y v
    unfold getSecond
    rw [takeAdd,addFirst]
  act₁ := by
    intro r x y
    unfold getSecond
    erw [takeSmul,scaleSecond,atFixed]
  act₂ := by
    intro r x y
    unfold getSecond
    erw [takeSmul,scaleFirst,atSliceLive]

def readSecond : level N M Ω →ₛₗ[atSlice true k p (frame l q) h] fibre k p M :=
  KSBalanced.descend _ _ _ _ (lawSecond M k p a h)

theorem wordSecond (x : values N false Ω) (y : values M true Ω) :
    readSecond M k p a h (word N M x y) = getSecond M k p a h x y :=
  KSBalanced.point _ _ _ _ _ x y

end
end KSContractSlot