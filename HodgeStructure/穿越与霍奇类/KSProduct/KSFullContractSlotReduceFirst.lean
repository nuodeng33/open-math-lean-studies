import KSFullContractSlotSecond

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

open KSProductOpen (narrower presheaf)
variable (M : KSSite.Sheaves) (k : Fin 6) (p : V) (a : Test l q N)
    (h : base false k p l q ∈ Ω)

theorem shrinkFirst (e : Ω ≤ Ψ) (x : level M N Ψ) :
    readFirst M k p a h (narrower M N e x) =
      readFirst M k p a (e h) x := by
  let : RingHomCompTriple (cut e) (atSlice false k p (frame l q) h)
      (atSlice false k p (frame l q) (e h)) :=
    ⟨RingHom.ext fun f => atSliceRes false k p (frame l q) h e f⟩
  have r : (readFirst M k p a h).comp (narrower M N e) =
      readFirst M k p a (e h) := by
    apply KSBalanced.unique
    intro y w
    change readFirst M k p a h (narrower M N e (word M N y w)) =
      readFirst M k p a (e h) (word M N y w)
    rw [KSProductOpen.narrowWord,wordFirst,wordFirst]
    unfold getFirst
    rw [takeDrop _ _ _ _ e,takeDrop _ _ _ _ e]
  exact LinearMap.congr_fun r x

def actionsFirst : KSRawDescend.Actions (E:=fibre k p M)
    (value false k p (frame l q)) (presheaf M N) where
  take h := (readFirst M k p a h).toAddMonoidHom
  restrict e h x := shrinkFirst M k p a h e x
  linear := by
    intro U m x r s w
    have t := map_smulₛₗ (readFirst M k p a m) r x
    rw [KSRawDescend.sameSide false k p (frame l q) m r s w] at t
    exact t

def outputFirst :
    KSRawGerm.fibre (value false k p (frame l q)) (presheaf M N) →ₗ[KSPin.R p] fibre k p M :=
  KSRawDescend.move (actionsFirst M k p a)

end
end KSContractSlot