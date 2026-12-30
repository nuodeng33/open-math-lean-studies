import KSFullContractSlotReduceFirst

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
    (h : base true k p l q ∈ Ω)

theorem shrinkSecond (e : Ω ≤ Ψ) (x : level N M Ψ) :
    readSecond M k p a h (narrower N M e x) =
      readSecond M k p a (e h) x := by
  let : RingHomCompTriple (cut e) (atSlice true k p (frame l q) h)
      (atSlice true k p (frame l q) (e h)) :=
    ⟨RingHom.ext fun f => atSliceRes true k p (frame l q) h e f⟩
  have r : (readSecond M k p a h).comp (narrower N M e) =
      readSecond M k p a (e h) := by
    apply KSBalanced.unique
    intro y w
    change readSecond M k p a h (narrower N M e (word N M y w)) =
      readSecond M k p a (e h) (word N M y w)
    rw [KSProductOpen.narrowWord,wordSecond,wordSecond]
    unfold getSecond
    rw [takeDrop _ _ _ _ e,takeDrop _ _ _ _ e]
  exact LinearMap.congr_fun r x

def actionsSecond : KSRawDescend.Actions (E:=fibre k p M)
    (value true k p (frame l q)) (presheaf N M) where
  take h := (readSecond M k p a h).toAddMonoidHom
  restrict e h x := shrinkSecond M k p a h e x
  linear := by
    intro U m x r s w
    have t := map_smulₛₗ (readSecond M k p a m) r x
    rw [KSRawDescend.sameSide true k p (frame l q) m r s w] at t
    exact t

def outputSecond :
    KSRawGerm.fibre (value true k p (frame l q)) (presheaf N M) →ₗ[KSPin.R p] fibre k p M :=
  KSRawDescend.move (actionsSecond M k p a)

end
end KSContractSlot