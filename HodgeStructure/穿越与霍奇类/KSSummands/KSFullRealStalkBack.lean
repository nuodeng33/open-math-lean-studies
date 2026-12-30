import KSFullRealStalkRead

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

variable (M N : KSSite.Sheaves)

theorem dropWord (h : pt k l p q ∈ Ω) (e : Ω ≤ Ψ) (x : level M N Ψ) :
    read M N h (KSProductOpen.narrower M N e x) =
      read M N (e h) x := by
  let : RingHomCompTriple (cut e) (toLocal h) (toLocal (e h)) :=
    ⟨RingHom.ext fun f => smaller e h f⟩
  have v : (read M N h).comp (KSProductOpen.narrower M N e) = read M N (e h) := by
    apply KSBalanced.unique
    intro s t
    change read M N h (KSProductOpen.narrower M N e (word M N s t))=
      read M N (e h) (word M N s t)
    rw [KSProductOpen.narrowWord,atWord,atWord]
    unfold atSection
    rw [KSContractSlot.takeDrop false M _ (KSPairPoint.first (e h)),KSContractSlot.takeDrop true N _ (KSPairPoint.second (e h))]
  exact LinearMap.congr_fun v x

def actions (k l : Fin 6) (p q : V) :
    KSRawDescend.Actions (E:=box k l p q M N) (RingHom.id (scalars k l p q)) (presheaf M N) where
  take h := (read M N h).toAddMonoidHom
  restrict e h x := dropWord M N h e x
  linear := by
    intro U h x r s d
    change s=toLocal h r at d
    rw [d]
    exact map_smulₛₗ (read M N h) r x

def back (k l : Fin 6) (p q : V) :
    raw k l p q M N →ₗ[scalars k l p q] box k l p q M N :=
  KSRawDescend.move (actions M N k l p q)

theorem backRead (h : pt k l p q ∈ Ω) (x : level M N Ω) :
    back M N k l p q
      (KSRawGerm.image (RingHom.id (scalars k l p q)) (presheaf M N) h x) =
      read M N h x :=
  KSRawDescend.read (actions M N k l p q) h x

theorem retracts (x : fibre k p M) (y : fibre l q N) :
    back M N k l p q (tensor x y)=purePair x y := by
  obtain ⟨U,h,s,t,⟨rfl,rfl⟩⟩ := KSPairPoint.simultaneous x y
  erw [tensor,KSPairPoint.pairedAt (RingHom.id (scalars k l p q)) h s t,KSPairPoint.pureAt,backRead,atWord]
  rfl

end
end KSRealStalk