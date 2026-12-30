import KSFullRealStalkBack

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

def enlarge (h : pt k l p q ∈ Ω) :
    level M N Ω →ₛₗ[toLocal h] raw k l p q M N where
  toFun x := KSRawGerm.image (RingHom.id (scalars k l p q)) (presheaf M N) h x
  map_add' x y := KSRawGerm.germAdd (RingHom.id (scalars k l p q)) (presheaf M N) h x y
  map_smul' r x := KSRawGerm.germSmul (RingHom.id (scalars k l p q)) (presheaf M N) h r x (toLocal h r) rfl

theorem forward (h : pt k l p q ∈ Ω) :
    (send k l p q M N).comp (read M N h) = enlarge M N h := by
  apply KSBalanced.unique
  intro s t
  change send k l p q M N (read M N h (word M N s t)) = enlarge M N h (word M N s t)
  rw [atWord,atSection,sendPair]
  exact KSPairPoint.pairedAt (RingHom.id (scalars k l p q)) h s t

theorem retraction (k l : Fin 6) (p q : V) :
    (back M N k l p q).comp (send k l p q M N)=LinearMap.id := by
  apply KSBalanced.unique
  intro x y
  change back M N k l p q (send k l p q M N (purePair x y))=purePair x y
  rw [sendPair,retracts]

theorem range (k l : Fin 6) (p q : V) :
    (send k l p q M N).comp (back M N k l p q)=LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨U,m,w,rfl⟩ := KSRawGerm.imageRep _ _ x
  rw [LinearMap.comp_apply,LinearMap.id_apply]
  erw [backRead M N m w]
  exact LinearMap.congr_fun (forward M N m) w

def identify (k l : Fin 6) (p q : V) :
    box k l p q M N ≃ₗ[scalars k l p q] raw k l p q M N where
  toLinearMap := send k l p q M N
  invFun := back M N k l p q
  left_inv := fun x => LinearMap.congr_fun (retraction M N k l p q) x
  right_inv := fun y => LinearMap.congr_fun (range M N k l p q) y

end
end KSRealStalk