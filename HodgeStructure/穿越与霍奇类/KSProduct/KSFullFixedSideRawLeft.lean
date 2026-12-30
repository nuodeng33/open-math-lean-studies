import KSFullEvaluateProductSecond

namespace KSFixedSide
open CategoryTheory CategoryTheory.Limits KSOctet KSFlex KSContractSlot KSEvaluateProduct
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSProjection (frame)
open KSValuation (fibre)
open KSProductOpen (values drop word level)
open KSStem (coefficient)
open KSPin (const evaluate)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}
open KSProductOpen (presheaf sheaf)
open KSPairPoint (pair)
variable {M' N' : KSSite.Sheaves} (f : M ⟶ M') (g : N ⟶ N')
    (a : Test l q N) (b : Test l q N') (y : fibre l q N)

def enterLeft (k : Fin 6) (p : V) (M : KSSite.Sheaves) (y : fibre l q N) :
    fibre k p M ⟶ KSRawGerm.fibre (value false k p (frame l q)) (presheaf M N) :=
  ModuleCat.ofHom (R:=KSPin.R p) (X:=↥(fibre k p M))
    (Y:=↥(KSRawGerm.fibre (value false k p (frame l q)) (presheaf M N)))
    (KSPairPoint.linearFirst y)

def leaveLeft (k : Fin 6) (p : V) (M : KSSite.Sheaves) (a : Test l q N) :
    KSRawGerm.fibre (value false k p (frame l q)) (presheaf M N) ⟶ fibre k p M :=
  ModuleCat.ofHom (R:=KSPin.R p) (Y:=↥(fibre k p M))
    (X:=↥(KSRawGerm.fibre (value false k p (frame l q)) (presheaf M N)))
    (outputFirst M k p a)

variable (k : Fin 6) (p : V)

theorem rawLeftSame (M : KSSite.Sheaves) (h : a y=1) :
    enterLeft k p M y ≫ leaveLeft k p M a=𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (KSPairPoint.firstProjection a x y).trans (returned _ _ _ h)

theorem rawLeftPre :
    enterLeft k p M y ≫ KSRawGerm.act (value false k p (frame l q)) (KSProductOpen.arrow f g) =
      KSValuation.act k p f ≫ enterLeft k p M' (KSValuation.act l q g y) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact KSPairPoint.transported (value false k p (frame l q)) f g x y

theorem rawLeftPost (e : along g a b) :
    KSRawGerm.act (value false k p (frame l q)) (KSProductOpen.arrow f g) ≫ leaveLeft k p M' b =
      leaveLeft k p M a ≫ KSValuation.act k p f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => naturalFirst f g a b k p e x

theorem rawLeftEmpty (M N : KSSite.Sheaves) (l : Fin 6) (q : V) :
    leaveLeft k p M (0 : Test l q N)=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => zeroFirst k p x

theorem rawLeftNull (M N : KSSite.Sheaves) (l : Fin 6) (q : V) :
    enterLeft k p M (0 : fibre l q N) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := KSPairPoint.add (value false k p (frame l q)) x (0 : fibre l q N) 0
  rw [zero_add] at h
  exact left_eq_add.mp h

end
end KSFixedSide