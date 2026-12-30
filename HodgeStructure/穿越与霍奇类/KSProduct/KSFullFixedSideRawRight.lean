import KSFullFixedSideRawLeft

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

def enterRight (k : Fin 6) (p : V) (M : KSSite.Sheaves) (y : fibre l q N) :
    fibre k p M ⟶ KSRawGerm.fibre (value true k p (frame l q)) (presheaf N M) :=
  ModuleCat.ofHom (R:=KSPin.R p) (X:=↥(fibre k p M))
    (Y:=↥(KSRawGerm.fibre (value true k p (frame l q)) (presheaf N M)))
    (KSPairPoint.linearSecond y)

def leaveRight (k : Fin 6) (p : V) (M : KSSite.Sheaves) (a : Test l q N) :
    KSRawGerm.fibre (value true k p (frame l q)) (presheaf N M) ⟶ fibre k p M :=
  ModuleCat.ofHom (R:=KSPin.R p) (Y:=↥(fibre k p M))
    (X:=↥(KSRawGerm.fibre (value true k p (frame l q)) (presheaf N M)))
    (outputSecond M k p a)

variable (k : Fin 6) (p : V)

theorem rawRightSame (M : KSSite.Sheaves) (h : a y=1) :
    enterRight k p M y ≫ leaveRight k p M a=𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (KSPairPoint.secondProjection a y x).trans (returned _ _ _ h)

theorem rawRightPre :
    enterRight k p M y ≫ KSRawGerm.act (value true k p (frame l q)) (KSProductOpen.arrow g f) =
      KSValuation.act k p f ≫ enterRight k p M' (KSValuation.act l q g y) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact KSPairPoint.transported (value true k p (frame l q)) g f y x

theorem rawRightPost (e : along g a b) :
    KSRawGerm.act (value true k p (frame l q)) (KSProductOpen.arrow g f) ≫ leaveRight k p M' b =
      leaveRight k p M a ≫ KSValuation.act k p f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => naturalSecond f g a b k p e x

theorem rawRightEmpty (M N : KSSite.Sheaves) (l : Fin 6) (q : V) :
    leaveRight k p M (0 : Test l q N)=0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => zeroSecond k p x

theorem rawRightNull (M N : KSSite.Sheaves) (l : Fin 6) (q : V) :
    enterRight k p M (0 : fibre l q N) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := KSPairPoint.plus (value true k p (frame l q)) (0 : fibre l q N) 0 x
  rw [zero_add] at h
  exact left_eq_add.mp h

end
end KSFixedSide