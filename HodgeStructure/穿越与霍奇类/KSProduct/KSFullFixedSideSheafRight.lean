import KSFullFixedSideSheafLeft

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

abbrev readRight (k : Fin 6) (p : V) (l : Fin 6) (q : V) :=
  KSSlit.atLift (value true k p (frame l q))

def intoRight (k : Fin 6) (p : V) (M : KSSite.Sheaves) (y : fibre l q N) :
    fibre k p M ⟶ (readRight k p l q).obj (sheaf N M) :=
  enterRight k p M y ≫ (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)).hom

def backRight (k : Fin 6) (p : V) (M : KSSite.Sheaves) (a : Test l q N) :
    (readRight k p l q).obj (sheaf N M) ⟶ fibre k p M :=
  (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)).inv ≫ leaveRight k p M a

variable (k : Fin 6) (p : V)

theorem commuteRight :
    KSRawGerm.act (value true k p (frame l q)) (KSProductOpen.arrow g f) ≫
      (KSRawGerm.iso (value true k p (frame l q)) (presheaf N' M')).hom =
    (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)).hom ≫
      (readRight k p l q).map (KSProductOpen.act g f) :=
  KSRawGerm.natural (value true k p (frame l q)) _ (KSProductOpen.arrow g f)

theorem reverseRight :
    (readRight k p l q).map (KSProductOpen.act g f) ≫
      (KSRawGerm.iso (value true k p (frame l q)) (presheaf N' M')).inv =
    (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)).inv ≫
      KSRawGerm.act (value true k p (frame l q)) (KSProductOpen.arrow g f) :=
  KSFixedSide.inverse (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)) (KSRawGerm.iso (value true k p (frame l q)) (presheaf N' M')) (commuteRight f g k p)

theorem returnedRight (M : KSSite.Sheaves) (h : a y=1) :
    intoRight k p M y ≫ backRight k p M a=𝟙 _ :=
  KSFixedSide.split (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)) (rawRightSame a y k p M h)

theorem intoRightNatural :
    intoRight k p M y ≫ (readRight k p l q).map (KSProductOpen.act g f) =
      KSValuation.act k p f ≫ intoRight k p M' (KSValuation.act l q g y) :=
  KSFixedSide.input (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)) (KSRawGerm.iso (value true k p (frame l q)) (presheaf N' M')) (commuteRight f g k p) (rawRightPre f g y k p)

theorem backRightNatural (e : along g a b) :
    (readRight k p l q).map (KSProductOpen.act g f) ≫ backRight k p M' b =
      backRight k p M a ≫ KSValuation.act k p f :=
  KSFixedSide.output (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)) (KSRawGerm.iso (value true k p (frame l q)) (presheaf N' M')) (reverseRight f g k p) (rawRightPost f g a b k p e)

theorem intoRightZero (M N : KSSite.Sheaves) (l : Fin 6) (q : V) :
    intoRight k p M (0 : fibre l q N) = 0 :=
  KSFixedSide.inputZero (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)) (rawRightNull k p M N l q)

theorem backRightZero (M N : KSSite.Sheaves) (l : Fin 6) (q : V) :
    backRight k p M (0 : Test l q N) = 0 :=
  KSFixedSide.outputZero (KSRawGerm.iso (value true k p (frame l q)) (presheaf N M)) (rawRightEmpty k p M N l q)

end
end KSFixedSide