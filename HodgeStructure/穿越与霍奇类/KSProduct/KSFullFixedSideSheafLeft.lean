import KSFullFixedSideRawRight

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

section Moving
universe w v
variable {C : Type w} [Category.{v} C] [Preadditive C] {P P' U V A B : C}
    (i : U ≅ A) (j : V ≅ B) {x : P ⟶ U} {y : P' ⟶ V} {a : U ⟶ P}
    {b : V ⟶ P'} {f : U ⟶ V} {g : A ⟶ B} {h : P ⟶ P'}

omit [Preadditive C] in
theorem inverse (e : f ≫ j.hom = i.hom ≫ g) :
    g ≫ j.inv=i.inv ≫ f := by
  rw [←cancel_epi i.hom,←Category.assoc,←e,Category.assoc,Iso.hom_inv_id,Category.comp_id,
    Iso.hom_inv_id_assoc]

omit [Preadditive C] in
theorem split (e : x ≫ a=𝟙 _) :
    (x ≫ i.hom) ≫ (i.inv ≫ a)=𝟙 _ := by
  rw [Category.assoc,Iso.hom_inv_id_assoc,e]

omit [Preadditive C] in
theorem input (e : f ≫ j.hom=i.hom ≫ g) (t : x ≫ f=h ≫ y) :
    (x ≫ i.hom) ≫ g=h ≫ (y ≫ j.hom) := by
  rw [Category.assoc,←e,←Category.assoc,t,Category.assoc]

omit [Preadditive C] in
theorem output (e : g ≫ j.inv=i.inv ≫ f) (t : f ≫ b=a ≫ h) :
    g ≫ (j.inv ≫ b)=(i.inv ≫ a) ≫ h := by
  rw [←Category.assoc,e,Category.assoc,t,Category.assoc]

theorem inputZero (e : x=0) : x ≫ i.hom=0 := by rw [e,zero_comp]
theorem outputZero (e : a=0) : i.inv ≫ a=0 := by rw [e,comp_zero]

end Moving

abbrev readLeft (k : Fin 6) (p : V) (l : Fin 6) (q : V) :=
  KSSlit.atLift (value false k p (frame l q))

def intoLeft (k : Fin 6) (p : V) (M : KSSite.Sheaves) (y : fibre l q N) :
    fibre k p M ⟶ (readLeft k p l q).obj (sheaf M N) :=
  enterLeft k p M y ≫ (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)).hom

def backLeft (k : Fin 6) (p : V) (M : KSSite.Sheaves) (a : Test l q N) :
    (readLeft k p l q).obj (sheaf M N) ⟶ fibre k p M :=
  (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)).inv ≫ leaveLeft k p M a

variable (k : Fin 6) (p : V)

theorem commuteLeft :
    KSRawGerm.act (value false k p (frame l q)) (KSProductOpen.arrow f g) ≫
      (KSRawGerm.iso (value false k p (frame l q)) (presheaf M' N')).hom =
    (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)).hom ≫
      (readLeft k p l q).map (KSProductOpen.act f g) :=
  KSRawGerm.natural (value false k p (frame l q)) _ (KSProductOpen.arrow f g)

theorem reverseLeft :
    (readLeft k p l q).map (KSProductOpen.act f g) ≫
      (KSRawGerm.iso (value false k p (frame l q)) (presheaf M' N')).inv =
    (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)).inv ≫
      KSRawGerm.act (value false k p (frame l q)) (KSProductOpen.arrow f g) :=
  KSFixedSide.inverse (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)) (KSRawGerm.iso (value false k p (frame l q)) (presheaf M' N')) (commuteLeft f g k p)

theorem returnedLeft (M : KSSite.Sheaves) (h : a y=1) :
    intoLeft k p M y ≫ backLeft k p M a=𝟙 _ :=
  KSFixedSide.split (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)) (rawLeftSame a y k p M h)

theorem intoLeftNatural :
    intoLeft k p M y ≫ (readLeft k p l q).map (KSProductOpen.act f g) =
      KSValuation.act k p f ≫ intoLeft k p M' (KSValuation.act l q g y) :=
  KSFixedSide.input (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)) (KSRawGerm.iso (value false k p (frame l q)) (presheaf M' N')) (commuteLeft f g k p) (rawLeftPre f g y k p)

theorem backLeftNatural (e : along g a b) :
    (readLeft k p l q).map (KSProductOpen.act f g) ≫ backLeft k p M' b =
      backLeft k p M a ≫ KSValuation.act k p f :=
  KSFixedSide.output (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)) (KSRawGerm.iso (value false k p (frame l q)) (presheaf M' N')) (reverseLeft f g k p) (rawLeftPost f g a b k p e)

theorem intoLeftZero (M N : KSSite.Sheaves) (l : Fin 6) (q : V) :
    intoLeft k p M (0 : fibre l q N) = 0 :=
  KSFixedSide.inputZero (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)) (rawLeftNull k p M N l q)

theorem backLeftZero (M N : KSSite.Sheaves) (l : Fin 6) (q : V) :
    backLeft k p M (0 : Test l q N) = 0 :=
  KSFixedSide.outputZero (KSRawGerm.iso (value false k p (frame l q)) (presheaf M N)) (rawLeftEmpty k p M N l q)

end
end KSFixedSide