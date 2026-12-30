import KSFullBoxLocalFunctor

namespace KSBoxAt
open CategoryTheory KSRealStalk
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSValuation (atLift)
open KSProductOpen (presheaf sheaf)
open scoped KSRealStalk KSSlit KSProbe
variable (k l : Fin 6) (p q : V) {M N M' N' : KSSite.Sheaves}
    (f : M ⟶ M') (g : N ⟶ N')

abbrev coeff := scalars k l p q
abbrev actual := KSSlit.atLift (RingHom.id (coeff k l p q))
abbrev packet (M N : KSSite.Sheaves) :=
  KSBoxLocal.obj (KSRealStalk.first k l p q) (KSRealStalk.second k l p q)
    ((atLift k p).obj M) ((atLift l q).obj N)
abbrev map := KSBoxLocal.map (KSRealStalk.first k l p q) (KSRealStalk.second k l p q)
    ((atLift k p).map f) ((atLift l q).map g)

def baseIso (M N : KSSite.Sheaves) :
    packet k l p q M N ≅ raw k l p q M N :=
  (identify M N k l p q).toModuleIso

def comparison (M N : KSSite.Sheaves) :
    packet k l p q M N ≅ (actual k l p q).obj (sheaf M N) :=
  baseIso k l p q M N ≪≫
    KSRawGerm.iso (RingHom.id (coeff k l p q)) (presheaf M N)

theorem baseAction :
    map k l p q f g ≫ (baseIso k l p q M' N').hom =
      (baseIso k l p q M N).hom ≫
        KSRawGerm.act (RingHom.id (coeff k l p q)) (KSProductOpen.arrow f g) := by
  let a : box k l p q M N →ₗ[coeff k l p q] raw k l p q M' N' :=
    (map k l p q f g ≫ (baseIso k l p q M' N').hom).hom
  let b : box k l p q M N →ₗ[coeff k l p q] raw k l p q M' N' :=
    ((baseIso k l p q M N).hom ≫
      KSRawGerm.act (RingHom.id (coeff k l p q)) (KSProductOpen.arrow f g)).hom
  apply ModuleCat.hom_ext
  change a=b
  apply KSBalanced.unique
  intro x y
  change send k l p q M' N' (map k l p q f g (purePair x y)) =
    KSRawGerm.act _ (KSProductOpen.arrow f g) (send k l p q M N (purePair x y))
  have e : map k l p q f g (purePair x y) =
      purePair (KSValuation.act k p f x) (KSValuation.act l q g y) :=
    KSBoxLocal.acts _ _ _ _ x y
  erw [e,sendPair,sendPair]
  exact (KSPairPoint.transported _ f g _ _).symm

theorem stack {C : Type*} [Category C] {A B U V W Z : C} (i : A ≅ U) (j : B ≅ V)
    (r : U ≅ W) (s : V ≅ Z) {x : A ⟶ B} {y : U ⟶ V} {z : W ⟶ Z}
    (a : x ≫ j.hom=i.hom ≫ y) (b : y ≫ s.hom=r.hom ≫ z) :
    x ≫ (j ≪≫ s).hom=(i ≪≫ r).hom ≫ z := by
  rw [Iso.trans_hom,Iso.trans_hom,←Category.assoc,a,Category.assoc,b,Category.assoc]

theorem natural :
    map k l p q f g ≫ (comparison k l p q M' N').hom =
      (comparison k l p q M N).hom ≫ (actual k l p q).map (KSProductOpen.act f g) := by
  have e : KSRawGerm.act (RingHom.id (coeff k l p q)) (KSProductOpen.arrow f g) ≫
      (KSRawGerm.iso (RingHom.id (coeff k l p q)) (presheaf M' N')).hom =
    (KSRawGerm.iso (RingHom.id (coeff k l p q)) (presheaf M N)).hom ≫
      (actual k l p q).map (KSProductOpen.act f g) :=
    KSRawGerm.natural _ _ _
  exact stack (baseIso k l p q M N) (baseIso k l p q M' N')
    (KSRawGerm.iso (RingHom.id (coeff k l p q)) (presheaf M N))
    (KSRawGerm.iso (RingHom.id (coeff k l p q)) (presheaf M' N'))
    (baseAction k l p q f g) e

end
end KSBoxAt