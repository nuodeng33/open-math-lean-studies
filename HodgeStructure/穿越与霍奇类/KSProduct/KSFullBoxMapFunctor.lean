import KSFullBoxMapSums

namespace KSBoxMap
open CategoryTheory Opposite KSProductOpen KSOctet KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped KSOctet KSSite
variable {M N M' N' M'' N'' : KSSite.Sheaves} {Ω : Opened}
    (f : M ⟶ M') (g : N ⟶ N') (u : M' ⟶ M'') (v : N' ⟶ N'')

def right (A : KSSite.Sheaves) : KSSite.Sheaves ⥤ KSOctet.Sheaves where
  obj B := sheaf A B
  map g := act (𝟙 A) g
  map_id := identity A
  map_comp {B C D} g h := by rw [←composition,Category.id_comp]

def functor : KSSite.Sheaves ⥤ KSSite.Sheaves ⥤ KSOctet.Sheaves where
  obj := right
  map {A A'} f :=
    { app := fun B => act f (𝟙 B)
      naturality := by
        intro B B' g
        change act (𝟙 A) g ≫ act f (𝟙 B')=act f (𝟙 B) ≫ act (𝟙 A') g
        rw [←composition,←composition,Category.id_comp,Category.comp_id,Category.id_comp,
          Category.comp_id] }
  map_id A := by apply NatTrans.ext; funext B; exact identity A B
  map_comp {A B C} f g := by
    apply NatTrans.ext; funext N
    change act (f ≫ g) (𝟙 N)=act f (𝟙 N) ≫ act g (𝟙 N)
    rw [←composition,Category.id_comp]

instance additive : functor.Additive where
  map_add {A B} f g := by
    apply NatTrans.ext; funext N
    change act (f+g) (𝟙 N)=act f (𝟙 N)+act g (𝟙 N)
    rw [act,sumLeft]
    exact Functor.map_add KSProductOpen.sheafify

instance additiveRight (A : KSSite.Sheaves) : (functor.obj A).Additive where
  map_add {B C} f g := by
    change act (𝟙 A) (f+g)=act (𝟙 A) f+act (𝟙 A) g
    rw [act,sumRight]
    exact Functor.map_add KSProductOpen.sheafify

end
end KSBoxMap