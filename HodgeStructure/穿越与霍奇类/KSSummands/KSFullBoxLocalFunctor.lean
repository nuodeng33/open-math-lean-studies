import KSFullBoxLocalRelations

namespace KSBoxLocal
open CategoryTheory KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ρ : R →+* T) (σ : S →+* T)
    {X X' X'' : ModuleCat.{0} R} {Y Y' Y'' : ModuleCat.{0} S}
    (f : X ⟶ X') (g : Y ⟶ Y') (r : X' ⟶ X'') (s : Y' ⟶ Y'')

def right (X : ModuleCat.{0} R) : ModuleCat.{0} S ⥤ ModuleCat.{0} T where
  obj := obj ρ σ X
  map g := map ρ σ (𝟙 X) g
  map_id := identity ρ σ X
  map_comp {A B C} g h := by rw [←comp,Category.id_comp]

def functor : ModuleCat.{0} R ⥤ ModuleCat.{0} S ⥤ ModuleCat.{0} T where
  obj := right ρ σ
  map {X X'} f :=
    { app := fun Y => map ρ σ f (𝟙 Y)
      naturality := by
        intro Y Y' g
        change map ρ σ (𝟙 X) g ≫ map ρ σ f (𝟙 Y')=map ρ σ f (𝟙 Y) ≫ map ρ σ (𝟙 X') g
        rw [←comp,←comp,Category.id_comp,Category.comp_id,Category.id_comp,Category.comp_id] }
  map_id X := by apply NatTrans.ext; funext Y;exact identity ρ σ X Y
  map_comp {X Y Z} f g := by
    apply NatTrans.ext; funext U
    change map ρ σ (f ≫ g) (𝟙 U)=map ρ σ f (𝟙 U) ≫ map ρ σ g (𝟙 U)
    rw [←comp,Category.id_comp]

instance additive : (functor ρ σ).Additive where
  map_add {A B} f g := by
    apply NatTrans.ext; funext Y
    exact plusFirst ρ σ f (𝟙 Y) g

instance additiveRight (X : ModuleCat.{0} R) : ((functor ρ σ).obj X).Additive where
  map_add {_ _} f g := plusSecond ρ σ (𝟙 X) f g

end
end KSBoxLocal