import KSFullBoxLocalMap

namespace KSBoxLocal
open CategoryTheory KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (ρ : R →+* T) (σ : S →+* T)
    {X X' X'' : ModuleCat.{0} R} {Y Y' Y'' : ModuleCat.{0} S}
    (f : X ⟶ X') (g : Y ⟶ Y') (r : X' ⟶ X'') (s : Y' ⟶ Y'')

theorem identity (X : ModuleCat.{0} R) (Y : ModuleCat.{0} S) :
    map ρ σ (𝟙 X) (𝟙 Y) = 𝟙 (obj ρ σ X Y) := by
  apply ext
  exact fun x y => acts ρ σ _ _ x y

theorem comp : map ρ σ (f ≫ r) (g ≫ s)=map ρ σ f g ≫ map ρ σ r s := by
  apply ext
  intro x y
  change map ρ σ (f ≫ r) (g ≫ s) (pair _ _ x y) =
    map ρ σ r s (map ρ σ f g (pair _ _ x y))
  erw [acts,acts,acts]
  rfl

theorem plusFirst (u : X ⟶ X') : map ρ σ (f+u) g=map ρ σ f g+map ρ σ u g := by
  apply ext
  intro x y
  change map ρ σ (f+u) g (pair ρ σ x y) =
    map ρ σ f g (pair ρ σ x y) + map ρ σ u g (pair ρ σ x y)
  erw [acts,acts,acts]
  exact plus ρ σ (f x) (u x) (g y)

theorem plusSecond (u : Y ⟶ Y') : map ρ σ f (g+u)=map ρ σ f g+map ρ σ f u := by
  apply ext
  intro x y
  change map ρ σ f (g+u) (pair ρ σ x y) =
    map ρ σ f g (pair ρ σ x y) + map ρ σ f u (pair ρ σ x y)
  erw [acts,acts,acts]
  exact KSBalanced.sum ρ σ (f x) (g y) (u y)

end
end KSBoxLocal