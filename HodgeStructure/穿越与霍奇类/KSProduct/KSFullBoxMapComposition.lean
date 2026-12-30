import KSFullProductOpenMorphism

namespace KSBoxMap
open CategoryTheory Opposite KSProductOpen KSOctet KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped KSOctet KSSite
variable {M N M' N' M'' N'' : KSSite.Sheaves} {Ω : Opened}
    (f : M ⟶ M') (g : N ⟶ N') (u : M' ⟶ M'') (v : N' ⟶ N'')

theorem test (a b : presheaf M N ⟶ presheaf M' N')
    (e : ∀ W : Opened, ∀ x : values M false W, ∀ y : values N true W,
      a.app (op W) (word M N x y)=b.app (op W) (word M N x y)) :
    a=b := by
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  let l : level M N (unop O) →ₗ[functions (unop O)] level M' N' (unop O) :=
    (a.app O).hom
  let r : level M N (unop O) →ₗ[functions (unop O)] level M' N' (unop O) :=
    (b.app O).hom
  exact KSBalanced.unique _ _ _ l r (e (unop O))

theorem idMap (M N : KSSite.Sheaves) : arrow (𝟙 M) (𝟙 N)=𝟙 (presheaf M N) := by
  apply test
  intro W x y
  exact transportWord (𝟙 M) (𝟙 N) x y

theorem compMap : arrow (f ≫ u) (g ≫ v) = arrow f g ≫ arrow u v := by
  apply test
  intro W x y
  change transport (f ≫ u) (g ≫ v) W (word M N x y) =
    transport u v W (transport f g W (word M N x y))
  rw [transportWord,transportWord,transportWord]
  rfl

end
end KSBoxMap