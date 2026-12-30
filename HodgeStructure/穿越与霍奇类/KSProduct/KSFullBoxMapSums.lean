import KSFullBoxMapComposition

namespace KSBoxMap
open CategoryTheory Opposite KSProductOpen KSOctet KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped KSOctet KSSite
variable {M N M' N' M'' N'' : KSSite.Sheaves} {Ω : Opened}
    (f : M ⟶ M') (g : N ⟶ N') (u : M' ⟶ M'') (v : N' ⟶ N'')

theorem sumLeft (h : M ⟶ M') : arrow (f+h) g=arrow f g+arrow h g := by
  apply test
  intro W x y
  change transport (f+h) g W (word M N x y) =
    transport f g W (word M N x y)+transport h g W (word M N x y)
  rw [transportWord,transportWord,transportWord]
  exact plus _ _ (applied f false W x) (applied h false W x) (applied g true W y)

theorem sumRight (h : N ⟶ N') : arrow f (g+h)=arrow f g+arrow f h := by
  apply test
  intro W x y
  change transport f (g+h) W (word M N x y) =
    transport f g W (word M N x y)+transport f h W (word M N x y)
  rw [transportWord,transportWord,transportWord]
  exact KSBalanced.sum _ _ (applied f false W x) (applied g true W y) (applied h true W y)

instance addSheafify : sheafify.Additive :=
  sheafify.additive_of_preserves_binary_products

theorem identity (M N : KSSite.Sheaves) : act (𝟙 M) (𝟙 N)=𝟙 (sheaf M N) := by
  rw [act,idMap]
  exact sheafify.map_id _

theorem composition : act (f ≫ u) (g ≫ v) = act f g ≫ act u v := by
  rw [act,compMap]
  exact sheafify.map_comp _ _

end
end KSBoxMap