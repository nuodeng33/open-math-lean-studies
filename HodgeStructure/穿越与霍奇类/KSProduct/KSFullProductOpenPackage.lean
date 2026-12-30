import KSFullProductOpenSmaller

namespace KSProductOpen
open CategoryTheory Opposite KSOctet KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

variable (M N : KSSite.Sheaves) {Ω Ψ : Opened}

def additive : space.Presheaf AddCommGrpCat.{0} where
  obj O := AddCommGrpCat.of (level M N (unop O))
  map f := AddCommGrpCat.ofHom (narrower M N f.unop.le).toAddMonoidHom
  map_id O := by
    apply AddCommGrpCat.hom_ext
    exact AddMonoidHom.ext (narrowSelf M N (unop O))
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    exact AddMonoidHom.ext (fun x => (narrowTwice M N g.unop.le f.unop.le x).symm)

def presheaf : PresheafOfModules.{0} functionsOn := by
  letI : ∀ O, Module (functionsOn.obj O) ((additive M N).obj O) :=
    fun O => inferInstanceAs (Module (functions (unop O)) (level M N (unop O)))
  exact PresheafOfModules.ofPresheaf (additive M N) (fun {_ _} f r m =>
    map_smulₛₗ (narrower M N f.unop.le) r m)

abbrev sheafify := PresheafOfModules.sheafification.{0} (R:=KSOctet.analytic)
  (𝟙 KSOctet.analytic.obj)

def sheaf : KSOctet.Sheaves := sheafify.obj (presheaf M N)

end
end KSProductOpen