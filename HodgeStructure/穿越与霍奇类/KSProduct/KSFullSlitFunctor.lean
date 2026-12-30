import KSFullSlitArrows

namespace KSSlit
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open TopCat.Presheaf (stalk germ)
open CategoryTheory.Limits
variable {R : Type} [CommRing R] {z : space}
    (φ : R →+* Local z) {Ω Ψ : Opened}

def atLift : Sheaves ⥤ ModuleCat.{0} R where
  obj := fibre φ
  map := act φ
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨O,h,t,rfl⟩ := imageRep φ M x
    exact atGerm φ (𝟙 M) h t
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨O,h,t,rfl⟩ := imageRep φ M x
    change act φ (f ≫ g) (image φ M h t)=act φ g (act φ f (image φ M h t))
    rw [atGerm,atGerm,atGerm]
    rfl

instance additiveLift : (atLift φ).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨O,h,t,rfl⟩ := imageRep φ M x
    change act φ (f+g) (image φ M h t) =
      act φ f (image φ M h t) + act φ g (image φ M h t)
    rw [atGerm,atGerm,atGerm]
    exact map_add (germ N.val.presheaf O z h).hom _ _

def forgetIso :
    atLift φ ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} ≅ additive z :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

end
end KSSlit