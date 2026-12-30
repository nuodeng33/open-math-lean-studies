import KSFullValuationNatural

namespace KSValuation
open CategoryTheory Opposite KSProjection KSInvariant KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSStem (coefficient)
open KSPin (R)
open TopCat.Presheaf (stalk germ)
variable (k : Fin 6) (p : V) {Ω Ψ : Domain}

def atLift : Sheaves ⥤ KSJet.Cat p where
  obj := fibre k p
  map := act k p
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨O,h,t,rfl⟩ := imageRep k p M x
    exact atGerm k p (𝟙 M) h t
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨O,h,t,rfl⟩ := imageRep k p M x
    change act k p (f ≫ g) (image k p M h t)=act k p g (act k p f (image k p M h t))
    rw [atGerm,atGerm,atGerm]
    rfl

instance additiveLift : (atLift k p).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨O,h,t,rfl⟩ := imageRep k p M x
    change act k p (f+g) (image k p M h t) =
      act k p f (image k p M h t) + act k p g (image k p M h t)
    rw [atGerm,atGerm,atGerm]
    exact map_add (germ N.val.presheaf O (planeMap k p) h).hom _ _

def forgetIso :
    atLift k p ⋙ forget₂ (KSJet.Cat p) AddCommGrpCat.{0} ≅ additive (planeMap k p) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

end
end KSValuation