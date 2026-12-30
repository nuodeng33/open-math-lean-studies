import KSFullRealizeBoth

namespace KSCarrier
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

open Category
variable {X Y Z X' Y' Z' : C} (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    {m n d : ℤ}

def changeAlong (f : ShiftedHom X Y m) : ShiftedHom X' Y' m :=
  a.inv ≫ f ≫ b.hom⟦m⟧'

theorem retains (f : ShiftedHom X Y m) (g : ShiftedHom Y Z n) (h : n+m=d) :
    ShiftedHom.comp (changeAlong a b f) (changeAlong b c g) h =
      changeAlong a c (ShiftedHom.comp f g h) := by
  have w := (shiftFunctorAdd' C n m d h).inv.naturality c.hom
  rw [Functor.comp_map] at w
  have v {T : C} (l : Y⟦m⟧ ⟶ T) : b.hom⟦m⟧' ≫ b.inv⟦m⟧' ≫ l=l := by
    rw [←assoc,←Functor.map_comp,b.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]
  simp only [ShiftedHom.comp,changeAlong,assoc,Functor.map_comp,v,w]

theorem nonzero [HasZeroMorphisms C] (f : ShiftedHom X Y m) (h : f≠0) :
    changeAlong a b f≠0 := by
  intro e
  apply h
  rw [←cancel_epi a.inv,←cancel_mono (b.hom⟦m⟧'),assoc,comp_zero,zero_comp]
  exact e

end
end KSCarrier