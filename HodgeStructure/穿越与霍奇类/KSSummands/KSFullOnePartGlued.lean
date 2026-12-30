import KSFullOnePartLocal

namespace KSOnePart
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {I : Type} [Fintype I] (F : C ⥤ D) [F.Additive] (A : I → C) [HasBiproduct A]
  {X : C} (f : ∀ i, A i ⟶ X)

theorem glues (i : I) (t : ∀ j, j≠i → IsZero (F.obj (A j))) (e : IsIso (F.map (f i))) :
    IsIso (F.map (biproduct.desc f)) := by
  let := sole F A i t
  have h : IsIso (F.map (biproduct.ι A i) ≫ F.map (biproduct.desc f)) := by
    rw [←Functor.map_comp,biproduct.ι_desc]
    exact e
  exact IsIso.of_isIso_comp_left (F.map (biproduct.ι A i)) _

theorem empty (h : IsZero (F.obj X)) (e : ∀ i, IsIso (F.map (f i))) :
    IsIso (F.map (biproduct.desc f)) := by
  have t : IsZero (F.obj (⨁ A)) := omitted F A
    (fun i => h.of_iso (asIso (F.map (f i))))
  exact ⟨⟨0,t.eq_of_src _ _,h.eq_of_src _ _⟩⟩

end
end KSOnePart