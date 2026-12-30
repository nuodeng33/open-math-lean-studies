import KSFullApertureRoofGlobal

namespace KSOnePart
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {I : Type} [Fintype I] (F : C ⥤ D) [F.Additive] (A : I → C) [HasBiproduct A]
  {X : C} (f : ∀ i, A i ⟶ X)

theorem total :
    ∑ i : I, F.map (biproduct.π A i) ≫ F.map (biproduct.ι A i) = 𝟙 (F.obj (⨁ A)) := by
  simp only [←Functor.map_comp,←Functor.map_sum,biproduct.total,CategoryTheory.Functor.map_id]

omit [Fintype I] [F.Additive] in
theorem erased (i : I) (t : IsZero (F.obj (A i))) :
    F.map (biproduct.π A i) ≫ F.map (biproduct.ι A i)=0 := by
  rw [t.eq_of_src (F.map (biproduct.ι A i)) 0,comp_zero]

theorem sole (i : I) (t : ∀ j, j≠i → IsZero (F.obj (A j))) :
    IsIso (F.map (biproduct.ι A i)) := by
  refine ⟨⟨F.map (biproduct.π A i),?_,?_⟩⟩
  · rw [←Functor.map_comp,biproduct.ι_π_self,CategoryTheory.Functor.map_id]
  have e := total F A
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => erased F A j (t j h))] at e
  exact e

theorem omitted (w : ∀ i, IsZero (F.obj (A i))) : IsZero (F.obj (⨁ A)) := by
  rw [IsZero.iff_id_eq_zero,←total F A]
  exact Finset.sum_eq_zero fun i _ => erased F A i (w i)

end
end KSOnePart