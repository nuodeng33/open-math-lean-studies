import KSFullFragmentArrow

namespace KSFragment
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {X Y Z W : C}
variable [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive] {a b c : ℤ}
    (R : Pieces X I) (S : Pieces Y J) (T : Pieces Z K) (U : Pieces W L)
    (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (h : b+a=c)

theorem matrix (i : I) (k : K) :
    (∑ j, (cell R S f i j).comp (cell S T g j k) h)=cell R T (f.comp g h) i k := by
  simp_rw [contribution]
  rw [←map_sum,S.full]
  simp only [sandwich,AddMonoidHom.coe_mk,ZeroHom.coe_mk,CategoryTheory.Functor.map_id,
    Category.id_comp,cell,ShiftedHom.comp,Category.assoc]

theorem preserves (r : ShiftedHom X W a) (s : ShiftedHom W Z b)
    (e : f.comp g h + r.comp s h=0) (i : I) (k : K) :
    (∑ j, (cell R S f i j).comp (cell S T g j k) h) +
      (∑ l, (cell R U r i l).comp (cell U T s l k) h) = 0 := by
  rw [matrix,matrix,←cellAdd,e,cellZero]

omit [∀ (i : ℤ), (shiftFunctor C i).Additive] in
theorem recover (j : J) (i : I) :
    R.get i ≫ cell R S f i j ≫ (S.put j)⟦a⟧' =
      R.projector i ≫ f ≫ (S.projector j)⟦a⟧' := by
  simp only [cell,Pieces.projector,Category.assoc,Functor.map_comp]

theorem rebuild : ∑ i, ∑ j, R.get i ≫ cell R S f i j ≫ (S.put j)⟦a⟧'=f := by
  simp_rw [recover,←comp_sum,←Functor.map_sum,S.complete,CategoryTheory.Functor.map_id,
    Category.comp_id]
  rw [←sum_comp,R.complete,Category.id_comp]

end
end KSFragment