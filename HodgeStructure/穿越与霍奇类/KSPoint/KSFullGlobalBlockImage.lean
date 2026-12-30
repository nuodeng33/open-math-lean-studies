import KSFullGlobalBlockRefinement

namespace KSGlobalBlock
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive KSFragment
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    {X Y Z W : C}
variable (R : Pieces X I) (S : Pieces Y J)

universe u' v'
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

def direct (F : C ⥤ D) [F.Additive] (A : I → C) [HasBiproduct A] :
    Pieces (F.obj (⨁ A)) I where
  part i := F.obj (A i)
  put i := F.map (biproduct.ι A i)
  get i := F.map (biproduct.π A i)
  same i := by rw [←Functor.map_comp,biproduct.ι_π_self,CategoryTheory.Functor.map_id]
  other i j h := by rw [←Functor.map_comp,biproduct.ι_π_ne _ h,Functor.map_zero]
  full := KSOnePart.total F A

end
end KSGlobalBlock