import KSFullPieceMapsInverse

namespace KSPieceMaps
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive KSPartition
open scoped Matrix Manifold ContDiff
noncomputable section

open DerivedCategory
open KSOctet (space Sheaves)
open KSRectangular (Total Ambient)
open scoped KSOctet KSRealStalk KSSlit
variable {I : Type} [Fintype I] (a : Sections I) (X : Total) (h : supported a X)

theorem restore : (∑ i, get a X h i ≫ put a X i)=𝟙 _ := by
  have e : ∀ i, get a X h i ≫ put a X i =
      (glued a X h).inv ≫ Q.map (biproduct.π (parts a X) i ≫ biproduct.ι (parts a X) i) ≫
        (glued a X h).hom := by
    intro i
    rw [get,←desc a X h i,Functor.map_comp]
    simp only [Category.assoc]
  simp_rw [e,←comp_sum,←sum_comp,←Functor.map_sum]
  rw [biproduct.total,CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id]

def resolution : KSFragment.Pieces (Q.obj X) I where
  part := item a X
  put := put a X
  get := get a X h
  same := matched a X h
  other := separated a X h
  full := restore a X h

end
end KSPieceMaps