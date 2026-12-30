import KSFullFragmentCompose

namespace KSPieceMaps
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive KSPartition
open scoped Matrix Manifold ContDiff
noncomputable section

open DerivedCategory
open KSOctet (space Sheaves)
open KSRectangular (Total Ambient)
open scoped KSOctet KSRealStalk KSSlit
variable {I : Type} [Fintype I] (a : Sections I) (X : Total) (h : supported a X)

def glued : Q.obj (⨁ parts a X) ≅ Q.obj X :=
  @asIso _ _ _ _ (Q.map (assemble a X))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso Sheaves _).mpr (quasi a X h))

abbrev item (i : I) : Ambient := Q.obj (parts a X i)
def put (i : I) : item a X i ⟶ Q.obj X := Q.map (addIn a X i)
def get (i : I) : Q.obj X ⟶ item a X i :=
  (glued a X h).inv ≫ Q.map (biproduct.π (parts a X) i)

theorem desc (i : I) :
    Q.map (biproduct.ι (parts a X) i) ≫ (glued a X h).hom = put a X i := by
  change Q.map _ ≫ Q.map (biproduct.desc (addIn a X))=Q.map _
  rw [←Functor.map_comp,biproduct.ι_desc]

theorem crossed (i j : I) :
    put a X i ≫ get a X h j =
      Q.map (biproduct.ι (parts a X) i ≫ biproduct.π (parts a X) j) := by
  rw [←desc a X h i,get,Category.assoc,Iso.hom_inv_id_assoc,Functor.map_comp]

theorem matched (i : I) : put a X i ≫ get a X h i=𝟙 _ := by
  rw [crossed,biproduct.ι_π_self,CategoryTheory.Functor.map_id]

theorem separated (i j : I) (e : i≠j) : put a X i ≫ get a X h j=0 := by
  rw [crossed,biproduct.ι_π_ne _ e,Functor.map_zero]

end
end KSPieceMaps