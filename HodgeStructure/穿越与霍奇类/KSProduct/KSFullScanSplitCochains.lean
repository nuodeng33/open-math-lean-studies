import KSFullScanSplitInterface

namespace KSScanSplit
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex KSScanRow
open scoped Matrix Manifold ContDiff
noncomputable section

universe u₁ v₁ u₂ v₂ u v
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    {E : Type u} [Category.{v} E] [Preadditive E]
    (F : C ⥤ D ⥤ E) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (P : CochainComplex C ℤ) (U : CochainComplex D ℤ), CochainComplex.HasMapBifunctor P U F]
    (A : CochainComplex C ℤ) (B : CochainComplex D ℤ)
    {i j n : ℤ}
universe u' v'
variable {T : Type u'} [Category.{v'} T] [Preadditive T]
    (P : C ⥤ T) [P.Additive] (H : E ⥤ T) [H.Additive]
variable {F B P H} (r : AtZero F B P H)
open Category

def into : (P.mapHomologicalComplex (.up ℤ)).obj A ⟶
    (H.mapHomologicalComplex (.up ℤ)).obj (total F A B) where
  f n := r.includeAt (A.X n) ≫ H.map (inc F A B n)
  comm' := by
    intro n m h
    change n+1=m at h
    subst m
    symm
    change P.map (A.d n (n+1)) ≫ r.includeAt _ ≫ H.map (inc F A B (n+1)) =
      (r.includeAt _ ≫ H.map (inc F A B n)) ≫ H.map ((total F A B).d n (n+1))
    rw [assoc,←Functor.map_comp,incD,Functor.map_add,Functor.map_zsmul,
      Functor.map_comp,Functor.map_comp,comp_add,comp_zsmul,←assoc,←assoc,
      ←assoc,across,upper,r.naturalIn]
    erw [r.closed,zero_comp,smul_zero,add_zero]

def out : (H.mapHomologicalComplex (.up ℤ)).obj (total F A B) ⟶
    (P.mapHomologicalComplex (.up ℤ)).obj A where
  f n := H.map (project F A B n) ≫ r.readAt (A.X n)
  comm' := by
    intro n m h
    change n+1=m at h
    subst m
    symm
    change H.map ((total F A B).d n (n+1)) ≫ H.map (project F A B (n+1)) ≫ r.readAt _ =
      (H.map (project F A B n) ≫ r.readAt _) ≫ P.map (A.d n (n+1))
    rw [←assoc,←Functor.map_comp,projectD,Functor.map_add,Functor.map_zsmul,
      Functor.map_comp,Functor.map_comp,add_comp,zsmul_comp,assoc,assoc,
      across,upper,r.naturalOut]
    erw [r.kills,comp_zero,smul_zero,add_zero,assoc]

end
end KSScanSplit