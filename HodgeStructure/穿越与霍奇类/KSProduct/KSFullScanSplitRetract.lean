import KSFullScanSplitCochains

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

theorem rightInverse : into A r ≫ out A r=𝟙 _ := by
  apply Hom.ext
  funext n
  change (r.includeAt (A.X n) ≫ H.map (inc F A B n)) ≫
    H.map (project F A B n) ≫ r.readAt (A.X n)=𝟙 _
  rw [assoc,←assoc (H.map _),←Functor.map_comp,KSScanRow.split,CategoryTheory.Functor.map_id,
    id_comp,r.recovered]

variable {A} {A' : CochainComplex C ℤ} (f : A ⟶ A')

theorem lift :
    into A r ≫ (H.mapHomologicalComplex (.up ℤ)).map (changeFirst F B f) =
      (P.mapHomologicalComplex (.up ℤ)).map f ≫ into A' r := by
  apply Hom.ext
  funext n
  change (r.includeAt (A.X n) ≫ H.map (inc F A B n)) ≫
      H.map ((changeFirst F B f).f n) =
    P.map (f.f n) ≫ r.includeAt (A'.X n) ≫ H.map (inc F A' B n)
  rw [assoc,←Functor.map_comp,KSScanRow.natural,Functor.map_comp,←assoc,r.naturalIn,assoc]

theorem recovers :
    into A r ≫ (H.mapHomologicalComplex (.up ℤ)).map (changeFirst F B f) ≫ out A' r =
      (P.mapHomologicalComplex (.up ℤ)).map f := by
  rw [←assoc,lift,assoc,rightInverse,comp_id]

end
end KSScanSplit