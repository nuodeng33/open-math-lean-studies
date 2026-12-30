import KSFullScanRowBoundary

namespace KSScanRow
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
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

variable {A} {A' : CochainComplex C ℤ} (f : A ⟶ A')

def changeFirst := mapBifunctorMap f (𝟙 B) F (.up ℤ)

theorem natural (n : ℤ) :
    inc F A B n ≫ (changeFirst F B f).f n =
    (F.map (f.f n)).app (B.X 0) ≫ inc F A' B n := by
  rw [inc,enter,changeFirst,ι_mapBifunctorMap,HomologicalComplex.id_f,
    CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

end
end KSScanRow