import KSFullScanRowNaturality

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

/-- A splitting on the zeroth term of the fixed factor, compatible
with its incoming and outgoing differentials and natural in the free factor. -/
structure AtZero where
  includeAt : ∀ X, P.obj X ⟶ H.obj ((F.obj X).obj (B.X 0))
  readAt : ∀ X, H.obj ((F.obj X).obj (B.X 0)) ⟶ P.obj X
  recovered : ∀ X, includeAt X ≫ readAt X=𝟙 _
  naturalIn : ∀ {X Y} (f : X ⟶ Y),
    includeAt X ≫ H.map ((F.map f).app (B.X 0))=P.map f ≫ includeAt Y
  naturalOut : ∀ {X Y} (f : X ⟶ Y),
    H.map ((F.map f).app (B.X 0)) ≫ readAt Y=readAt X ≫ P.map f
  closed : ∀ X, includeAt X ≫ H.map ((F.obj X).map (B.d 0 1))=0
  kills : ∀ X, H.map ((F.obj X).map (B.d (-1) 0)) ≫ readAt X=0

end
end KSScanSplit