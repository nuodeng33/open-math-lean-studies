import KSFullSumSwapDiagram

namespace KSMapBlock
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive KSScanRow
open scoped Matrix Manifold ContDiff
noncomputable section

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ u₆ v₆
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    {E : Type u₃} [Category.{v₃} E] [Preadditive E]
    {R : Type u₄} [Category.{v₄} R] [Preadditive R]
    {S : Type u₅} [Category.{v₅} S] [Preadditive S]
    {T : Type u₆} [Category.{v₆} T] [Preadditive T]
    (F : C ⥤ D ⥤ E) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (A : CochainComplex C ℤ) (B : CochainComplex D ℤ), CochainComplex.HasMapBifunctor A B F]
    (G : R ⥤ S ⥤ T) [G.Additive] [∀ X, (G.obj X).Additive]
    [∀ (U : CochainComplex R ℤ) (V : CochainComplex S ℤ), CochainComplex.HasMapBifunctor U V G]
    (H : E ⥤ T) [H.Additive] [∀ (I : Type), PreservesColimitsOfShape (Discrete I) H]
    (A : CochainComplex C ℤ) (B : CochainComplex D ℤ)
    (U : CochainComplex R ℤ) (V : CochainComplex S ℤ)
    (σ : ∀ i j, slot G U V i j ≅ H.obj (slot F A B i j))

abbrev grade := ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)

abbrev over := (((F.mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj A).obj B).toGradedObject

def level (n : ℤ) : (total G U V).X n ≅ H.obj ((total F A B).X n) :=
  KSSumSwap.iso (over G U V) (over F A B) grade H (fun i => σ i.1 i.2) n

omit [H.Additive] in
theorem component (i j n : ℤ) (h : i+j=n) :
    enter G U V i j n h ≫ (level F G H A B U V σ n).hom =
      (σ i j).hom ≫ H.map (enter F A B i j n h) :=
  KSSumSwap.component (over G U V) (over F A B) grade H
    (fun r => σ r.1 r.2) n (i,j) h

end
end KSMapBlock