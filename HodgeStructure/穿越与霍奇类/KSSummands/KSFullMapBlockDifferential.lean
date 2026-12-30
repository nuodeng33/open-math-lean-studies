import KSFullMapBlockLevel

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

def coherent :=
  (∀ i j, across G U V i j ≫ (σ (i+1) j).hom =
    (σ i j).hom ≫ H.map (across F A B i j)) ∧
  (∀ i j, upper G U V i j ≫ (σ i (j+1)).hom =
    (σ i j).hom ≫ H.map (upper F A B i j))

theorem commutes (h : coherent F G H A B U V σ) (n : ℤ) :
    (level F G H A B U V σ n).hom ≫ H.map ((total F A B).d n (n+1)) =
    (total G U V).d n (n+1) ≫ (level F G H A B U V σ (n+1)).hom := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j he
  change i+j=n at he
  change enter G U V i j n he ≫ _ = enter G U V i j n he ≫ _
  rw [←Category.assoc,component,Category.assoc,←Functor.map_comp,descend,
    ←Category.assoc (enter G U V i j n he),descend,add_comp,zsmul_comp,
    Functor.map_add,Functor.map_zsmul,Functor.map_comp,Functor.map_comp,comp_add,comp_zsmul,
    Category.assoc (across G U V i j),Category.assoc (upper G U V i j),
    component,component,←Category.assoc (across G U V i j),←Category.assoc (upper G U V i j),
    h.1,h.2,Category.assoc,Category.assoc]

def complexIso (h : coherent F G H A B U V σ) :
    total G U V ≅ (H.mapHomologicalComplex (.up ℤ)).obj (total F A B) :=
  HomologicalComplex.Hom.isoOfComponents (level F G H A B U V σ) (by
    intro i j e
    change i+1=j at e
    subst j
    exact commutes F G H A B U V σ h i)

end
end KSMapBlock