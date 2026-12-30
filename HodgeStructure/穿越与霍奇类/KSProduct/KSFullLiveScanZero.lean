import KSFullActiveTestRight

namespace KSLiveScan
open CategoryTheory CategoryTheory.Limits HomologicalComplex KSScanRow KSScanSplit DerivedCategory
open scoped Matrix Manifold ContDiff
noncomputable section

universe u₁ v₁ u₂ v₂ u v
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    {E : Type u} [Category.{v} E] [Abelian E]
    (F : C ⥤ D ⥤ E) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (P : CochainComplex C ℤ) (U : CochainComplex D ℤ), CochainComplex.HasMapBifunctor P U F]
    (A : CochainComplex C ℤ) (B : CochainComplex D ℤ)
    {i j n : ℤ}
universe u' v'
variable {T : Type u'} [Category.{v'} T] [Abelian T]
    (P : C ⥤ T) [P.Additive] (H : E ⥤ T) [H.Additive]
universe w w'
variable [HasDerivedCategory.{w} E] [HasDerivedCategory.{w'} T]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {A} {A' : CochainComplex C ℤ} (f : A ⟶ A')

abbrev wrapped := (Q : CochainComplex E ℤ ⥤ DerivedCategory E) ⋙ H.mapDerivedCategory

theorem downward {K L : CochainComplex E ℤ} (g : K ⟶ L) (e : (wrapped H).map g=0) :
    Q.map ((H.mapHomologicalComplex (.up ℤ)).map g)=0 := by
  change H.mapDerivedCategory.map (Q.map g)=0 at e
  rw [←cancel_epi (H.mapDerivedCategoryFactors.hom.app K),
    ←Functor.mapDerivedCategoryFactors_hom_naturality,e,zero_comp,comp_zero]

theorem upward {K L : CochainComplex E ℤ} (g : K ⟶ L)
    (e : Q.map ((H.mapHomologicalComplex (.up ℤ)).map g)=0) :
    (wrapped H).map g=0 := by
  change H.mapDerivedCategory.map (Q.map g)=0
  rw [←cancel_mono (H.mapDerivedCategoryFactors.hom.app L),
    Functor.mapDerivedCategoryFactors_hom_naturality,e,comp_zero,zero_comp]

open CategoryTheory.Preadditive

/-- A single additive readout on the entire morphism space, fixed before
any map of the moving factor has been chosen. -/
def decoder (r : AtZero F B P H) (K L : CochainComplex C ℤ) :
    ((wrapped H).obj (KSScanRow.total F K B) ⟶ (wrapped H).obj (KSScanRow.total F L B)) →+
    (Q.obj ((P.mapHomologicalComplex (.up ℤ)).obj K) ⟶
      Q.obj ((P.mapHomologicalComplex (.up ℤ)).obj L)) where
  toFun t := Q.map (into K r) ≫
    H.mapDerivedCategoryFactors.inv.app (KSScanRow.total F K B) ≫ t ≫
    H.mapDerivedCategoryFactors.hom.app (KSScanRow.total F L B) ≫ Q.map (out L r)
  map_zero' := by simp
  map_add' := by intro t u; simp only [add_comp,comp_add]

theorem restores (r : AtZero F B P H) :
    decoder F B P H r A A' ((wrapped H).map (changeFirst F B f)) =
      Q.map ((P.mapHomologicalComplex (.up ℤ)).map f) := by
  change Q.map (into A r) ≫ H.mapDerivedCategoryFactors.inv.app _ ≫
    H.mapDerivedCategory.map (Q.map (changeFirst F B f)) ≫
    H.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (out A' r) = _
  rw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc,
    Iso.inv_hom_id_app_assoc,←Functor.map_comp,←Functor.map_comp,
    recovers]

theorem reflects (r : AtZero F B P H) (g : A ⟶ A')
    (e : (wrapped H).map (changeFirst F B f) = (wrapped H).map (changeFirst F B g)) :
    Q.map ((P.mapHomologicalComplex (.up ℤ)).map f) =
      Q.map ((P.mapHomologicalComplex (.up ℤ)).map g) := by
  rw [←restores F B P H f r,←restores F B P H g r,e]

theorem criterion (r : AtZero F B P H)
    (a : Q.map ((P.mapHomologicalComplex (.up ℤ)).map f)≠0) :
    (wrapped H).map (changeFirst F B f)≠0 := by
  intro z
  apply a
  rw [←restores F B P H f r,z,map_zero]

end
end KSLiveScan