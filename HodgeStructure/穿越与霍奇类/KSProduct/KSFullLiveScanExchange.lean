import KSFullLiveScanShift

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

variable [F.flip.Additive] [∀ X, (F.flip.obj X).Additive]
    [∀ (U : CochainComplex D ℤ) (K : CochainComplex C ℤ), CochainComplex.HasMapBifunctor U K F.flip]

omit [F.flip.Additive] [∀ (X : D), (F.flip.obj X).Additive] in
theorem exchange
    (t : (wrapped H).map (mapBifunctorMap f (𝟙 B) F (.up ℤ)) ≠ 0) :
    (wrapped H).map (mapBifunctorMap (𝟙 B) f F.flip (.up ℤ)) ≠ 0 := by
  intro h
  let i := mapBifunctorFlipIso A B F (.up ℤ)
  let j := mapBifunctorFlipIso A' B F (.up ℤ)
  have e : mapBifunctorMap (𝟙 B) f F.flip (.up ℤ) ≫ j.hom =
      i.hom ≫ mapBifunctorMap f (𝟙 B) F (.up ℤ) :=
    mapBifunctorFlipIso_hom_naturality f (𝟙 B) F (.up ℤ)
  apply t
  rw [←cancel_epi ((wrapped H).map i.hom),←(wrapped H).map_comp,←e,(wrapped H).map_comp,
    h,zero_comp,comp_zero]

theorem notZero {K L : CochainComplex C ℤ}
    (G : CochainComplex C ℤ ⥤ CochainComplex E ℤ) [G.CommShift ℤ] {n : ℤ}
    (a : CochainComplex.HomComplex.Cocycle K L n)
    (t : (wrapped H).map (G.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm a))≠0) :
    H.mapDerivedCategory.map (KSTotalLaw.moved G a)≠0 := by
  intro h
  apply t
  rw [←cancel_mono ((wrapped H).map ((G.commShiftIso n).hom.app L)),
    ←cancel_mono (H.mapDerivedCategory.map ((Q.commShiftIso n).hom.app (G.obj L))),
    zero_comp,zero_comp,←(wrapped H).map_comp]
  change H.mapDerivedCategory.map _ ≫ H.mapDerivedCategory.map _=0
  rw [←Functor.map_comp]
  exact h

end
end KSLiveScan