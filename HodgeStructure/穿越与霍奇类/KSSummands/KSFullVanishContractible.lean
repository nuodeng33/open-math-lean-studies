import KSFullOffKoszulOff

namespace KSVanish
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
    {A B : CochainComplex C ℤ}

def void (A : CochainComplex C ℤ) := Nonempty (Homotopy (𝟙 A) 0)

theorem carry (e : A ≅ B) (a : void A) : void B := by
  obtain ⟨h⟩ := a
  have t := (h.compLeft e.inv).compRight e.hom
  rw [Category.comp_id,Iso.inv_hom_id,comp_zero,zero_comp] at t
  exact ⟨t⟩

universe u₁ v₁ u₂ v₂
variable {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    {E : Type u₂} [Category.{v₂} E] [Preadditive E]
    (F : C ⥤ D ⥤ E) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (P : CochainComplex C ℤ) (U : CochainComplex D ℤ), CochainComplex.HasMapBifunctor P U F]
    (P : CochainComplex C ℤ) (U : CochainComplex D ℤ)

theorem idMap : mapBifunctorMap (𝟙 P) (𝟙 U) F (.up ℤ) = 𝟙 (KSScanRow.total F P U) :=
  (F.map₂CochainComplex.obj P).map_id U

theorem zeroLeft : mapBifunctorMap (0:P ⟶ P) (𝟙 U) F (.up ℤ)=0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor.hom_ext
  intro i j h
  simp

theorem zeroRight : mapBifunctorMap (𝟙 P) (0:U ⟶ U) F (.up ℤ)=0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply mapBifunctor.hom_ext
  intro i j h
  simp

theorem left (w : void P) : void (KSScanRow.total F P U) := by
  obtain ⟨h⟩ := w
  have t := mapBifunctorMapHomotopy₁ h (𝟙 U) F (.up ℤ)
  rw [idMap,zeroLeft] at t
  exact ⟨t⟩

theorem right (w : void U) : void (KSScanRow.total F P U) := by
  obtain ⟨h⟩ := w
  have t := mapBifunctorMapHomotopy₂ (𝟙 P) h F (.up ℤ)
  rw [idMap,zeroRight] at t
  exact ⟨t⟩

end
end KSVanish