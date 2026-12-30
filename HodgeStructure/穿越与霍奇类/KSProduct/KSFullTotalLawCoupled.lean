import KSFullTotalLawTransfer

namespace KSTotalLaw
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open CochainComplex.HomComplex HomologicalComplex DerivedCategory
universe u₁ v₁ u₂ v₂ u v w
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    {E : Type u} [Category.{v} E] [Abelian E] [HasDerivedCategory.{w} E]
    {K L M N : CochainComplex C ℤ}
    (G : C ⥤ D ⥤ E) [G.Additive] [∀ x, (G.obj x).Additive]
    [∀ (P : CochainComplex C ℤ) (U : CochainComplex D ℤ), CochainComplex.HasMapBifunctor P U G]

def first (U : CochainComplex D ℤ) : compatible (G.map₂CochainComplex.flip.obj U) :=
  fun _ _ _ _ h => mapBifunctorMapHomotopy₁ h (𝟙 U) G (.up ℤ)

def second (P : CochainComplex C ℤ) : compatible (G.map₂CochainComplex.obj P) :=
  fun _ _ _ _ h => mapBifunctorMapHomotopy₂ (𝟙 P) h G (.up ℤ)

theorem transverse {P U : CochainComplex D ℤ} (f : Cocycle K L 1) (g : Cocycle P U 1) :
    (show ShiftedHom (Q.obj ((G.map₂CochainComplex.obj K).obj P)) (Q.obj ((G.map₂CochainComplex.obj L).obj U)) (2:ℤ) from
      (moved (G.map₂CochainComplex.flip.obj P) f).comp
      (moved (G.map₂CochainComplex.obj L) g) (show (1:ℤ)+1=2 by decide)) +
    (show ShiftedHom (Q.obj ((G.map₂CochainComplex.obj K).obj P)) (Q.obj ((G.map₂CochainComplex.obj L).obj U)) (2:ℤ) from
      (moved (G.map₂CochainComplex.obj K) g).comp
      (moved (G.map₂CochainComplex.flip.obj U) f) (show (1:ℤ)+1=2 by decide)) = 0 := by
  simp only [moved,←ShiftedHom.map_comp,←ShiftedHom.map_add]
  rw [KSExteriorLaw.mixed,ShiftedHom.map_zero]

end
end KSTotalLaw