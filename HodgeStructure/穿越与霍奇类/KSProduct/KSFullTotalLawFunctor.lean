import KSFullExteriorLawSwap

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
    (F : CochainComplex C ℤ ⥤ CochainComplex E ℤ) [F.CommShift ℤ]

def compatible :=
  ∀ ⦃P U : CochainComplex C ℤ⦄ ⦃f g : P ⟶ U⦄,
    Homotopy f g → Homotopy (F.map f) (F.map g)

def moved {n : ℤ} (f : Cocycle K L n) :
    ShiftedHom (Q.obj (F.obj K)) (Q.obj (F.obj L)) n :=
  ShiftedHom.map (ShiftedHom.map (Cocycle.equivHomShift.symm f) F) Q

theorem product (f : Cocycle K L 1) (g : Cocycle L M 1) :
    (moved F f).comp (moved F g) (show (1:ℤ)+1=2 by decide) =
      moved F (f.comp g (by decide)) := by
  rw [moved,moved,moved,←ShiftedHom.map_comp,←ShiftedHom.map_comp,
    Cocycle.shiftedHomComp_equivHomShift_symm,AddEquiv.apply_symm_apply]

end
end KSTotalLaw