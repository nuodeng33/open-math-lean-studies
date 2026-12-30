import KSFullJoinedFinal
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.BifunctorHomotopy

namespace KSExteriorLaw
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

universe u₁ v₁ u₂ v₂ u v
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u} [Category.{v} E] [Preadditive E]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor E n).Additive]
    (F : C ⥤ D ⥤ E) [F.CommShift₂Int] {X Y : C} {U V : D}

theorem switch (A : C) (B : D) :
    ((F.obj (A⟦(1:ℤ)⟧)).commShiftIso (1:ℤ)).hom.app B ≫
      (((F.flip.obj B).commShiftIso (1:ℤ)).hom.app A)⟦(1:ℤ)⟧' =
    -(((F.flip.obj (B⟦(1:ℤ)⟧)).commShiftIso (1:ℤ)).hom.app A ≫
      (((F.obj A).commShiftIso (1:ℤ)).hom.app B)⟦(1:ℤ)⟧') := by
  rw [F.commShift₂_comm .int]
  simp [shiftComm,CommShift₂Setup.int]

end
end KSExteriorLaw