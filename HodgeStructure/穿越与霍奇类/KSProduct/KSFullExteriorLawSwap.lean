import KSFullExteriorLawSign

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

theorem mixed (f : ShiftedHom X Y (1:ℤ)) (g : ShiftedHom U V (1:ℤ)) :
    (show ShiftedHom ((F.obj X).obj U) ((F.obj Y).obj V) (2:ℤ) from (f.map (F.flip.obj U)).comp (g.map (F.obj Y)) (show (1:ℤ)+1=2 by decide)) +
      (show ShiftedHom ((F.obj X).obj U) ((F.obj Y).obj V) (2:ℤ) from (g.map (F.obj X)).comp (f.map (F.flip.obj V)) (show (1:ℤ)+1=2 by decide)) = 0 := by
  dsimp only [ShiftedHom.comp,ShiftedHom.map]
  simp only [Functor.map_comp,Category.assoc]
  erw [NatTrans.shift_app_comm_assoc (F.flip.map g) (1:ℤ) Y,
    NatTrans.shift_app_comm_assoc (F.map f) (1:ℤ) V]
  change (F.map f).app U ≫ (F.obj (Y⟦(1:ℤ)⟧)).map g ≫ _ +
      (F.obj X).map g ≫ (F.map f).app (V⟦(1:ℤ)⟧) ≫ _ = 0
  erw [(F.map f).naturality_assoc g,←Category.assoc (((F.obj (Y⟦(1:ℤ)⟧)).commShiftIso (1:ℤ)).hom.app V),
    switch]
  simp

end
end KSExteriorLaw