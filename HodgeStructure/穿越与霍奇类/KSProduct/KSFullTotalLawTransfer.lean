import KSFullTotalLawFunctor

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

theorem congruent (u : compatible F) {n : ℤ} {f g : Cocycle K L n}
    (h : CohomologyClass.mk f=CohomologyClass.mk g) : moved F f=moved F g := by
  have a := congrArg CohomologyClass.toHom h
  rw [CohomologyClass.toHom_mk,CohomologyClass.toHom_mk] at a
  have v := u (HomotopyCategory.homotopyOfEq _ _ a)
  have q := Q_map_eq_of_homotopy E v
  rw [moved,moved,ShiftedHom.map,ShiftedHom.map,ShiftedHom.map,ShiftedHom.map,
    Functor.map_comp,q,Functor.map_comp]

theorem equality (u : compatible F) (f : Cocycle K L 1) (g : Cocycle L N 1)
    (f' : Cocycle K M 1) (g' : Cocycle M N 1)
    (h : CohomologyClass.mk (f.comp g (show (1:ℤ)+1=2 by decide)) =
      CohomologyClass.mk (f'.comp g' (by decide))) :
    (moved F f).comp (moved F g) (show (1:ℤ)+1=2 by decide) =
      (moved F f').comp (moved F g') (by decide) := by
  rw [product,product]
  exact congruent F u h

end
end KSTotalLaw