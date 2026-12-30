import KSFullConductorNaturality

namespace KSConductor
open CategoryTheory
open scoped Matrix Manifold ContDiff
noncomputable section

open CochainComplex.HomComplex DerivedCategory CategoryTheory.Limits
universe u v w u' v' w'
variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
    {K L : CochainComplex A ℤ} {M N : CochainComplex B ℤ} {n : ℤ}
    (F : A ⥤ B) [F.Additive]
    (a : M ≅ (F.mapHomologicalComplex (.up ℤ)).obj K)
    (b : N ≅ (F.mapHomologicalComplex (.up ℤ)).obj L)
    (α : Cocycle K L n) (β : Cocycle M N n)

theorem shiftAt (i : ℤ) :
    (Cocycle.equivHomShift.symm α).f i = (α : Cochain K L n).v i (i+n) rfl := by
  change (α : Cochain K L n).v i (i+n) rfl ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem compare
    (h : ∀ i : ℤ, a.hom.f i ≫ F.map ((α : Cochain K L n).v i (i+n) rfl) =
      (β : Cochain M N n).v i (i+n) rfl ≫ b.hom.f (i+n)) :
    a.hom ≫ ShiftedHom.map (Cocycle.equivHomShift.symm α)
      (F.mapHomologicalComplex (.up ℤ)) =
      Cocycle.equivHomShift.symm β ≫ b.hom⟦n⟧' := by
  apply HomologicalComplex.Hom.ext
  funext i
  change a.hom.f i ≫ F.map ((Cocycle.equivHomShift.symm α).f i) ≫ 𝟙 _ =
      (Cocycle.equivHomShift.symm β).f i ≫ b.hom.f (i+n)
  rw [Category.comp_id,shiftAt,shiftAt,h]

end
end KSConductor