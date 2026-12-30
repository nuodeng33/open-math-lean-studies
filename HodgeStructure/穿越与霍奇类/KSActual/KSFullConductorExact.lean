import KSFullConductorShift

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

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem kill (e : KSJet.represented α=0) : Q.map (Cocycle.equivHomShift.symm α)=0 := by
  rw [←cancel_mono ((Q.commShiftIso n).hom.app L),zero_comp]
  exact e

theorem sendZero {Y : CochainComplex A ℤ} {g : K ⟶ Y} (h : Q.map g=0) :
    Q.map ((F.mapHomologicalComplex (.up ℤ)).map g)=0 := by
  rw [←cancel_epi (F.mapDerivedCategoryFactors.hom.app K),
    ←Functor.mapDerivedCategoryFactors_hom_naturality,h,Functor.map_zero,zero_comp,comp_zero]

theorem shiftedZero (e : KSJet.represented α=0) :
    Q.map (ShiftedHom.map (Cocycle.equivHomShift.symm α)
      (F.mapHomologicalComplex (.up ℤ)))=0 := by
  rw [ShiftedHom.map,Functor.map_comp,sendZero F (kill α e),zero_comp]

theorem reflected
    (h : ∀ i : ℤ, a.hom.f i ≫ F.map ((α : Cochain K L n).v i (i+n) rfl) =
      (β : Cochain M N n).v i (i+n) rfl ≫ b.hom.f (i+n))
    (e : KSJet.represented α=0) : KSJet.represented β=0 := by
  have s := congrArg Q.map (compare F a b α β h)
  rw [Functor.map_comp,shiftedZero F α e,comp_zero,Functor.map_comp] at s
  have z : Q.map (Cocycle.equivHomShift.symm β)=0 := by
    rw [←cancel_mono (Q.map (b.hom⟦n⟧')),zero_comp]
    exact s.symm
  rw [KSJet.represented,CohomologyClass.toShiftedHom_mk,ShiftedHom.map,z,zero_comp]

end
end KSConductor