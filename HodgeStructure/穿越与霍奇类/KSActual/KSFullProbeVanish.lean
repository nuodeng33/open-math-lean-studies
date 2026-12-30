import KSFullProbeReflect

namespace KSProbe
open CategoryTheory CategoryTheory.Limits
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


theorem emptyDerived (h : ∀ i, K.ExactAt i) : IsZero (Q.obj K) := by
  have z : QuasiIso (0 : K ⟶ K) :=
    (quasiIso_iff _).mpr (fun i => (KSVanishing.zeroTest K i).mpr (h i))
  have r : IsIso (Q.map (0 : K ⟶ K)) := inferInstance
  rw [Functor.map_zero] at r
  rw [IsZero.iff_id_eq_zero,←cancel_mono (0 : Q.obj K ⟶ Q.obj K),Category.id_comp,
    CategoryTheory.Limits.zero_comp]

theorem off (h : ∀ i, ((F.mapHomologicalComplex (.up ℤ)).obj K).ExactAt i) :
    IsZero (F.mapDerivedCategory.obj (Q.obj K)) :=
  (emptyDerived h).of_iso (F.mapDerivedCategoryFactors.app K)

end
end KSProbe