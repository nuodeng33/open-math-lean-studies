import KSFullEmptyChartRight

namespace KSGeometricLocus
open CategoryTheory HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open CategoryTheory.Limits DerivedCategory
universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ)

theorem test : Q.map (𝟙 K)=0 ↔ ∀ i, K.ExactAt i := by
  constructor
  · intro h
    have a : IsIso (Q.map (0 : K ⟶ K)) := by
      rw [Functor.map_zero,←h, CategoryTheory.Functor.map_id]
      infer_instance
    have u := (isIso_Q_map_iff_quasiIso C _).mp a
    exact fun i => (KSVanishing.zeroTest K i).mp ((quasiIso_iff _).mp u i)
  intro h
  have u : QuasiIso (0:K ⟶ K) :=
    (quasiIso_iff _).mpr fun i => (KSVanishing.zeroTest K i).mpr (h i)
  have a := (isIso_Q_map_iff_quasiIso C _).mpr u
  rw [Functor.map_zero] at a
  rw [CategoryTheory.Functor.map_id,←cancel_mono (0 : Q.obj K ⟶ Q.obj K),zero_comp,
    Category.id_comp]

omit [HasDerivedCategory.{w} C] in
theorem ofVoid (h : KSVanish.void K) : ∀ i, K.ExactAt i := by
  obtain ⟨x⟩ := h
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology,IsZero.iff_id_eq_zero]
  have t := x.homologyMap_eq i
  rw [homologyMap_id,homologyMap_zero] at t
  exact t

end
end KSGeometricLocus