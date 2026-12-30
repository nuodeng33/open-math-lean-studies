import KSFullResolveFibre

namespace KSResolve
open CategoryTheory HomologicalComplex KSRestrict
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSSite (Sheaves object)
open KSDown (Stage fixed)
open KSProjection (Domain above)
open KSValuation (atLift)
open KSConductor (mapped identify)
open Filter Topology KSPin
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}

variable (k : Fin 6) (p : V) (u : Stage S A X F) (c : ExactRead S A X q i)

theorem mappedZero (l j : ℤ) :
    ((mapped k p).obj (target k u q i)).d l j = 0 :=
  (atLift k p).map_zero _ _

theorem byLift :
    QuasiIsoAt ((mapped k p).map (augment k u c)) i := by
  rw [←quasiIsoAt_iff_comp_left (identify k p u).hom,
    quasiIsoAt_iff' _ (i-1) i (i+1) (by simp) (by simp)]
  exact quasi _ (liftTarget k p u q i) (observation k p u q i) (atTop k p u c)
    (topStalk p u c) (mappedZero k p u _ _) (mappedZero k p u _ _)
    (onto k p u q i) (imageCriterion k p u c)

theorem supported : QuasiIso (augment k u c) := by
  rw [quasiIso_iff]
  intro j
  by_cases h : j=i
  · subst j
    rw [quasiIsoAt_iff]
    apply KSEscape.exactTest k
    intro p
    exact (quasiIsoAt_iff _ i).mp (byLift k p u c)
  rw [quasiIsoAt_iff_exactAt _ _ (KSVanishing.sections k u j (c.other j h))]
  exact ExactAt.of_isZero (isZero_single_obj_X (ComplexShape.up ℤ) i _ j h)

end
end KSResolve