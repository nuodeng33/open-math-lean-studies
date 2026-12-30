import KSFullResolvePlan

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

include c in
theorem topStalk : (KSJet.stalk u.space p).d i (i+1)=0 := by
  rw [KSJet.derivative _ _ (show i+1=i+1 from rfl)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨f,h,rfl⟩ := KSPin.present x
  change KSPin.send (KSSections.moves u.space) rfl p (mk h)=mk (allConst p S (0:A (i+1)))
  rw [sent]
  apply KSPin.eq.mpr
  filter_upwards [h] with z e
  exact c.highest _ _ e.1

include c in
theorem imageCriterion (x : KSJet.terms p S A i)
    (h : observation k p u q i x=0) :
    ∃ y : KSJet.terms p S A (i-1), (KSJet.stalk u.space p).d (i-1) i y=x := by
  obtain ⟨f,t,rfl⟩ := KSPin.present x
  obtain ⟨y,b,r⟩ := c.solve p f t (KSRestrict.kernel k p u q i t h)
  rw [KSJet.derivative u.space p (show i-1+1=i by omega)]
  refine ⟨mk b,?_⟩
  exact (sent (KSSections.moves u.space) (show i-1+1=i by omega) b).trans (KSPin.eq.mpr r)

def liftTarget (k : Fin 6) (p : V) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ) :
    ((mapped k p).obj (target k u q i)).X i ≅ (atLift k p).obj (onSupport k u q i) :=
  (atLift k p).mapIso (singleObjXSelf (ComplexShape.up ℤ) i (onSupport k u q i))

theorem atTop :
    ((identify k p u).hom ≫ (mapped k p).map (augment k u c)).f i ≫
      (liftTarget k p u q i).hom=observation k p u q i := by
  change ((KSConductor.equiv k p u i).hom ≫ (atLift k p).map ((augment k u c).f i)) ≫
    (atLift k p).map (singleObjXSelf (ComplexShape.up ℤ) i (onSupport k u q i)).hom=_
  erw [augmentAt,Category.assoc,←Functor.map_comp,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

end
end KSResolve