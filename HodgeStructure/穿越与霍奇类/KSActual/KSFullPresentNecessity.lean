import KSFullPresentZero

namespace KSPresent
open CategoryTheory CategoryTheory.Limits Filter Topology KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap surface)
open KSSite (Sheaves)
open KSBundle (Bundle geometric)
open KSValuation (atLift)
open KSConvey (Ambient vertex)
open KSProbe (seen inspect)
open scoped KSProbe KSSite
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {H : Set V} {k : Fin 6} {p : V}

open HomologicalComplex
open KSTurning (Twist)
open KSPhysical (place)

theorem emptyVertex (b : Bundle G) (i : ℤ) (h : ∀ᶠ z in 𝓝 p, z ∉ H) :
    IsZero ((inspect k p).obj (vertex k H b i)) := by
  apply KSProbe.off (atLift k p)
  intro j
  apply ExactAt.of_isZero
  change IsZero ((atLift k p).obj
    (((HomologicalComplex.single Sheaves (ComplexShape.up ℤ) i).obj (geometric k H b)).X j))
  by_cases e : j=i
  · subst j
    exact (emptyStalk b h).of_iso ((atLift k p).mapIso
      (singleObjXSelf (ComplexShape.up ℤ) i (geometric k H b)))
  exact (atLift k p).map_isZero (isZero_single_obj_X (ComplexShape.up ℤ) i _ j e)

def necessary (k : Fin 6) (X : Ambient) (H : Set V) :=
  ∀ z, ¬IsZero ((inspect k z).obj X) → z ∈ H

theorem criterion (τ : Twist) (k : Fin 6) (b : Bundle G) (i : ℤ) (h : staysOut H) :
    necessary k (place τ k H b i) (τ.axis.f ⁻¹' H) := by
  intro z t
  by_contra n
  have r : ∀ᶠ y in 𝓝 z, y ∉ τ.axis.f ⁻¹' H :=
    τ.axis.forward.continuous.continuousAt.eventually (h _ n)
  exact t (emptyVertex _ _ r)

end
end KSPresent