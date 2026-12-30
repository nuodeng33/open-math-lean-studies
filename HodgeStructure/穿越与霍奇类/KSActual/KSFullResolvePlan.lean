import KSFullResolveOpcycles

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

/-- All data are stated on the unreduced holomorphic coefficient modules.
The last clause is a local division problem on one common neighbourhood. -/
structure ExactRead (S : Model M) (A : Weight M) (X : V → M →+ M)
    (q : V → M →ₗ[ℂ] W) (i : ℤ) : Prop where
  descend : ∀ z x, q z (X z x)=0
  highest : ∀ z x, x ∈ A i → X z x=0
  other : ∀ j : ℤ, j≠i → ∀ p, KSCrop.solved S A X p j
  solve : ∀ (p : V) (x : V → M), defined p S A i x →
    (∀ᶠ z in 𝓝 p, q z (x z)=0) → ∃ y, defined p S A (i-1) y ∧
      ∀ᶠ z in 𝓝 p, X z (y z)=x z

variable (k : Fin 6) (u : Stage S A X F) (c : ExactRead S A X q i)

def target (k : Fin 6) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ) :=
  (HomologicalComplex.single Sheaves (ComplexShape.up ℤ) i).obj (onSupport k u q i)

include c in
theorem annihilates (j : ℤ) (h : j+1=i) :
    (object k u).d j i ≫ read k u q i=0 := by
  subst i
  rw [KSSite.diffOf k u (show j+1=j+1 from rfl)]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext z
  exact c.descend z.val (x.val.val z)

include c in
def augment : object k u ⟶ target k u q i :=
  mkHomToSingle (read k u q i) (annihilates k u c)

theorem augmentAt :
    (augment k u c).f i =
      read k u q i ≫ (singleObjXSelf (ComplexShape.up ℤ) i (onSupport k u q i)).inv :=
  mkHomToSingle_f _ _

end
end KSResolve