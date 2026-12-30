import KSFullRestrictSheaf

namespace KSRestrict
open CategoryTheory Opposite KSProjection KSInvariant KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport)
open KSLevel (Weight)
open KSSite (space functionsOn Sheaves)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {k : Fin 6} {Ω Ψ Θ : Domain} {u : Stage S A X F} {q : V → M →ₗ[ℂ] W}
    {i : ℤ}

open KSValuation (atLift fibre imageRep atGerm)
variable (k : Fin 6) (p : V) (u : Stage S A X F) (q : V → M →ₗ[ℂ] W) (i : ℤ)

def observation : KSJet.terms p S A i ⟶ (atLift k p).obj (onSupport k u q i) :=
  (KSConductor.equiv k p u i).hom ≫ (atLift k p).map (read k u q i)

theorem onSection (h : planeMap k p ∈ Ω) (x : fixed k Ω u i) :
    observation k p u q i (KSStem.down k h x) =
    KSValuation.image k p (onSupport k u q i) h (readLinear k u q i Ω x) := by
  change (atLift k p).map (read k u q i) ((KSConductor.equiv k p u i).hom (KSStem.down k h x)) = _
  rw [KSConductor.fromGerm]
  exact atGerm k p (read k u q i) h x

theorem onto :
    Function.Surjective (observation k p u q i) := by
  intro y
  obtain ⟨Ω,h,f,rfl⟩ := imageRep k p (onSupport k u q i) y
  let g : values k u q i Ω := f
  obtain ⟨L,e,t,x,r⟩ := g.property (planeMap k p) h
  refine ⟨KSStem.down k t x,?_⟩
  rw [onSection,←show drop k u q i e g=readLinear k u q i L x from Subtype.ext r]
  exact TopCat.Presheaf.germ_res_apply (onSupport k u q i).val.presheaf (homOfLE e) _ t f

end
end KSRestrict