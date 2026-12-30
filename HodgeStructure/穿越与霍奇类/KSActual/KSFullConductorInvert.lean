import KSFullConductorComponents

namespace KSConductor
open CategoryTheory Opposite KSProjection KSDown KSSite KSValuation
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {Ω Ψ : Domain} {O : Open}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

open KSStem (coefficient down)
open KSPin (piece R)
variable (k : Fin 6) (p : V) (a : Stage S A X F) (b : Stage T B Y G)

theorem injective (i : ℤ) : Function.Injective (component k p a i) := by
  intro x y
  obtain ⟨O,h,r,s,rfl,rfl⟩ := KSStem.two k a x y
  rw [atSection,atSection]
  intro e
  obtain ⟨L,t,u,v,q⟩ := TopCat.Presheaf.germ_eq (term k a i).val.presheaf (planeMap k p) h h r s e
  exact (KSStem.downEqual h h r s).mpr ⟨L,u.le,v.le,t,q⟩

theorem surjective (i : ℤ) : Function.Surjective (component k p a i) := by
  intro x
  obtain ⟨O,h,r,rfl⟩ := imageRep k p (term k a i) x
  exact ⟨down k h r,atSection k p a h r⟩

def equiv (i : ℤ) : KSJet.terms p S A i ≅ (atLift k p).obj (term k a i) :=
  (LinearEquiv.ofBijective (component k p a i)
    ⟨injective k p a i,surjective k p a i⟩).toModuleIso

theorem fromGerm (h : planeMap k p ∈ Ω) (x : fixed k Ω a i) :
    (equiv k p a i).hom (down k h x)=KSValuation.image k p (term k a i) h x :=
  atSection k p a h x

end
end KSConductor