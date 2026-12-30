import KSFullVanishContractible

namespace KSVanish
open CategoryTheory HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSRegular (Model)
open KSLocalMove (contracts)
open KSRealign (stable)
open scoped KSSite KSProbe KSOctet KSSlit KSRealStalk KSBoxBlock
variable {M : Type} [AddCommGroup M] [Module ℂ M] {S : Model M} {A : Weight M}
  {X : V → M →+ M} {F : KSTranslate.Transport M} {p : V}

theorem move (q : KSLocale.Axes) (a : stable S)
    (w : contracts (q.f p) S A X) : contracts p S A (X ∘ q.f) := by
  obtain ⟨G,h,c⟩ := w
  refine ⟨G ∘ q.f,⟨fun z => h.scalar _,?_⟩,KSRealign.back q c⟩
  intro n f v
  have t := KSRealign.germ a q.forward (h.ok _ (KSRealign.unroll q a v))
  exact t.congr (Filter.Eventually.of_forall fun z => by simp [q.gf])

theorem moved (τ : KSTurning.Twist) (a : stable S) (k : Fin 6)
    (u : KSDown.Stage S A X F) (h : contracts (τ.axis.f p) S A X) :
    void ((KSConductor.mapped k p).obj (KSSite.object k (KSRealign.stage τ a u))) :=
  carry (KSConductor.identify k p (KSRealign.stage τ a u))
    (KSLocalMove.contracts.gives _ (move τ.axis a h))

theorem offLeft {k l : Fin 6} {p q : V} (A B : KSCocycleRows.Row)
    (w : void ((KSConductor.mapped k p).obj A)) :
    void (((KSBoxAt.actual k l p q).mapHomologicalComplex (.up ℤ)).obj
      (KSScanRow.total KSBoxMap.functor A B)) :=
  carry (KSBoxBlock.iso k l p q A B) (left _ _ _ w)

theorem offRight {k l : Fin 6} {p q : V} (A B : KSCocycleRows.Row)
    (w : void ((KSConductor.mapped l q).obj B)) :
    void (((KSBoxAt.actual k l p q).mapHomologicalComplex (.up ℤ)).obj
      (KSScanRow.total KSBoxMap.functor A B)) :=
  carry (KSBoxBlock.iso k l p q A B) (right _ _ _ w)

end
end KSVanish