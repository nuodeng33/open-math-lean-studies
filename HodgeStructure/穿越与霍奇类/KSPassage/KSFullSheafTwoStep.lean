import KSFullSheafCanonical

namespace KSSheaf
open KSRegular KSSections
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6) (i : Bool)

variable {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {S : Model X} {T : Model Y} {U : Model Z} {W : Model Q}
    {A : Weight X} {G : Weight Y} {B : Weight Z} {C : Weight Q}
    {D : V → X →+ X} {E : V → Y →+ Y}
    (a : KSSections.Complex S A D) (b : KSSections.Complex T G E)
    {f : V → X →+ Z} {g : V → Z →+ Y} {k : V → X →+ Q} {l : V → Q →+ Y}
    (p : KSSections.Map S U A B 1 f) (q : KSSections.Map U T B G 1 g)
    (u : KSSections.Map S W A C 1 k) (v : KSSections.Map W T C G 1 l)

def agrees :=
  ∃ F, ∃ h : KSSections.Map S T A G 1 F, ∀ O i,
    (boundary b O (i+1)).comp (send h O i) +
      (send h O (i+1)).comp (boundary a O i) =
    (send q O (i+1)).comp (send p O i) -
      (send v O (i+1)).comp (send u O i)

theorem compared (e : family S T A G D E (fun z => (g z).comp (f z))
    (fun z => (l z).comp (k z))) : agrees a b p q u v := by
  obtain ⟨F,w,r⟩ := e
  exact ⟨F,w,KSSections.homotopy a b p q u v w r⟩

end
end KSSheaf