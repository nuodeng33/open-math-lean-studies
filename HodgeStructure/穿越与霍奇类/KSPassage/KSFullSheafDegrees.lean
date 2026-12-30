import KSFullFibreBoundary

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

theorem source : KSSections.Complex (simple R) beginAt r :=
  ⟨KSLocals.head,KSChannel.source⟩

theorem enters : KSSections.Complex (simple (B X)) (input X) (left X i) :=
  ⟨KSLocals.before i,KSChannel.enters i⟩

theorem middle : KSSections.Complex (simple (P Y)) (mid Y) (fun _ => defaultD Y) :=
  ⟨KSLocals.whole Y,fun _ => KSChannel.center⟩

theorem leaves :
    KSSections.Complex (each Period (singleBar Z)) (output Z) (right s t Z i) :=
  ⟨KSLocals.after s t i,KSChannel.leaves s t i⟩

theorem target : KSSections.Complex (each Γ stage) endAt (last s t) :=
  ⟨KSLocals.terminal s t,KSChannel.target s t⟩

variable {S : Model X} {T : Model Y} {A : Weight X} {G : Weight Y}
    {D : V → X →+ X} {E : V → Y →+ Y} {F : V → X →+ Y}
    (a : KSSections.Complex S A D) (b : KSSections.Complex T G E)

def acts (u : KSSections.Map S T A G 1 F) :=
  (∀ U i, (boundary b U (i+1)).comp (send u U i) +
    (send u U (i+1)).comp (boundary a U i) = 0) ∧
  ∀ {U W : Open} (h : U ≤ W) (i : ℤ) (x : degree W S A i),
    restrict h (send u W i x) = send u U i (restrict h x)

theorem actual (u : KSSections.Map S T A G 1 F)
    (h : ∀ z, KSLane.signed (D z) (E z) (F z)) : acts a b u :=
  ⟨KSSections.odd _ _ _ h,fun e _ x => KSSections.natural _ e x⟩

end
end KSSheaf