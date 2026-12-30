import KSFullSheafEdges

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

variable {S : Model X} {T : Model Y} {A : Weight X} {G : Weight Y}
    {D : V → X →+ X} {E : V → Y →+ Y} {F H : V → X →+ Y} {K : V → Prop}

def family (S : Model X) (T : Model Y) (A : Weight X) (G : Weight Y)
    (D : V → X →+ X) (E : V → Y →+ Y) (F H : V → X →+ Y) :=
  ∃ q, KSSections.Map S T A G 1 q ∧ ∀ z, KSLane.between (D z) (E z) (F z) (H z) (q z)

open KSPlane (grid)
variable [FiniteDimensional ℂ Z] {U : KSDeck.System Z} {P Q : (grid Z).Total}
    {k : V → (grid Z).Total → X →+ Y}

theorem licensed (e : KSPorts.verified (U:=U) P Q D E K F H k)
    (f : KSFlow.allowed A G k) (m : ∀ J, (grid Z).hom 3 J → Morph S T (fun z => k z J)) :
    family S T A G D E F H := by
  obtain ⟨J,h,_,w⟩ := KSFlow.retained e f
  exact ⟨_,⟨m J h,fun z => (w z).1⟩,fun z => (w z).2⟩

end
end KSSheaf