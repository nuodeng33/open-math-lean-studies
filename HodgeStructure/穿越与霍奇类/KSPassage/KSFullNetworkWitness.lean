import KSFullNetworkReverse

namespace KSNetwork
open KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSRegular (Model simple each)
open KSChannel (beginAt endAt input mid output)
open KSBlock (singleBar stage defaultD)
open KSRidge (R B P C Diagram r left right last)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6)

open KSLevel (Weight)
open KSPlane (grid)

def pair (S : Model X) (T : Model Y) (A : Weight X) (B : Weight Y)
    (D : V → X →+ X) (E : V → Y →+ Y) (F : Transport X) (G : Transport Y)
    (u v : V → X →+ Y) :=
  ∃ H, KSSections.Map S T A B 1 H ∧ intertwines F G H ∧
    ∀ z, KSLane.between (D z) (E z) (u z) (v z) (H z)

variable {S : Model X} {T : Model Y} {A : Weight X} {B : Weight Y}
    {D : V → X →+ X} {E : V → Y →+ Y} {F : Transport X} {G : Transport Y}
    {u v : V → X →+ Y} {K : V → Prop}
    [FiniteDimensional ℂ Z] {U : KSDeck.System Z} {P Q : (grid Z).Total}
    {k : V → (grid Z).Total → X →+ Y}

theorem choose (e : KSPorts.verified (U:=U) P Q D E K u v k)
    (f : KSFlow.allowed A B k) (m : ∀ J, (grid Z).hom 3 J → KSRegular.Morph S T (fun z => k z J))
    (q : ∀ J, intertwines F G (fun z => k z J)) :
    pair S T A B D E F G u v := by
  obtain ⟨J,h,_,w⟩ := KSFlow.retained e f
  exact ⟨_,⟨m J h,fun z => (w z).1⟩,q J,fun z => (w z).2⟩

end
end KSNetwork