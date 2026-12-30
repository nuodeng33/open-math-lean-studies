import KSFullChannelSpecific

namespace KSFlow
open KSWeighted KSSlot KSChannel
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Lift grid reset nerve)
open KSBlock (data defaultD)
open KSSingle (move)
open KSLevel (Hom Weight)
open KSRidge (Diagram left right r last pre post pairHom betweenCharts)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

def related (A : Weight X) (B : Weight Y) (D : V → X →+ X) (E : V → Y →+ Y)
    (F G : V → X →+ Y) :=
  ∃ H : V → X →+ Y, ∀ z, Hom A B 1 (H z) ∧ KSLane.between (D z) (E z) (F z) (G z) (H z)

variable [FiniteDimensional ℂ Z] {U : KSDeck.System Z} {P Q : (grid Z).Total}
    {D : V → X →+ X} {E : V → Y →+ Y} {K : V → Prop} {F G : V → X →+ Y}
    {A : Weight X} {B : Weight Y} {H : V → (grid Z).Total → X →+ Y}

def allowed (A : Weight X) (B : Weight Y) (H : V → (grid Z).Total → X →+ Y) :=
  ∀ z J, (grid Z).hom 3 J → Hom A B 1 (H z J)

theorem lift (h : KSPorts.verified (U:=U) P Q D E K F G H)
    (u : allowed A B H) : related A B D E F G := by
  obtain ⟨J,q,_,p⟩ := h.2
  exact ⟨fun z => H z J,fun z => ⟨u z J q,p z⟩⟩

theorem retained (h : KSPorts.verified (U:=U) P Q D E K F G H)
    (u : allowed A B H) :
    ∃ J : (grid Z).Total, (grid Z).hom 3 J ∧ (nerve U.data).cech.D J=P-Q ∧
      ∀ z, Hom A B 1 (H z J) ∧ KSLane.between (D z) (E z) (F z) (G z) (H z J) := by
  obtain ⟨J,q,e,p⟩ := h.2
  exact ⟨J,q,e,fun z => ⟨u z J q,p z⟩⟩

end
end KSFlow