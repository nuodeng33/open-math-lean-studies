import KSFullLandingArrows

namespace KSLanding
open KSJet KSSheaf
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRidge (Diagram here)
open KSPorts (onSupport)
open KSNetwork (Nodes)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}
    (h : diagram s t L)

variable (z : V) [HasDerivedCategory.{1} (Cat z)]

theorem sameOpening (w : KSNetwork.products s t L N) (p : Bool) :
    opening h z p false = opening h z p true :=
  KSJet.compare source (enters false) middle
    (a h false) (h.1.1.1 false) (b h p false) (h.1.1.2.1 p false)
    (enters true) (a h true) (h.1.1.1 true) (b h p true) (h.1.1.2.1 p true)
    z (w.1 p)

theorem sameCrossing (w : KSNetwork.products s t L N) (i j : Bool) :
    crossing h z i j false = crossing h z i j true :=
  KSJet.compare (enters i) middle (leaves s t j)
    (b h false i) (h.1.1.2.1 false i) (c h false j) (h.1.1.2.2.1 false j)
    middle (b h true i) (h.1.1.2.1 true i) (c h true j) (h.1.1.2.2.1 true j)
    z (w.2.1 i j)

theorem sameClosing (w : KSNetwork.products s t L N) (p : Bool) :
    closing h z p false = closing h z p true :=
  KSJet.compare middle (leaves s t false) (target s t)
    (c h p false) (h.1.1.2.2.1 p false) (d h false) (h.1.1.2.2.2 false)
    (leaves s t true) (c h p true) (h.1.1.2.2.1 p true) (d h true) (h.1.1.2.2.2 true)
    z (w.2.2 p)

theorem commutative (w : KSNetwork.products s t L N) : paired h z :=
  ⟨sameOpening h z w,sameCrossing h z w,sameClosing h z w⟩

end
end KSLanding