import KSFullJetVisible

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

def first (i : Bool) :=
  arrow source (enters i) (a h i) (h.1.1.1 i) z

def second (p i : Bool) :=
  arrow (enters i) middle (b h p i) (h.1.1.2.1 p i) z

def third (p j : Bool) :=
  arrow middle (leaves s t j) (c h p j) (h.1.1.2.2.1 p j) z

def fourth (j : Bool) :=
  arrow (leaves s t j) (target s t) (d h j) (h.1.1.2.2.2 j) z

def opening (p i : Bool) :=
  two source (enters i) middle (a h i) (h.1.1.1 i) (b h p i) (h.1.1.2.1 p i) z

def crossing (i j p : Bool) :=
  two (enters i) middle (leaves s t j) (b h p i) (h.1.1.2.1 p i)
    (c h p j) (h.1.1.2.2.1 p j) z

def closing (p j : Bool) :=
  two middle (leaves s t j) (target s t) (c h p j) (h.1.1.2.2.1 p j)
    (d h j) (h.1.1.2.2.2 j) z

def paired :=
  (∀ p, opening h z p false = opening h z p true) ∧
  (∀ i j, crossing h z i j false = crossing h z i j true) ∧
  (∀ p, closing h z p false = closing h z p true)

end
end KSLanding