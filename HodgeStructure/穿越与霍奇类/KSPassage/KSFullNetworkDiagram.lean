import KSFullTransitionCross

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

structure Nodes (X Y Z : Type) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  west : Bool → Transport (B X)
  center : Bool → Transport (P Y)
  east : Bool → Transport (C Z)

def regular (N : Nodes X Y Z) :=
  Valid (simple R) beginAt r source ∧
  (∀ i, Valid (simple (B X)) (input X) (left X i) (N.west i)) ∧
  (∀ p, Valid (simple (P Y)) (mid Y) (fun _ => defaultD Y) (N.center p)) ∧
  (∀ j, Valid (each Period (singleBar Z)) (output Z) (right s t Z j) (N.east j)) ∧
  Valid (each Γ stage) endAt (last s t) (rebase s t target)

def compatible (N : Nodes X Y Z) (L : Diagram X Y Z) :=
  (∀ i, intertwines source (N.west i) (L.a i)) ∧
  (∀ p i, intertwines (N.west i) (N.center p) (L.b p i)) ∧
  (∀ p j, intertwines (N.center p) (N.east j) (L.c p j)) ∧
  (∀ j, intertwines (N.east j) (rebase s t target) (L.d j))

end
end KSNetwork