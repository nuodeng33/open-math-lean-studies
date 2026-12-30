import KSFullSheafDegrees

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
variable {s t : Fin 6} {L : Diagram X Y Z}

def diagram (s t : Fin 6) (L : Diagram X Y Z) :=
  KSGraded.Proper s t L ∧ KSLifts.entire L

variable (h : diagram s t L)
include h

theorem a (i : Bool) :
    KSSections.Map (simple R) (simple (B X)) beginAt (input X) 1 (L.a i) :=
  ⟨h.2.1 i,h.1.2.1 i⟩

theorem b (p i : Bool) :
    KSSections.Map (simple (B X)) (simple (P Y)) (input X) (mid Y) 1 (L.b p i) :=
  ⟨h.2.2.1 p i,h.1.2.2.1 p i⟩

theorem c (p j : Bool) :
    KSSections.Map (simple (P Y)) (each Period (singleBar Z)) (mid Y) (output Z) 1 (L.c p j) :=
  ⟨h.2.2.2.1 p j,h.1.2.2.2.1 p j⟩

theorem d (j : Bool) :
    KSSections.Map (each Period (singleBar Z)) (each Γ stage) (output Z) endAt 1 (L.d j) :=
  ⟨h.2.2.2.2 j,h.1.2.2.2.2 j⟩

theorem allEdges :
    (∀ i, acts source (enters i) (a h i)) ∧
    (∀ p i, acts (enters i) middle (b h p i)) ∧
    (∀ p j, acts middle (leaves s t j) (c h p j)) ∧
    (∀ j, acts (leaves s t j) (target s t) (d h j)) :=
  ⟨fun i => actual _ _ _ (h.1.1.1 i),fun p i => actual _ _ _ (h.1.1.2.1 p i),
    fun p j => actual _ _ _ (h.1.1.2.2.1 p j),fun j => actual _ _ _ (h.1.1.2.2.2 j)⟩

end
end KSSheaf