import KSFullSheafAll

namespace KSCovering
open KSSections KSSheaf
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

open KSRegular (Model simple each)
open KSRidge (here)
open KSPorts (onSupport)
open KSFibre (cannot)
variable (h : diagram s t L)

def firstOrder (s t : Fin 6) (L : Diagram X Y Z) :=
  (∀ z, onSupport s z →
    (∀ i, cannot beginAt r source (simple (B X)) (input X) (left X i) (L.a i) id z) ∧
    (∀ p i, cannot (input X) (left X i) (enters i) (simple (P Y)) (mid Y)
      (fun _ => defaultD Y) (L.b p i) id z)) ∧
  (∀ z, here s t z →
    (∀ p j, cannot (mid Y) (fun _ => defaultD Y) middle (each Period (singleBar Z))
      (output Z) (right s t Z j) (L.c p j) id z) ∧
    (∀ j, cannot (output Z) (right s t Z j) (leaves s t j) (each Γ stage)
      endAt (last s t) (L.d j) id z))

def secondOrder (s t : Fin 6) (L : Diagram X Y Z) (k : Bool → Bool → Fin 6) :=
  (∀ p i z, onSupport s z →
    cannot beginAt r source (simple (P Y)) (mid Y) (fun _ => defaultD Y)
      (L.start p i) (fun l => l+1) z) ∧
  (∀ i j p z, here s (k i j) z →
    cannot (input X) (left X i) (enters i) (each Period (singleBar Z)) (output Z)
      (right s t Z j) (L.path i j p) (fun l => l+1) z) ∧
  (∀ p j z, here s t z →
    cannot (mid Y) (fun _ => defaultD Y) middle (each Γ stage) endAt (last s t)
      (L.close p j) (fun l => l+1) z)

end
end KSCovering