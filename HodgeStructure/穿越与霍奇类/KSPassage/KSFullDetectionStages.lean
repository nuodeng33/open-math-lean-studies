import KSFullDetectionSupports

namespace KSDetection
open KSProjection KSDown KSPatching
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
open KSRegular (Model simple each)
open KSNetwork (Nodes regular compatible products)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}

variable (n : regular s t N)
include n

theorem root : Stage (simple R) beginAt r KSTranslate.source :=
  one KSSheaf.source n.1

theorem west (i : Bool) : Stage (simple (B X)) (input X) (left X i) (N.west i) :=
  one (KSSheaf.enters i) (n.2.1 i)

theorem center (p : Bool) :
    Stage (simple (P Y)) (mid Y) (fun _ => defaultD Y) (N.center p) :=
  one KSSheaf.middle (n.2.2.1 p)

theorem east (j : Bool) :
    Stage (each Period (singleBar Z)) (output Z) (right s t Z j) (N.east j) :=
  many (KSSheaf.leaves s t j) (n.2.2.2.1 j)

theorem endStage :
    Stage (each Γ stage) endAt (last s t) (KSTranslate.rebase s t KSTranslate.target) :=
  many (KSSheaf.target s t) n.2.2.2.2

end
end KSDetection