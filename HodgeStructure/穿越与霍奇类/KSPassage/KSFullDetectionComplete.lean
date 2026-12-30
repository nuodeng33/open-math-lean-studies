import KSFullDetectionClasses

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

variable (n : regular s t N) (a : KSSheaf.diagram s t L) (e : compatible s t N L)

def complete (k : Bool → Bool → Fin 6) :=
  edges n a e ∧ comparisons n a e ∧ first n L ∧ second n L k

theorem verified (k : Bool → Bool → Fin 6) (c : KSCovering.accepted a k)
    (w : products s t L N) : complete n a e k :=
  ⟨descendMaps n a e,descendHomotopies n a e w,
    firstSurvives n c.2.2.2.2.2.1,secondSurvives n k c.2.2.2.2.2.2⟩

open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)
open KSCovering (forward backward)
open KSLocal (Reflection)

def statement (B : KSReceipt.Tables) :=
  KSCovering.verified B ∧
  complete (directRegular _) (forward (B false)) (directEdges (B false)) Reflection.which ∧
  complete (oppositeRegular _) (backward (B true)) (oppositeEdges (B true)) KSVisible.swap

theorem checked (B : KSReceipt.Tables) : statement B :=
  have c := KSCovering.allAt B
  ⟨c, verified _ _ _ _ c.2.1 (KSNetwork.paths (B false)),
    verified _ _ _ _ c.2.2 (KSNetwork.dualPaths (B true))⟩

theorem all :
    (∀ k, IsCoveringMap (planeMap k)) ∧
    (∃ B : KSReceipt.Tables, statement B) ∧ (∀ B : KSReceipt.Tables, statement B) :=
  ⟨KSProjection.covering,KSCovering.all.1.imp (fun B _ => checked B),checked⟩

end
end KSDetection