import KSFullDetectionArrows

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

def comparisons :=
  (∀ p, related (root n) (center n p) (west n false) (west n true)
    (KSSheaf.a a false) (KSSheaf.b a p false) (KSSheaf.a a true) (KSSheaf.b a p true)
    (e.1 false) (e.2.1 p false) (e.1 true) (e.2.1 p true) s) ∧
  (∀ i j, related (west n i) (east n j) (center n false) (center n true)
    (KSSheaf.b a false i) (KSSheaf.c a false j) (KSSheaf.b a true i) (KSSheaf.c a true j)
    (e.2.1 false i) (e.2.2.1 false j) (e.2.1 true i) (e.2.2.1 true j) s) ∧
  (∀ p, related (center n p) (endStage n) (east n false) (east n true)
    (KSSheaf.c a p false) (KSSheaf.d a false) (KSSheaf.c a p true) (KSSheaf.d a true)
    (e.2.2.1 p false) (e.2.2.2 false) (e.2.2.1 p true) (e.2.2.2 true) s)

theorem descendHomotopies (w : products s t L N) : comparisons n a e :=
  ⟨fun p => homotopy _ _ _ _ _ _ _ _ _ _ _ _ _ (w.1 p),
    fun i j => homotopy _ _ _ _ _ _ _ _ _ _ _ _ _ (w.2.1 i j),
    fun p => homotopy _ _ _ _ _ _ _ _ _ _ _ _ _ (w.2.2 p)⟩

end
end KSDetection