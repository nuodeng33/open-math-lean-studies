import KSFullDetectionStages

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

def edges :=
  (∀ i, chain (root n) (west n i) (KSSheaf.a a i) (e.1 i) s) ∧
  (∀ p i, chain (west n i) (center n p) (KSSheaf.b a p i) (e.2.1 p i) s) ∧
  (∀ p j, chain (center n p) (east n j) (KSSheaf.c a p j) (e.2.2.1 p j) s) ∧
  (∀ j, chain (east n j) (endStage n) (KSSheaf.d a j) (e.2.2.2 j) s)

theorem descendMaps : edges n a e :=
  ⟨fun i => odd _ _ _ _ _ (a.1.1.1 i),fun p i => odd _ _ _ _ _ (a.1.1.2.1 p i),
    fun p j => odd _ _ _ _ _ (a.1.1.2.2.1 p j),fun j => odd _ _ _ _ _ (a.1.1.2.2.2 j)⟩

end
end KSDetection