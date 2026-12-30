import KSFullDetectionHomotopies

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

def first (L : Diagram X Y Z) :=
  (∀ i, tested (root n) (west n i) (L.a i) id s s) ∧
  (∀ p i, tested (west n i) (center n p) (L.b p i) id s s) ∧
  (∀ p j, tested (center n p) (east n j) (L.c p j) id s t) ∧
  (∀ j, tested (east n j) (endStage n) (L.d j) id s t)

def second (L : Diagram X Y Z) (k : Bool → Bool → Fin 6) :=
  (∀ p i, tested (root n) (center n p) (L.start p i) (fun l => l+1) s s) ∧
  (∀ i j p, tested (west n i) (east n j) (L.path i j p) (fun l => l+1) s (k i j)) ∧
  (∀ p j, tested (center n p) (endStage n) (L.close p j) (fun l => l+1) s t)

theorem firstSurvives (w : KSCovering.firstOrder s t L) : first n L :=
  ⟨fun i => detected _ _ _ _ _ _ (fun z g => (w.1 z g).1 i),
    fun p i => detected _ _ _ _ _ _ (fun z g => (w.1 z g).2 p i),
    fun p j => crosses _ _ _ _ _ _ (fun z g => (w.2 z g).1 p j),
    fun j => crosses _ _ _ _ _ _ (fun z g => (w.2 z g).2 j)⟩

theorem secondSurvives (k : Bool → Bool → Fin 6) (w : KSCovering.secondOrder s t L k) :
    second n L k :=
  ⟨fun p i => detected _ _ _ _ _ _ (w.1 p i),
    fun i j p => crosses _ _ _ _ _ _ (w.2.1 i j p),
    fun p j => crosses _ _ _ _ _ _ (w.2.2 p j)⟩

end
end KSDetection