import KSFullLineageArrows

namespace KSLineage
open KSProjection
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

open KSDetection (root west center east endStage)
variable (h : regular s t N) (u : KSSheaf.diagram s t L) (v : compatible s t N L)

def linked (p : V) :=
  baseStalk s p ∧
  (∀ i, matched s p (root h) (west h i) (KSSheaf.a u i) (v.1 i) (u.1.1.1 i)) ∧
  (∀ q i, matched s p (west h i) (center h q) (KSSheaf.b u q i) (v.2.1 q i)
    (u.1.1.2.1 q i)) ∧
  (∀ q j, matched s p (center h q) (east h j) (KSSheaf.c u q j) (v.2.2.1 q j)
    (u.1.1.2.2.1 q j)) ∧
  (∀ j, matched s p (east h j) (endStage h) (KSSheaf.d u j) (v.2.2.2 j) (u.1.1.2.2.2 j))

theorem connect (p : V) : linked h u v p :=
  ⟨rings _ _,fun _ => agree _ _ _ _ _ _ _,fun _ _ => agree _ _ _ _ _ _ _,
    fun _ _ => agree _ _ _ _ _ _ _,fun _ => agree _ _ _ _ _ _ _⟩

end
end KSLineage