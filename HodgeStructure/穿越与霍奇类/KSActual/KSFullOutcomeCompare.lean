import KSFullOutcomeGraph

namespace KSOutcome
open CategoryTheory KSSite KSWorld KSDetection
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

def paired :=
  (∀ p, opening h u v p false = opening h u v p true) ∧
  (∀ i j, crossing h u v i j false = crossing h u v i j true) ∧
  (∀ p, closing h u v p false = closing h u v p true)

theorem squares (q : comparisons h u v) : paired h u v := by
  refine ⟨?_,?_,?_⟩
  · intro p
    exact KSWorld.same s (root h) (west h false) (center h p)
      (KSSheaf.a u false) (v.1 false) (u.1.1.1 false)
      (KSSheaf.b u p false) (v.2.1 p false) (u.1.1.2.1 p false)
      (west h true) (KSSheaf.a u true) (v.1 true) (u.1.1.1 true)
      (KSSheaf.b u p true) (v.2.1 p true) (u.1.1.2.1 p true) (q.1 p)
  · intro i j
    exact KSWorld.same s (west h i) (center h false) (east h j)
      (KSSheaf.b u false i) (v.2.1 false i) (u.1.1.2.1 false i)
      (KSSheaf.c u false j) (v.2.2.1 false j) (u.1.1.2.2.1 false j)
      (center h true) (KSSheaf.b u true i) (v.2.1 true i) (u.1.1.2.1 true i)
      (KSSheaf.c u true j) (v.2.2.1 true j) (u.1.1.2.2.1 true j) (q.2.1 i j)
  intro p
  exact KSWorld.same s (center h p) (east h false) (endStage h)
    (KSSheaf.c u p false) (v.2.2.1 p false) (u.1.1.2.2.1 p false)
    (KSSheaf.d u false) (v.2.2.2 false) (u.1.1.2.2.2 false)
    (east h true) (KSSheaf.c u p true) (v.2.2.1 p true) (u.1.1.2.2.1 p true)
    (KSSheaf.d u true) (v.2.2.2 true) (u.1.1.2.2.2 true) (q.2.2 p)

end
end KSOutcome