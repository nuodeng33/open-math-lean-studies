import KSFullJointCutsForward

namespace KSJointCuts
open CategoryTheory KSVisibleProduct
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSReceipt (Tables)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet Base Eight)
open KSSeed (before)
open KSIncidence (activeIndex positions)
open KSTag (lhs rhs actual Selection proper)
open KSGrid (Node)
open NineTable (Edge src dst)
open KSFixedSide (readLeft readRight)
open DerivedCategory
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk KSTag
variable (D : Tables)

def backward (j : Vertex) : Prop :=
  cancels (j,7) (j,3) (j,4) (j,0)
    (KSActualProduct.west D j 10) (KSActualProduct.west D j 6) (KSActualProduct.west D j 11) (KSActualProduct.west D j 7) ∧
  cancels (j,7) (j,3) (j,4) (j,1)
    (KSActualProduct.west D j 10) (KSActualProduct.west D j 8) (KSActualProduct.west D j 11) (KSActualProduct.west D j 9) ∧
  cancels (j,3) (j,0) (j,1) (j,2)
    (KSActualProduct.west D j 6) (KSActualProduct.west D j 2) (KSActualProduct.west D j 8) (KSActualProduct.west D j 3) ∧
  cancels (j,3) (j,0) (j,1) (j,5)
    (KSActualProduct.west D j 6) (KSActualProduct.west D j 4) (KSActualProduct.west D j 8) (KSActualProduct.west D j 5) ∧
  cancels (j,4) (j,0) (j,1) (j,2)
    (KSActualProduct.west D j 7) (KSActualProduct.west D j 2) (KSActualProduct.west D j 9) (KSActualProduct.west D j 3) ∧
  cancels (j,4) (j,0) (j,1) (j,5)
    (KSActualProduct.west D j 7) (KSActualProduct.west D j 4) (KSActualProduct.west D j 9) (KSActualProduct.west D j 5) ∧
  cancels (j,0) (j,2) (j,5) (j,6)
    (KSActualProduct.west D j 2) (KSActualProduct.west D j 0) (KSActualProduct.west D j 4) (KSActualProduct.west D j 1) ∧
  cancels (j,1) (j,2) (j,5) (j,6)
    (KSActualProduct.west D j 3) (KSActualProduct.west D j 0) (KSActualProduct.west D j 5) (KSActualProduct.west D j 1)

theorem backward0 (j : Vertex) :
  cancels (j,7) (j,3) (j,4) (j,0)
    (KSActualProduct.west D j 10) (KSActualProduct.west D j 6) (KSActualProduct.west D j 11) (KSActualProduct.west D j 7) := by
  apply via
  exact ((KSCrossGrid.actual D).2.1 j).1 false

theorem backward1 (j : Vertex) :
  cancels (j,7) (j,3) (j,4) (j,1)
    (KSActualProduct.west D j 10) (KSActualProduct.west D j 8) (KSActualProduct.west D j 11) (KSActualProduct.west D j 9) := by
  apply via
  exact ((KSCrossGrid.actual D).2.1 j).1 true

theorem backward2 (j : Vertex) :
  cancels (j,3) (j,0) (j,1) (j,2)
    (KSActualProduct.west D j 6) (KSActualProduct.west D j 2) (KSActualProduct.west D j 8) (KSActualProduct.west D j 3) := by
  apply via
  exact ((KSCrossGrid.actual D).2.1 j).2.1 false false

theorem backward3 (j : Vertex) :
  cancels (j,3) (j,0) (j,1) (j,5)
    (KSActualProduct.west D j 6) (KSActualProduct.west D j 4) (KSActualProduct.west D j 8) (KSActualProduct.west D j 5) := by
  apply via
  exact ((KSCrossGrid.actual D).2.1 j).2.1 false true

theorem backward4 (j : Vertex) :
  cancels (j,4) (j,0) (j,1) (j,2)
    (KSActualProduct.west D j 7) (KSActualProduct.west D j 2) (KSActualProduct.west D j 9) (KSActualProduct.west D j 3) := by
  apply via
  exact ((KSCrossGrid.actual D).2.1 j).2.1 true false

theorem backward5 (j : Vertex) :
  cancels (j,4) (j,0) (j,1) (j,5)
    (KSActualProduct.west D j 7) (KSActualProduct.west D j 4) (KSActualProduct.west D j 9) (KSActualProduct.west D j 5) := by
  apply via
  exact ((KSCrossGrid.actual D).2.1 j).2.1 true true

theorem backward6 (j : Vertex) :
  cancels (j,0) (j,2) (j,5) (j,6)
    (KSActualProduct.west D j 2) (KSActualProduct.west D j 0) (KSActualProduct.west D j 4) (KSActualProduct.west D j 1) := by
  apply via
  exact ((KSCrossGrid.actual D).2.1 j).2.2 false

theorem backward7 (j : Vertex) :
  cancels (j,1) (j,2) (j,5) (j,6)
    (KSActualProduct.west D j 3) (KSActualProduct.west D j 0) (KSActualProduct.west D j 5) (KSActualProduct.west D j 1) := by
  apply via
  exact ((KSCrossGrid.actual D).2.1 j).2.2 true

theorem backwardValid (j : Vertex) : backward D j :=
  ⟨backward0 D j,backward1 D j,backward2 D j,backward3 D j,backward4 D j,backward5 D j,backward6 D j,backward7 D j⟩

end
end KSJointCuts