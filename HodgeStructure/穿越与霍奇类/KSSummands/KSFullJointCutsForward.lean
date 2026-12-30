import KSFullJointCutsMix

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

def forward (j : Vertex) : Prop :=
  cancels (6,j) (2,j) (5,j) (0,j)
    (KSActualProduct.east D 0 j) (KSActualProduct.east D 2 j) (KSActualProduct.east D 1 j) (KSActualProduct.east D 4 j) ∧
  cancels (6,j) (2,j) (5,j) (1,j)
    (KSActualProduct.east D 0 j) (KSActualProduct.east D 3 j) (KSActualProduct.east D 1 j) (KSActualProduct.east D 5 j) ∧
  cancels (2,j) (0,j) (1,j) (3,j)
    (KSActualProduct.east D 2 j) (KSActualProduct.east D 6 j) (KSActualProduct.east D 3 j) (KSActualProduct.east D 8 j) ∧
  cancels (2,j) (0,j) (1,j) (4,j)
    (KSActualProduct.east D 2 j) (KSActualProduct.east D 7 j) (KSActualProduct.east D 3 j) (KSActualProduct.east D 9 j) ∧
  cancels (5,j) (0,j) (1,j) (3,j)
    (KSActualProduct.east D 4 j) (KSActualProduct.east D 6 j) (KSActualProduct.east D 5 j) (KSActualProduct.east D 8 j) ∧
  cancels (5,j) (0,j) (1,j) (4,j)
    (KSActualProduct.east D 4 j) (KSActualProduct.east D 7 j) (KSActualProduct.east D 5 j) (KSActualProduct.east D 9 j) ∧
  cancels (0,j) (3,j) (4,j) (7,j)
    (KSActualProduct.east D 6 j) (KSActualProduct.east D 10 j) (KSActualProduct.east D 7 j) (KSActualProduct.east D 11 j) ∧
  cancels (1,j) (3,j) (4,j) (7,j)
    (KSActualProduct.east D 8 j) (KSActualProduct.east D 10 j) (KSActualProduct.east D 9 j) (KSActualProduct.east D 11 j)

theorem forward0 (j : Vertex) :
  cancels (6,j) (2,j) (5,j) (0,j)
    (KSActualProduct.east D 0 j) (KSActualProduct.east D 2 j) (KSActualProduct.east D 1 j) (KSActualProduct.east D 4 j) := by
  apply via
  exact ((KSCrossGrid.actual D).1 j).1 false

theorem forward1 (j : Vertex) :
  cancels (6,j) (2,j) (5,j) (1,j)
    (KSActualProduct.east D 0 j) (KSActualProduct.east D 3 j) (KSActualProduct.east D 1 j) (KSActualProduct.east D 5 j) := by
  apply via
  exact ((KSCrossGrid.actual D).1 j).1 true

theorem forward2 (j : Vertex) :
  cancels (2,j) (0,j) (1,j) (3,j)
    (KSActualProduct.east D 2 j) (KSActualProduct.east D 6 j) (KSActualProduct.east D 3 j) (KSActualProduct.east D 8 j) := by
  apply via
  exact ((KSCrossGrid.actual D).1 j).2.1 false false

theorem forward3 (j : Vertex) :
  cancels (2,j) (0,j) (1,j) (4,j)
    (KSActualProduct.east D 2 j) (KSActualProduct.east D 7 j) (KSActualProduct.east D 3 j) (KSActualProduct.east D 9 j) := by
  apply via
  exact ((KSCrossGrid.actual D).1 j).2.1 false true

theorem forward4 (j : Vertex) :
  cancels (5,j) (0,j) (1,j) (3,j)
    (KSActualProduct.east D 4 j) (KSActualProduct.east D 6 j) (KSActualProduct.east D 5 j) (KSActualProduct.east D 8 j) := by
  apply via
  exact ((KSCrossGrid.actual D).1 j).2.1 true false

theorem forward5 (j : Vertex) :
  cancels (5,j) (0,j) (1,j) (4,j)
    (KSActualProduct.east D 4 j) (KSActualProduct.east D 7 j) (KSActualProduct.east D 5 j) (KSActualProduct.east D 9 j) := by
  apply via
  exact ((KSCrossGrid.actual D).1 j).2.1 true true

theorem forward6 (j : Vertex) :
  cancels (0,j) (3,j) (4,j) (7,j)
    (KSActualProduct.east D 6 j) (KSActualProduct.east D 10 j) (KSActualProduct.east D 7 j) (KSActualProduct.east D 11 j) := by
  apply via
  exact ((KSCrossGrid.actual D).1 j).2.2 false

theorem forward7 (j : Vertex) :
  cancels (1,j) (3,j) (4,j) (7,j)
    (KSActualProduct.east D 8 j) (KSActualProduct.east D 10 j) (KSActualProduct.east D 9 j) (KSActualProduct.east D 11 j) := by
  apply via
  exact ((KSCrossGrid.actual D).1 j).2.2 true

theorem forwardValid (j : Vertex) : forward D j :=
  ⟨forward0 D j,forward1 D j,forward2 D j,forward3 D j,forward4 D j,forward5 D j,forward6 D j,forward7 D j⟩

end
end KSJointCuts