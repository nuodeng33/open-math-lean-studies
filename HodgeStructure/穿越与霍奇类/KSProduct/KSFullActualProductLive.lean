import KSFullActiveEdgesRight

namespace KSActualProduct
open CategoryTheory KSCocycleRows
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
open KSCrossGrid (signedInput horizontal vertical)
open KSFixedSide (readLeft readRight)
open scoped KSSite KSOctet KSProbe KSSlit
variable (D : Tables)

abbrev east (e : Edge) (j : Vertex) :=
  KSCrossGrid.east (V:=negative (before true)) (x (D false)) e j

abbrev west (j : Vertex) (e : Edge) :=
  KSCrossGrid.west (U:=positive (before false)) (y (D true)) j e

def seenEast (p q : V) (e : Edge) (j : Vertex) :=
  (readLeft 4 p 5 q).mapDerivedCategory.map (east D e j) ≠ 0

def seenWest (p q : V) (j : Vertex) (e : Edge) :=
  (readRight 5 q 4 p).mapDerivedCategory.map (west D j e) ≠ 0

theorem detectEast (e : Edge) (j : Vertex) (p q : V)
    (h : planeMap 4 p ∈ levelSet (vertex false (activeIndex e)))
    (g : planeMap 5 q ∈ levelSet (vertex true j)) : seenEast D p q e j :=
  KSStrongProduct.first (horizontal (signedInput (x (D false)) false) e)
    (KSActiveEdges.readLeft _ (KSActiveEdges.direct (D false)) p e h)
    (KSAnchorChart.activeRight (before true) q j g)

theorem detectWest (j : Vertex) (e : Edge) (p q : V)
    (h : planeMap 4 p ∈ levelSet (vertex false j))
    (g : planeMap 5 q ∈ levelSet (vertex true (activeIndex e))) : seenWest D p q j e :=
  KSStrongProduct.second (vertical (signedInput (y (D true)) true) e)
    (KSActiveEdges.readRight _ (KSActiveEdges.dual (D true)) q e g)
    (KSAnchorChart.activeLeft (before false) p j h)

end
end KSActualProduct