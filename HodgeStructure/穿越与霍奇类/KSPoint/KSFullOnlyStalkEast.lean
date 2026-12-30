import KSFullOnlyStalkContact

namespace KSOnlyStalk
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
open KSJointCuts (stalk east west)
open KSOctet (space)

theorem hitEast (e : Edge) (j : Vertex) (u : actual (src e,j)) (v : actual (dst e,j)) (z : space)
    (t : z ∈ subset _ u ∩ subset _ v) :
    (stalk z).map (east D e j u v) ≠ 0 := by
  obtain ⟨x,y⟩ := z
  obtain ⟨p,rfl⟩ := KSProjection.onto 4 x
  obtain ⟨q,rfl⟩ := KSProjection.onto 5 y
  apply detects (KSRealStalk.first 4 5 p q)
  apply contact (present (src e,j)) (present (dst e,j)) (KSRealStalk.first 4 5 p q) (KSActualProduct.east D e j) u v t.1 t.2
  apply KSActualProduct.detectEast
  · by_cases w : e.val<6
    · rw [activeIndex,ite_eq_left w]
      exact (positions u (join (planeMap 4 p,planeMap 5 q)) t.1).1
    rw [activeIndex,ite_eq_right w]
    exact (positions v (join (planeMap 4 p,planeMap 5 q)) t.2).1
  exact (positions u (join (planeMap 4 p,planeMap 5 q)) t.1).2

end
end KSOnlyStalk