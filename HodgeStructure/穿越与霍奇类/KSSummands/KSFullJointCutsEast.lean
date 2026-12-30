import KSFullVisibleProductSupport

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

abbrev part (p : Node) (u : actual p) := (components p).part u

abbrev east (e : Edge) (j : Vertex) (u : actual (src e,j)) (v : actual (dst e,j)) :
    ShiftedHom (part (src e,j) u) (part (dst e,j) v) (1:ℤ) :=
  KSContact.arrow (present (src e,j)) (present (dst e,j)) (KSActualProduct.east D e j) u v

abbrev west (j : Vertex) (e : Edge) (u : actual (j,dst e)) (v : actual (j,src e)) :
    ShiftedHom (part (j,dst e) u) (part (j,src e) v) (1:ℤ) :=
  KSContact.arrow (present (j,dst e)) (present (j,src e)) (KSActualProduct.west D j e) u v

theorem eastIff (e : Edge) (j : Vertex) (u : actual (src e,j)) (v : actual (dst e,j)) :
    east D e j u v≠0 ↔ (u.val ∩ v.val).Nonempty := by
  rw [←meet _ _ u v]
  apply KSContact.criterion (present (src e,j)) (present (dst e,j)) (KSActualProduct.east D e j)
  rintro ⟨x,y⟩ t
  obtain ⟨p,rfl⟩ := KSProjection.onto 4 x
  obtain ⟨q,rfl⟩ := KSProjection.onto 5 y
  refine ⟨KSPin.R p,inferInstance,KSRealStalk.first 4 5 p q,KSProbe.pointCategory p,?_⟩
  apply KSActualProduct.detectEast
  · by_cases w : e.val<6
    · rw [activeIndex,ite_eq_left w]
      exact (positions u (join (planeMap 4 p,planeMap 5 q)) t.1).1
    rw [activeIndex,ite_eq_right w]
    exact (positions v (join (planeMap 4 p,planeMap 5 q)) t.2).1
  exact (positions u (join (planeMap 4 p,planeMap 5 q)) t.1).2

end
end KSJointCuts