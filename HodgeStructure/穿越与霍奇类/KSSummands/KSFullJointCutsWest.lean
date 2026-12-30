import KSFullJointCutsEast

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

theorem westIff (j : Vertex) (e : Edge) (u : actual (j,dst e)) (v : actual (j,src e)) :
    west D j e u v≠0 ↔ (u.val ∩ v.val).Nonempty := by
  rw [←meet _ _ u v]
  apply KSContact.criterion (present (j,dst e)) (present (j,src e)) (KSActualProduct.west D j e)
  rintro ⟨x,y⟩ t
  obtain ⟨p,rfl⟩ := KSProjection.onto 4 x
  obtain ⟨q,rfl⟩ := KSProjection.onto 5 y
  refine ⟨KSPin.R q,inferInstance,KSRealStalk.second 4 5 p q,KSProbe.pointCategory q,?_⟩
  apply KSActualProduct.detectWest
  · exact (positions u (join (planeMap 4 p,planeMap 5 q)) t.1).1
  by_cases w : e.val<6
  · rw [activeIndex,ite_eq_left w]
    exact (positions v (join (planeMap 4 p,planeMap 5 q)) t.2).2
  rw [activeIndex,ite_eq_right w]
  exact (positions u (join (planeMap 4 p,planeMap 5 q)) t.1).2

inductive Live (D : Tables) : ∀ p q : Node, actual p → actual q → Prop
  | along (e : Edge) (j : Vertex) (u : actual (src e,j)) (v : actual (dst e,j))
      (h : east D e j u v≠0) : Live D (src e,j) (dst e,j) u v
  | reverse (j : Vertex) (e : Edge) (u : actual (j,dst e)) (v : actual (j,src e))
      (h : west D j e u v≠0) : Live D (j,dst e) (j,src e) u v

theorem exactGraph (p q : Node) (u : actual p) (v : actual q) :
    Live D p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  constructor
  · intro w
    cases w with
    | along e j u v h => exact ⟨.left e j,(eastIff D e j u v).mp h⟩
    | reverse j e u v h => exact ⟨.right e j,(westIff D j e u v).mp h⟩
  rintro ⟨a,h⟩
  cases a with
  | left e j => exact .along e j u v ((eastIff D e j u v).mpr h)
  | right e j => exact .reverse j e u v ((westIff D j e u v).mpr h)

def closed (W : Selection) :=
  ∀ p q u v, Live D p q u v → W p u=true → W q v=true

theorem negative (W : Selection) (h : proper W) (s : closed D W) : KSTag.sum W<0 :=
  KSTag.negative W h (fun p q e u v r => s p q u v ((exactGraph D p q u v).mpr ⟨e,r⟩))

end
end KSJointCuts