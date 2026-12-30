import KSFullActualProductGlobal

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

inductive witnessed (D : Tables) (z : Base Eight) : Node → Node → Prop
  | along (e : Edge) (j : Vertex)
      (check : ∀ p q, planeMap 4 p = lhs z → planeMap 5 q = rhs z → seenEast D p q e j) :
      witnessed D z (src e,j) (dst e,j)
  | reverse (e : Edge) (j : Vertex)
      (check : ∀ p q, planeMap 4 p = lhs z → planeMap 5 q = rhs z → seenWest D p q j e) :
      witnessed D z (j,dst e) (j,src e)

theorem every {p q : Node} (a : KSGrid.Arrow p q) (u : actual p) (v : actual q)
    (z : Base Eight) (d : z ∈ u.val ∩ v.val) : witnessed D z p q := by
  cases a with
  | left e j =>
    apply witnessed.along
    intro r s h k
    apply detectEast
    · rw [h]
      by_cases w : e.val < 6
      · rw [activeIndex,ite_eq_left w]
        exact (positions u z d.1).1
      rw [activeIndex,ite_eq_right w]
      exact (positions v z d.2).1
    rw [k]
    exact (positions u z d.1).2
  | right e j =>
    apply witnessed.reverse
    intro r s h k
    apply detectWest
    · rw [h]
      exact (positions u z d.1).1
    rw [k]
    by_cases w : e.val < 6
    · rw [activeIndex,ite_eq_left w]
      exact (positions v z d.2).2
    rw [activeIndex,ite_eq_right w]
    exact (positions u z d.1).2

def linked (p q : Node) (u : actual p) (v : actual q) :=
  (u.val ∩ v.val).Nonempty ∧ ∀ z ∈ u.val ∩ v.val, witnessed D z p q

theorem equivalent (p q : Node) (u : actual p) (v : actual q) :
    linked D p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty := by
  refine ⟨?_,fun h => ⟨h.2,every D h.1 u v⟩⟩
  rintro ⟨m,t⟩
  refine ⟨?_,m⟩
  obtain ⟨z,w⟩ := m
  cases t z w with
  | along e j => exact .left e j
  | reverse e j => exact .right e j

end
end KSActualProduct