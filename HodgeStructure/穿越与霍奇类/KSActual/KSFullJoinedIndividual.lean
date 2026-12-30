import KSFullWallMeet

namespace KSJoined
open CategoryTheory KSComponent KSWall
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSCarrier (Arrows)
open KSUntie (family)
open KSPresent (fullLeft fullRight)
open KSTag (actual Selection Position)
open KSGrid (Node)
open NineTable (Edge src dst)
open scoped KSSite
variable {X : Arrows (family false)} {Y : Arrows (family true)}

theorem leftSeen (a : fullLeft X) (e : Edge)
    (i : Position false (src e)) (j : Position false (dst e))
    (h : hit false 4 (east X e i j)) : hit true 4 (east X e i j) :=
  localHit (left _) (left _) i j (east X e i j) (alongLeft a e i j) h

theorem rightSeen (b : fullRight Y) (e : Edge)
    (i : Position true (dst e)) (j : Position true (src e))
    (h : hit false 5 (west Y e i j)) : hit true 5 (west Y e i j) :=
  localHit (right _) (right _) i j (west Y e i j) (alongRight b e i j) h

theorem complete (a : fullLeft X) (b : fullRight Y) (l : Bool)
    (p q : Node) (u : actual p) (v : actual q) :
    Marked X Y l p q u v ↔ Marked X Y true p q u v := by
  cases l
  · refine ⟨?_,KSComponent.global⟩
    intro w
    cases w with
    | along e j i r t c => exact .along e j i r t (leftSeen a e i r c)
    | reverse e j i r t c => exact .reverse e j i r t (rightSeen b e i r c)
  exact Iff.rfl

end
end KSJoined