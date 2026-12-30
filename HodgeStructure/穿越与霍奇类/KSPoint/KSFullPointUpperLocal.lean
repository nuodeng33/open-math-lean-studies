import KSFullOnlyStalkWest

namespace KSPointUpper
open CategoryTheory CategoryTheory.Limits KSProductEnd
open scoped Matrix Manifold ContDiff
noncomputable section

open KSReceipt (Tables)
open KSGrid (Node Labels)
open KSTag (actual Selection)
open KSVisibleProduct (subset)
open KSJointCuts (stalk)
open KSOctet (space)
open KSFragment (cell)
open KSPointPlan (sites)
open scoped KSTag KSOctet KSRealStalk KSSlit KSJointCuts
variable (D : Tables)

theorem observed (p q : Node) (u : actual p) (v : actual q) (z : space)
    (a : KSGrid.Arrow p q) (t : z ∈ subset p u ∩ subset q v) :
    (stalk z).map (read D ⟨p,u⟩ ⟨q,v⟩)≠0 := by
  rw [formula]
  cases a with
  | left e j =>
    rw [entries,KSLineMatrix.eastEntry]
    exact KSOnlyStalk.hitEast D e j u v z t
  | right e j =>
    rw [entries,KSLineMatrix.westEntry]
    exact KSOnlyStalk.hitWest D j e u v z t

theorem captured (p q : Node) (u : actual p) (v : actual q)
    (w : read D ⟨p,u⟩ ⟨q,v⟩≠0) :
    ∃ r : Labels, (stalk (sites r)).map (read D ⟨p,u⟩ ⟨q,v⟩) ≠ 0 := by
  obtain ⟨a,t⟩ := (detects D p q u v).mp w
  obtain ⟨r,e⟩ := KSPointPlan.coface p q u v a t
  exact ⟨r,observed D p q u v _ a e⟩

end
end KSPointUpper