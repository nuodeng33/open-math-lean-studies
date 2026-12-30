import KSFullJoinedIndividual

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

theorem identifies (a : fullLeft X) (b : fullRight Y) (l : Bool)
    (p q : Node) (u : actual p) (v : actual q) :
    Marked X Y l p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty :=
  (complete a b l p q u v).trans (equivalent a b p q u v)

theorem closed (a : fullLeft X) (b : fullRight Y) (l : Bool) (f : Selection) :
    closedUnder X Y l f ↔
    ∀ p q : Node, ∀ u : actual p, ∀ v : actual q,
      KSGrid.Arrow p q → (u.val ∩ v.val).Nonempty → f p u=true → f q v=true := by
  constructor
  · intro w p q u v e h
    exact w p q u v ((identifies a b l p q u v).mpr ⟨e,h⟩)
  intro w p q u v t
  obtain ⟨e,h⟩ := (identifies a b l p q u v).mp t
  exact w p q u v e h

end
end KSJoined