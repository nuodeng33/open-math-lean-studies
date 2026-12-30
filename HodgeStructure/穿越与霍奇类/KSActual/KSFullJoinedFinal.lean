import KSFullJoinedEquivalent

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

def completeResult :=
  Nat.card (Σ p, actual p) = 71651844 ∧
  ∃ X : Arrows (family false), ∃ Y : Arrows (family true),
    fullLeft X ∧ fullRight Y ∧
    KSSquares.allPairs KSSquares.left X false ∧ KSSquares.allPairs KSSquares.right Y true ∧
    (∀ l p q u v, Marked X Y l p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    (∀ l f, closedUnder X Y l f ↔ closedUnder X Y true f) ∧
    ∀ l : Bool, ∀ f : Selection, KSTag.proper f → closedUnder X Y l f → KSTag.sum f < 0

/-- Both signs, all component incidence, signed composition laws,
and strict weight for all proper closed selections. -/
theorem all : completeResult := by
  obtain ⟨n,X,Y,a,b,j,k,_,w⟩ := KSSquares.all
  exact ⟨n,X,Y,a,b,j,k,identifies a b,fun l f =>
    (closed a b l f).trans (closed a b true f).symm,w⟩

end
end KSJoined