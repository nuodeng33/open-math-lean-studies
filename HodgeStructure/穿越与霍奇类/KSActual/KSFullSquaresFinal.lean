import KSFullSquaresLayout

namespace KSSquares
open CategoryTheory CategoryTheory.Preadditive
open scoped Matrix Manifold ContDiff
noncomputable section

open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSSegment (Split concentrated part)
open KSUntie (family)
open KSPresent (fullLeft fullRight)
open KSTag (Position)
open scoped KSSite
variable {A B C B' : Ambient} {U : Objects Ambient}

open KSTag (Selection actual)
open KSSegment (Split)
open KSComponent (Marked closedUnder)

def result :=
  Nat.card (Σ p, actual p) = 71651844 ∧
  ∃ X : Arrows (family false), ∃ Y : Arrows (family true),
    fullLeft X ∧ fullRight Y ∧ allPairs left X false ∧ allPairs right Y true ∧
    (∀ p q u v, Marked X Y true p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    ∀ l : Bool, ∀ f : Selection, KSTag.proper f → closedUnder X Y l f → KSTag.sum f < 0

theorem all : result := by
  obtain ⟨⟨X,a⟩,⟨Y,b⟩⟩ := KSPresent.both
  exact ⟨KSTag.number,X,Y,a,b,splitEquations _ _ _ a.1,splitEquations _ _ _ b.1,
    KSComponent.equivalent a b,KSComponent.negative a b⟩

end
end KSSquares