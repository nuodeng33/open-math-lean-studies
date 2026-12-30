import KSFullIncidenceCross

namespace KSIncidence
open CategoryTheory KSOuter KSTag
open scoped Matrix Manifold ContDiff
noncomputable section

open KSProbe (diagram seen)
open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSPrecise (fullLeft fullRight)
open KSDeck (planeMap surface)
open NineTable (Edge src dst)
open KSPatch (D onBase)
open KSOuter.Atlas (levelSet Base Eight)
open KSReframe (simple)
open scoped KSProbe KSSite

/-- Every incident pair of actual components is tested at every point of its
intersection. These are the two one-sided derived categories, before external tensoring. -/
def result :=
  Nat.card (Σ p, actual p) = 71651844 ∧
    ∃ X : Arrows (diagram false), ∃ Y : Arrows (diagram true),
      fullLeft X ∧ fullRight Y ∧
      (∀ p q u v, linked X Y p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
      ∀ W, proper W → closedUnder X Y W → KSTag.sum W < 0

theorem all : result := by
  obtain ⟨⟨X,h⟩,⟨Y,k⟩⟩ := KSPrecise.all
  exact ⟨KSTag.number,X,Y,h,k,equivalent h k,negative h k⟩

end
end KSIncidence