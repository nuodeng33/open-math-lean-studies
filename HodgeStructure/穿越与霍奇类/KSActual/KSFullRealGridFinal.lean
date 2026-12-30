import KSFullRealGridAllPoints

namespace KSRealGrid
open CategoryTheory KSOuter KSTag
open scoped Matrix Manifold ContDiff
noncomputable section

open KSProbe (seen)
open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSPresent (fullLeft fullRight)
open KSDeck (planeMap surface)
open NineTable (Edge src dst)
open KSPatch (D onBase)
open KSOuter.Atlas (levelSet Base Eight)
open KSReframe (simple)
open scoped KSProbe KSSite
open KSUntie (family twistFor)
open KSIncidence (activeIndex horizontal vertical first last east west positions)
open KSGrid (Node)

def result :=
  Nat.card (Σ p, actual p) = 71651844 ∧
    ∃ X : Arrows (family false), ∃ Y : Arrows (family true),
      fullLeft X ∧ fullRight Y ∧
      (∀ p q u v, linked X Y p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
      ∀ W, proper W → closedUnder X Y W → KSTag.sum W < 0

theorem all : result ∧ (∀ a x,
    (KSUntie.separate false).value (lhs a) (lhs x)*
      (KSUntie.separate true).value (rhs a) (rhs x)=KSVeil.multiplier.value a x) := by
  obtain ⟨⟨X,h⟩,⟨Y,k⟩⟩ := KSPresent.both
  exact ⟨⟨KSTag.number,X,Y,h,k,equivalent h k,negative h k⟩,KSUntie.joined⟩

end
end KSRealGrid