import KSFullPlaneQuotient

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter KSTag NineTable
open KSDeck (V)


theorem toCanonical (L : KSSeed.LatticeMap) {t : KSDeck.Slot} (h : marked t)
    (a : Δ) (z : KSDeck.V) :
    (KSReframe.correction L (KSDeck.input t (shift a z))).A * ((row h L).D a z).A =
      (KSReframe.correction L (KSDeck.input t z)).A := by
  rw [value h]
  exact KSReframe.correctionPlus L _ _

theorem sameInput {t : KSDeck.Slot} (h : marked t) (a : Δ) (z : KSDeck.V) :
    KSSeed.quotient (KSDeck.input t (shift a z)) = KSSeed.quotient (KSDeck.input t z) := by
  rw [value h]
  exact KSSeed.projectAdd _ _

theorem complete :
    Nat.card (Σ p, actual p) = 71651844 ∧
    (∀ p u, KSLive.present p u) ∧
    (∀ p q u v, DeckEdge p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    (∀ W, proper W → constrained W → KSTag.sum W < 0) ∧
    (∀ b k x, x ∈ KSPatch.firstSheet b k ∩ KSPatch.secondSheet b k → joined b k x) ∧
    (∀ k x y, KSDeck.planeMap k x = KSDeck.planeMap k y ↔ ∃! a, shift a x = y) ∧
    (∀ k z, KSDeck.planeMap k z ∈ KSDeck.surface k ↔ ∃! m,
      (Lift.F m).1.val z = 0 ∧ (Lift.F m).2.val z = 0 ∧
      (Lift.G m).1.val z = 0 ∧ (Lift.G m).2.val z = 0) ∧
    (∀ k i, KSDeck.planeMap k '' {x | KSReframe.normal i x} =
        {p | KSReframe.simple k i p}) ∧
    (∀ b, six (KSSeed.before b)) :=
  ⟨KSLink.all.1,KSLink.all.2.1,incidence,cut,anywhere,torsor,Lift.locus,
    KSReframe.singles,fun b => (all b).2.2⟩

end
end KSPlane