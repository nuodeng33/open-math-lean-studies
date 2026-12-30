import KSFullLinkRelations

namespace KSLink
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter KSTag NineTable
open KSDeck (V)

theorem all :
    Nat.card (Σ p, actual p) = 71651844 ∧
    (∀ p u, KSLive.present p u) ∧
    (∀ p q u v, Linked p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    (∀ W, proper W → constrained W → KSTag.sum W < 0) ∧
    (∀ b k x, x ∈ KSPatch.firstSheet b k ∩ KSPatch.secondSheet b k →
       KSReframe.joined b k x) ∧
    (∀ k x, KSDeck.plane x → ∀ y, KSDeck.plane y →
      (KSDeck.planeMap k x = KSDeck.planeMap k y ↔ ∃! a, KSDeck.shift a x = y)) ∧
    (∀ k i, KSDeck.planeMap k '' {x | KSReframe.normal i x} =
        {p | KSReframe.simple k i p}) ∧
    (∀ b, KSDeck.table (KSSeed.before b)) :=
  ⟨KSTag.number,KSLive.assigned,incidence,cut,KSReframe.anywhere,
    KSDeck.torsor,KSReframe.singles,fun b => (KSDeck.all b).2.2.2.2.2⟩

end
end KSLink