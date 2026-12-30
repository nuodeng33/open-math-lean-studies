import KSFullReceiptSelection

namespace KSReceipt
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter KSTag NineTable

def proofFor (B : Tables) :=
    (∀ j, (B j).alive ∧ (B j).composed ∧ (B j).cancels) ∧
    (∀ b k x, x ∈ KSPatch.firstSheet b k ∩ KSPatch.secondSheet b k →
       joined b k x (B b)) ∧
    (∀ p q u v, CertifiedEdge B p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    (∀ W, proper W → constrained B W → KSTag.sum W < 0)

theorem independent (B : Tables) : proofFor B :=
  ⟨fun j => (B j).every,fun b k x => anywhere b k x (B b),incidence B,cut B⟩

theorem complete :
    Nat.card (Σ p, actual p) = 71651844 ∧ (∀ p u, KSLive.present p u) ∧
    (∃ B : Tables, proofFor B) ∧ (∀ B : Tables, proofFor B) := by
  obtain ⟨B,_⟩ := KSSingle.twoSides
  exact ⟨KSTag.number,KSLive.assigned,⟨B,independent _⟩,independent⟩

end
end KSReceipt