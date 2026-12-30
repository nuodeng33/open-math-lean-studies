import KSFullConveyBackward

namespace KSConvey
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSCarrier (Objects Relabel Arrows verified carry)
open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)

def realizes (U : Objects Ambient) :=
  ∃ x : Arrows U, verified x

def attached (D : KSReceipt.Tables) :=
  (∃ r : Relabel (stage (directRegular (KSSeed.before false))) (forward (KSSeed.before false)),
    verified (carry r (family _ (KSCovering.forward (D false)) (directEdges (D false))))) ∧
  (∃ r : Relabel (stage (oppositeRegular (KSSeed.before true))) (backward (KSSeed.before true)),
    verified (carry r (family _ (KSCovering.backward (D true)) (oppositeEdges (D true)))))

theorem fromTable (D : KSReceipt.Tables) : attached D :=
  ⟨transport _ _ _ _ (KSOutcome.check D).2.1 (forwardIso _ (KSRealize.forwardAll _)),
    transport _ _ _ _ (KSOutcome.check D).2.2 (backwardIso _ (KSRealize.backwardAll _))⟩

/-- Both families now live on the specified geometric support sheaves. -/
theorem all :
    (realizes (forward (KSSeed.before false)) ∧ realizes (backward (KSSeed.before true))) ∧
    (∃ D : KSReceipt.Tables, attached D) ∧ (∀ D : KSReceipt.Tables, attached D) := by
  obtain ⟨D,_⟩ := KSLineage.all.1
  obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := fromTable D
  exact ⟨⟨⟨_,a⟩,⟨_,b⟩⟩,⟨D,fromTable D⟩,fromTable⟩

end
end KSConvey