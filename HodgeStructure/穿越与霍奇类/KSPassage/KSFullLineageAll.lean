import KSFullLineageConnect

namespace KSLineage
open KSProjection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)
open KSCovering (forward backward)
open KSDeck (V)

def certified (D : KSReceipt.Tables) :=
  KSLanding.realized D ∧
    (∀ p : V, linked (directRegular _) (forward (D false)) (directEdges (D false)) p) ∧
    (∀ p : V, linked (oppositeRegular _) (backward (D true)) (oppositeEdges (D true)) p)

theorem atTables (D : KSReceipt.Tables) : certified D :=
  ⟨KSLanding.check D,connect _ _ _,connect _ _ _⟩

theorem all : (∃ D : KSReceipt.Tables, certified D) ∧ (∀ D : KSReceipt.Tables, certified D) :=
  ⟨KSLanding.all.1.imp (fun D _ => atTables D),atTables⟩

end
end KSLineage