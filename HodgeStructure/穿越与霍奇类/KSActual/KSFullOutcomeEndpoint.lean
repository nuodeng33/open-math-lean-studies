import KSFullOutcomeCancellation

namespace KSOutcome
open KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSNetwork (directRegular oppositeRegular directEdges oppositeEdges)
open KSCovering (forward backward)

def instantiated (D : KSReceipt.Tables) :=
  verified (directRegular _) (forward (D false)) (directEdges (D false)) ∧
  verified (oppositeRegular _) (backward (D true)) (oppositeEdges (D true))

theorem both (D : KSReceipt.Tables)
    (h : KSLineage.certified D) : instantiated D := by
  obtain ⟨⟨_,a,b⟩,c,d⟩ := h.1
  exact ⟨finish _ _ _ _ a c,finish _ _ _ _ b d⟩

def actual (D : KSReceipt.Tables) :=
  KSLineage.certified D ∧ instantiated D

theorem check (D : KSReceipt.Tables) : actual D := by
  have a := KSLineage.atTables D
  exact ⟨a,both D a⟩

theorem all : (∃ D : KSReceipt.Tables, actual D) ∧ (∀ D : KSReceipt.Tables, actual D) :=
  ⟨KSLineage.all.1.imp (fun D _ => check D),check⟩

end
end KSOutcome