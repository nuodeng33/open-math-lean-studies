import KSFullDgBackward

namespace KSDg
open KSKoszul KSUnary
open scoped Matrix Manifold ContDiff
noncomputable section

def tested (B : KSReceipt.Tables) :=
    KSCell.proven B ∧ left (B false) ∧ right (B true)

theorem all :
    (∃ B : KSReceipt.Tables, tested B) ∧
    (∀ B : KSReceipt.Tables, tested B) ∧
    (∀ B P : KSReceipt.Tables, ∀ j, KSCob.differsByBoundary (B j) (P j)) := by
  obtain ⟨B,h⟩ := KSCell.all.1
  exact ⟨⟨B,h,forward _,backward _⟩,fun P => ⟨KSCell.all.2.1 P,forward _,backward _⟩,
    KSCell.all.2.2⟩

end
end KSDg