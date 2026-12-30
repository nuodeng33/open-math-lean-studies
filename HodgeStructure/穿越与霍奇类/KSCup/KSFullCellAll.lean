import KSFullCellUnary

namespace KSCell
open KSOperator KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

def proven (B : KSReceipt.Tables) :=
    (∀ j, KSCob.survives (B j)) ∧
    (B false).cancels ∧ KSTurn.reverseOK (B true) ∧
    left (B false) ∧ right (B true) ∧ KSReceipt.proofFor B

theorem all :
    (∃ B : KSReceipt.Tables, proven B) ∧
    (∀ B : KSReceipt.Tables, proven B) ∧
    (∀ B P : KSReceipt.Tables, ∀ j, KSCob.differsByBoundary (B j) (P j)) := by
  obtain ⟨B,h,k,l,m⟩ := KSTurn.actual
  refine ⟨⟨B,h,k,l,forward _,backward _,m⟩,?_,KSCob.all.2.2.2.2⟩
  intro P
  obtain ⟨p,v⟩ := KSCob.all.2.2.2.1 P
  exact ⟨v,(P false).every.2.2,KSTurn.all _,forward _,backward _,p⟩

end
end KSCell