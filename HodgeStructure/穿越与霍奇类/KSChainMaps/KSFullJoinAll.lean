import KSFullJoinReverse

namespace KSJoin
open KSUnary KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)

def compares (B : KSReceipt.Tables) :=
  KSStalk.certified B ∧
  (∀ m z, direct (B false) m z ∧ reverse (B true) m z) ∧
  KSReadout.direct (B false) ∧ KSReadout.reverse (B true)

theorem certified (B : KSReceipt.Tables) : compares B :=
  ⟨KSStalk.all.2.1 B,fun m z => ⟨directAll _ m z,reverseAll _ m z⟩,
    KSReadout.forward _,KSReadout.backward _⟩

theorem all :
    (∃ B : KSReceipt.Tables, compares B) ∧ ∀ B : KSReceipt.Tables, compares B :=
  ⟨KSStalk.all.1.imp fun B _ => certified B, certified⟩

end
end KSJoin