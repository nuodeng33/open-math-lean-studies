import KSFullFiveSigns

namespace KSFive
open KSLane KSPorts
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSpine (positive negative)

def certified (B : KSReceipt.Tables) :=
  KSAssembly.verified B ∧ KSSpine.forward (B false) ∧ KSSpine.backward (B true) ∧
  valid 4 5 (positive (B false)) false ∧ valid 5 4 (negative (B true)) true

theorem checked (B : KSReceipt.Tables) : certified B :=
  ⟨KSAssembly.all.2 B,(KSSpine.twoSided _).1,(KSSpine.twoSided _).2,
    applies _ _ _ _ (KSPairs.forward _),applies _ _ _ _ (KSPairs.backward _)⟩

/-- A single pair of diagrams. Entries of all three adjacent row
products are null-homotopic as sums of signed ordinary composites;
the individual two-step paths survive at the central fibre. -/
theorem all : (∃ B : KSReceipt.Tables, certified B) ∧ ∀ B : KSReceipt.Tables, certified B :=
  ⟨KSAssembly.all.1.imp (fun B _ => checked B),checked⟩

end
end KSFive