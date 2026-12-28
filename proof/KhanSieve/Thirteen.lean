module

public import KhanSieve.Sweep

/-! Exhaust all six starting bounds for 13 products in the kernel. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem close_12_0 : sweep 12 9 3 2 ⟨8,4,2,1⟩ ⟨0,0,0⟩ = true := by decide +kernel

theorem close_12_1 : sweep 12 9 3 3 ⟨6,4,2,1⟩ ⟨0,0,0⟩ = true := by decide +kernel

theorem close_12_2 : sweep 12 9 3 4 ⟨5,4,2,1⟩ ⟨0,0,0⟩ = true := by decide +kernel

theorem close_12_3 : sweep 12 9 3 4 ⟨6,3,2,1⟩ ⟨0,0,0⟩ = true := by decide +kernel

theorem close_12_4 : sweep 12 9 3 5 ⟨5,3,2,1⟩ ⟨0,0,0⟩ = true := by decide +kernel

theorem close_12_5 : sweep 12 9 3 5 ⟨4,3,2,1⟩ ⟨0,0,0⟩ = true := by decide +kernel

end
end MultiplicationBudget.KhanSieve
