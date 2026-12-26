module
public import FirstSliceStream019P00002
meta import FirstSliceStream019P00002
meta import Lean

/-! Store the first 256 packed inputs as ordinary literal natural numbers.
The elaborator computes only candidate data. Each literal list is compared
with the previously verified list by kernel reduction before use. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def fixedCells0 : List ℕ := by
  run_tac
    let xs := cells0.map Lean.mkRawNatLit
    let val ← Lean.Meta.mkListLit (Lean.mkConst ``Nat) xs
    Lean.Elab.Tactic.closeMainGoal `fixedCells val

theorem fixedCells0_eq : fixedCells0 = cells0 := by decide +kernel

def packedGroup0 : Short.Bucket s stream stride :=
  ⟨fixedCells0,by decide +kernel,by rw [fixedCells0_eq];exact group0.valid⟩

#print axioms fixedCells0_eq

def fixedCells1 : List ℕ := by
  run_tac
    let xs := cells1.map Lean.mkRawNatLit
    let val ← Lean.Meta.mkListLit (Lean.mkConst ``Nat) xs
    Lean.Elab.Tactic.closeMainGoal `fixedCells val

theorem fixedCells1_eq : fixedCells1 = cells1 := by decide +kernel

def packedGroup1 : Short.Bucket s stream stride :=
  ⟨fixedCells1,by decide +kernel,by rw [fixedCells1_eq];exact group1.valid⟩

#print axioms fixedCells1_eq

def fixedCells2 : List ℕ := by
  run_tac
    let xs := cells2.map Lean.mkRawNatLit
    let val ← Lean.Meta.mkListLit (Lean.mkConst ``Nat) xs
    Lean.Elab.Tactic.closeMainGoal `fixedCells val

theorem fixedCells2_eq : fixedCells2 = cells2 := by decide +kernel

def packedGroup2 : Short.Bucket s stream stride :=
  ⟨fixedCells2,by decide +kernel,by rw [fixedCells2_eq];exact group2.valid⟩

#print axioms fixedCells2_eq

def fixedCells3 : List ℕ := by
  run_tac
    let xs := cells3.map Lean.mkRawNatLit
    let val ← Lean.Meta.mkListLit (Lean.mkConst ``Nat) xs
    Lean.Elab.Tactic.closeMainGoal `fixedCells val

theorem fixedCells3_eq : fixedCells3 = cells3 := by decide +kernel

def packedGroup3 : Short.Bucket s stream stride :=
  ⟨fixedCells3,by decide +kernel,by rw [fixedCells3_eq];exact group3.valid⟩

#print axioms fixedCells3_eq

end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
