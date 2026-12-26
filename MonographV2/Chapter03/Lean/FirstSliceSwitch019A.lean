module
public import FirstSliceQuick019
meta import FirstSliceQuick019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def gateMask28 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep28))

def gatePath28 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path28.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate28 : Quick.Prepared s 35184372088832 gateMask28 gatePath28 :=
  Quick.prepared path28_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate28
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
