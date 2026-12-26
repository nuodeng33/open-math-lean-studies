module
public import FirstSliceSwitch019A
meta import FirstSliceQuick019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def gateMask0 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep0))

def gatePath0 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path0.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate0 : Quick.Prepared s 1 gateMask0 gatePath0 :=
  Quick.prepared path0_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate0

def gateMask3 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep3))

def gatePath3 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path3.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate3 : Quick.Prepared s 32 gateMask3 gatePath3 :=
  Quick.prepared path3_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate3

def gateMask6 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep6))

def gatePath6 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path6.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate6 : Quick.Prepared s 1024 gateMask6 gatePath6 :=
  Quick.prepared path6_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate6
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
