module
public import FirstSliceSwitch019B
meta import FirstSliceQuick019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def gateMask9 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep9))

def gatePath9 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path9.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate9 : Quick.Prepared s 32768 gateMask9 gatePath9 :=
  Quick.prepared path9_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate9

def gateMask12 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep12))

def gatePath12 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path12.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate12 : Quick.Prepared s 1048576 gateMask12 gatePath12 :=
  Quick.prepared path12_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate12

def gateMask15 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep15))

def gatePath15 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path15.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate15 : Quick.Prepared s 33554432 gateMask15 gatePath15 :=
  Quick.prepared path15_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate15
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
