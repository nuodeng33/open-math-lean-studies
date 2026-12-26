module
public import FirstSliceSwitch019C
meta import FirstSliceQuick019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def gateMask18 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep18))

def gatePath18 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path18.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate18 : Quick.Prepared s 1073741824 gateMask18 gatePath18 :=
  Quick.prepared path18_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate18

def gateMask21 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep21))

def gatePath21 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path21.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate21 : Quick.Prepared s 34359738368 gateMask21 gatePath21 :=
  Quick.prepared path21_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate21

def gateMask24 : ℕ := by
  run_tac Lean.Elab.Tactic.closeMainGoal `gate (Lean.mkRawNatLit ((B-1)*keep24))

def gatePath24 : List (ℕ × ℕ) := by
  run_tac
    let nat := Lean.mkConst ``Nat
    let tp := Lean.mkApp2 (Lean.mkConst ``Prod [0,0]) nat nat
    let parts := (path24.map Quick.code).map fun (a,b) =>
      Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) nat nat
        (Lean.mkRawNatLit a) (Lean.mkRawNatLit b)
    let val ← Lean.Meta.mkListLit tp parts
    Lean.Elab.Tactic.closeMainGoal `gate val

theorem readyGate24 : Quick.Prepared s 1099511627776 gateMask24 gatePath24 :=
  Quick.prepared path24_sound (by decide +kernel) (by decide +kernel)

#print axioms readyGate24
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
