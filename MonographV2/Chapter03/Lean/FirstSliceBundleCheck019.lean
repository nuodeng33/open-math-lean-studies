module
public import FirstSliceBundle019
public import FirstSliceSwitch019A
meta import FirstSliceBundle019
meta import FirstSliceSwitch019A
meta import Lean

/-! Exercise both a full twelve-row packing and a partial packing.
These are additional consequences of original inputs and early rows.
No extra step of the main certificate is asserted. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000
def wireExample0 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 65]
    let y := Quick.actions gatePath28.reverse x
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredExample0 : Bundle.Follows s 35184372088832 wireExample0.1 wireExample0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def exampleShift0 := Bundle.extract fiveMask 0 wireExample0.2
theorem exampleGood0 : Good s exampleShift0 :=
  Bundle.recover ready fiveMask_ok wiredExample0 0 (by decide) exampleShift0 p0
    (by decide +kernel) rfl
def exampleShift1 := Bundle.extract fiveMask 5 wireExample0.2
theorem exampleGood1 : Good s exampleShift1 :=
  Bundle.recover ready fiveMask_ok wiredExample0 5 (by decide) exampleShift1 p1
    (by decide +kernel) rfl
def exampleShift2 := Bundle.extract fiveMask 10 wireExample0.2
theorem exampleGood2 : Good s exampleShift2 :=
  Bundle.recover ready fiveMask_ok wiredExample0 10 (by decide) exampleShift2 p2
    (by decide +kernel) rfl
def exampleShift3 := Bundle.extract fiveMask 15 wireExample0.2
theorem exampleGood3 : Good s exampleShift3 :=
  Bundle.recover ready fiveMask_ok wiredExample0 15 (by decide) exampleShift3 p3
    (by decide +kernel) rfl
def exampleShift4 := Bundle.extract fiveMask 20 wireExample0.2
theorem exampleGood4 : Good s exampleShift4 :=
  Bundle.recover ready fiveMask_ok wiredExample0 20 (by decide) exampleShift4 p4
    (by decide +kernel) rfl
def exampleShift5 := Bundle.extract fiveMask 25 wireExample0.2
theorem exampleGood5 : Good s exampleShift5 :=
  Bundle.recover ready fiveMask_ok wiredExample0 25 (by decide) exampleShift5 p5
    (by decide +kernel) rfl
def exampleShift6 := Bundle.extract fiveMask 30 wireExample0.2
theorem exampleGood6 : Good s exampleShift6 :=
  Bundle.recover ready fiveMask_ok wiredExample0 30 (by decide) exampleShift6 p6
    (by decide +kernel) rfl
def exampleShift7 := Bundle.extract fiveMask 35 wireExample0.2
theorem exampleGood7 : Good s exampleShift7 :=
  Bundle.recover ready fiveMask_ok wiredExample0 35 (by decide) exampleShift7 p7
    (by decide +kernel) rfl
def exampleShift8 := Bundle.extract fiveMask 40 wireExample0.2
theorem exampleGood8 : Good s exampleShift8 :=
  Bundle.recover ready fiveMask_ok wiredExample0 40 (by decide) exampleShift8 p8
    (by decide +kernel) rfl
def exampleShift9 := Bundle.extract fiveMask 45 wireExample0.2
theorem exampleGood9 : Good s exampleShift9 :=
  Bundle.recover ready fiveMask_ok wiredExample0 45 (by decide) exampleShift9 p9
    (by decide +kernel) rfl
def exampleShift10 := Bundle.extract fiveMask 50 wireExample0.2
theorem exampleGood10 : Good s exampleShift10 :=
  Bundle.recover ready fiveMask_ok wiredExample0 50 (by decide) exampleShift10 p10
    (by decide +kernel) rfl
def exampleShift16 := Bundle.extract fiveMask 55 wireExample0.2
theorem exampleGood16 : Good s exampleShift16 :=
  Bundle.recover ready fiveMask_ok wiredExample0 55 (by decide) exampleShift16 p16
    (by decide +kernel) rfl
def wireExample12 : ℕ × ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let collect : List ℕ → Lean.Elab.Tactic.TacticM ℕ := fun ns => do
      let mut z := 0
      for i in ns.reverse do
        let v ← fetch i
        z := Short.expand stream stride v + (z <<< 5)
      return z
    let x ← collect [66, 68, 131, 133]
    let y := Quick.actions gatePath28.reverse x
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredExample12 : Bundle.Follows s 35184372088832 wireExample12.1 wireExample12.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

def exampleShift17 := Bundle.extract fiveMask 0 wireExample12.2
theorem exampleGood17 : Good s exampleShift17 :=
  Bundle.recover ready fiveMask_ok wiredExample12 0 (by decide) exampleShift17 p17
    (by decide +kernel) rfl
def exampleShift18 := Bundle.extract fiveMask 5 wireExample12.2
theorem exampleGood18 : Good s exampleShift18 :=
  Bundle.recover ready fiveMask_ok wiredExample12 5 (by decide) exampleShift18 p18
    (by decide +kernel) rfl
def exampleShift19 := Bundle.extract fiveMask 10 wireExample12.2
theorem exampleGood19 : Good s exampleShift19 :=
  Bundle.recover ready fiveMask_ok wiredExample12 10 (by decide) exampleShift19 p19
    (by decide +kernel) rfl
def exampleShift20 := Bundle.extract fiveMask 15 wireExample12.2
theorem exampleGood20 : Good s exampleShift20 :=
  Bundle.recover ready fiveMask_ok wiredExample12 15 (by decide) exampleShift20 p20
    (by decide +kernel) rfl
#print axioms exampleGood20
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
