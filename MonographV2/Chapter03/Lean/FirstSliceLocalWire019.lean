module
public import FirstSliceWidth019D
public import FirstSliceJump019D
meta import FirstSliceWidth019D
meta import FirstSliceCaps019
meta import FirstSliceJump019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 180000

private noncomputable def wires4200 : ℕ := by
  run_tac
    let read : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun slot => do
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary ("tile" ++ toString (slot / 64))
      let some e := (← Lean.getConstInfo key).value? | throwError "missing packed lanes"
      let some packed := e.consumeMData.rawNatLit? | throwError "expected packed natural literal"
      return atOffset packed (slot % 64)
    let items ← ([1886, 1389, 64, 1817, 685, 1802, 1359, 1768, 1320, 1753, 453, 931] : List ℕ).mapM read
    Lean.Elab.Tactic.closeMainGoal `wire (Lean.mkRawNatLit (combine items))

noncomputable def tile4200 : ℕ := by
  run_tac
    let some e := (← Lean.withoutExporting (Lean.getConstInfo ``wires4200)).value? | throwError "missing packed input"
    let some w := e.consumeMData.rawNatLit? | throwError "expected literal input"
    Lean.Elab.Tactic.closeMainGoal `out (Lean.mkRawNatLit (Quick.actions jumpPath1.reverse w))

private theorem link4200 : Bundle.Follows model 32 wires4200 tile4200 :=
  Bundle.follow jumpOK1 (by decide +kernel) (by decide +kernel)
theorem entry268800 : Good model (atOffset tile4200 0) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 0 (by decide)
    (atOffset tile4200 0) entry1886 (by decide +kernel) rfl
theorem entry268805 : Good model (atOffset tile4200 5) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 5 (by decide)
    (atOffset tile4200 5) entry1389 (by decide +kernel) rfl
theorem entry268810 : Good model (atOffset tile4200 10) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 10 (by decide)
    (atOffset tile4200 10) entry64 (by decide +kernel) rfl
theorem entry268815 : Good model (atOffset tile4200 15) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 15 (by decide)
    (atOffset tile4200 15) entry1817 (by decide +kernel) rfl
theorem entry268820 : Good model (atOffset tile4200 20) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 20 (by decide)
    (atOffset tile4200 20) entry685 (by decide +kernel) rfl
theorem entry268825 : Good model (atOffset tile4200 25) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 25 (by decide)
    (atOffset tile4200 25) entry1802 (by decide +kernel) rfl
theorem entry268830 : Good model (atOffset tile4200 30) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 30 (by decide)
    (atOffset tile4200 30) entry1359 (by decide +kernel) rfl
theorem entry268835 : Good model (atOffset tile4200 35) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 35 (by decide)
    (atOffset tile4200 35) entry1768 (by decide +kernel) rfl
theorem entry268840 : Good model (atOffset tile4200 40) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 40 (by decide)
    (atOffset tile4200 40) entry1320 (by decide +kernel) rfl
theorem entry268845 : Good model (atOffset tile4200 45) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 45 (by decide)
    (atOffset tile4200 45) entry1753 (by decide +kernel) rfl
theorem entry268850 : Good model (atOffset tile4200 50) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 50 (by decide)
    (atOffset tile4200 50) entry453 (by decide +kernel) rfl
theorem entry268855 : Good model (atOffset tile4200 55) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4200 55 (by decide)
    (atOffset tile4200 55) entry931 (by decide +kernel) rfl
#print axioms entry268855
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
