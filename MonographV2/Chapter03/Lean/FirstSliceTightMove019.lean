module
public import FirstSliceLocalSum019
public import FirstSliceTightDigit019
meta import FirstSliceLocalSum019
meta import FirstSliceCaps019
meta import FirstSliceJump019D
meta import FirstSliceTightDigit019
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
open MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 180000

private noncomputable def wires4202 : ℕ := combine [atOffset tile22 45, atOffset tile28 15, atOffset tile1 0, atOffset tile13 0, atOffset tile25 35, atOffset tile3 55, atOffset tile21 5, atOffset tile20 20, atOffset tile27 15, atOffset tile28 25, atOffset tile10 25, atOffset tile28 20]

noncomputable def tile4202 : ℕ := by
  run_tac
    let read : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun slot => do
      let key := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary ("tile" ++ toString (slot / 64))
      let some e := (← Lean.getConstInfo key).value? | throwError "missing packed lanes"
      let some packed := e.consumeMData.rawNatLit? | throwError "expected packed natural literal"
      return atOffset packed (slot % 64)
    let items ← ([1453, 1807, 64, 832, 1635, 247, 1349, 1300, 1743, 1817, 665, 1812] : List ℕ).mapM read
    let w := combine items
    Lean.Elab.Tactic.closeMainGoal `out (Lean.mkRawNatLit (Quick.actions jumpPath2.reverse w))

private theorem link4202 : Bundle.Follows model 1024 wires4202 tile4202 :=
  Bundle.follow jumpOK2 (by decide +kernel) (by decide +kernel)
theorem entry268928 : Good model (atOffset tile4202 0) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 0 (by decide)
    (atOffset tile4202 0) entry1453 (by decide +kernel) rfl
theorem entry268933 : Good model (atOffset tile4202 5) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 5 (by decide)
    (atOffset tile4202 5) entry1807 (by decide +kernel) rfl
theorem entry268938 : Good model (atOffset tile4202 10) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 10 (by decide)
    (atOffset tile4202 10) entry64 (by decide +kernel) rfl
theorem entry268943 : Good model (atOffset tile4202 15) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 15 (by decide)
    (atOffset tile4202 15) entry832 (by decide +kernel) rfl
theorem entry268948 : Good model (atOffset tile4202 20) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 20 (by decide)
    (atOffset tile4202 20) entry1635 (by decide +kernel) rfl
theorem entry268953 : Good model (atOffset tile4202 25) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 25 (by decide)
    (atOffset tile4202 25) entry247 (by decide +kernel) rfl
theorem entry268958 : Good model (atOffset tile4202 30) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 30 (by decide)
    (atOffset tile4202 30) entry1349 (by decide +kernel) rfl
theorem entry268963 : Good model (atOffset tile4202 35) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 35 (by decide)
    (atOffset tile4202 35) entry1300 (by decide +kernel) rfl
theorem entry268968 : Good model (atOffset tile4202 40) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 40 (by decide)
    (atOffset tile4202 40) entry1743 (by decide +kernel) rfl
theorem entry268973 : Good model (atOffset tile4202 45) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 45 (by decide)
    (atOffset tile4202 45) entry1817 (by decide +kernel) rfl
theorem entry268978 : Good model (atOffset tile4202 50) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 50 (by decide)
    (atOffset tile4202 50) entry665 (by decide +kernel) rfl
theorem entry268983 : Good model (atOffset tile4202 55) :=
  Bundle.recover prepared ExactPrefix.fiveMask_ok link4202 55 (by decide)
    (atOffset tile4202 55) entry1812 (by decide +kernel) rfl
#print axioms entry268983
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
