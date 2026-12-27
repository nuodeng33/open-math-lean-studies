module
public import FirstSliceBulk019M00040
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell5623 : ℕ := by
  run_tac
    let w := short (thin 40 0x24f02021c0284540c0dc01712701479a01d7800943101d8740070e204a60404c4681257c030b10035be80cae000270603cb5e03dc580b2eb01074b006e300357c00c43780876401ae60076070a341494347e28d0805490d0ab8f5a099192b716250a3fca147594b25840325250e380a5b2e201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4799 : ℕ := Short.expand stream stride rawCell5623
noncomputable def rawCell5624 : ℕ := by
  run_tac
    let w := short (thin 10 0x4b801ae500e5f0032e6404e430ad27515a8dc2ab25256a380a090e201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4800 : ℕ := Short.expand stream stride rawCell5624
noncomputable def rawCell5625 : ℕ := by
  run_tac
    let w := short (thin 10 0x45401ad780e718032be004e198ad43c95a4ea2aa4b086a4a4a0c70141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4801 : ℕ := Short.expand stream stride rawCell5625
noncomputable def rawCell5626 : ℕ := by
  run_tac
    let w := short (thin 28 0x8d01023e0147140e08a80912e024990056694053e600f7d4030b5e0357280d49000774b00aebe009c600b2f800d73201af78562198abc8614f8792929d454e370a9987a1ba6b2a64fc85096102c94941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4802 : ℕ := Short.expand stream stride rawCell5626
noncomputable def rawCell5627 : ℕ := by
  run_tac
    let w := short (thin 40 0x28302023e0287140c08a81712e01456001d3200944b01d8b100734a04a1c404c60812586030daa0356200cad08027cc03cfa803d6bc0b2e5010920006e96035d7c0c38c0085f001ae64075ef0a31de14340428d0cc54a430abc201494342b70c25093a8a146e14b30f4034d650c9f90592c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4803 : ℕ := Short.expand stream stride rawCell5627
noncomputable def rawCell5628 : ℕ := by
  run_tac
    let w := short (thin 10 0x71401bea00e74b032ebe04cd010d52e95aa6c2aa61e86a9aca093f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4804 : ℕ := Short.expand stream stride rawCell5628
noncomputable def rawCell5629 : ℕ := by
  run_tac
    let w := short (thin 35 0x11a00845c0e08f8041c503622a0584b8069580154c801512c02a6940aac301858800ab42009f3009bea0095af030b940464800a3a580275f018e300197c005b9900b7bc28e680862100ada1a1538612a94ba5629b0a8c3c94e4ea2971b852cc3d0e535941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4805 : ℕ := Short.expand stream stride rawCell5629
noncomputable def rawCell5630 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1600)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4806 : ℕ := Short.expand stream stride rawCell5630
noncomputable def rawCell5631 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4807 : ℕ := Short.expand stream stride rawCell5631
noncomputable def rawCell5632 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4808 : ℕ := Short.expand stream stride rawCell5632
noncomputable def rawCell5633 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1613)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4809 : ℕ := Short.expand stream stride rawCell5633
noncomputable def rawCell5634 : ℕ := by
  run_tac
    let w := short (thin 10 0x4d801b8b80e5d6032e5c04d010ad45695a23f42b1fe56a3aca0920a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4810 : ℕ := Short.expand stream stride rawCell5634
noncomputable def rawCell5635 : ℕ := by
  run_tac
    let w := short (thin 10 0x43801b8300e716032bac04cef0ad11421a8ad2aa40686a3fca0c75941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4811 : ℕ := Short.expand stream stride rawCell5635
noncomputable def rawCell5636 : ℕ := by
  run_tac
    let w := short (thin 28 0x7e01037a01447c0e0870091360249a80562c40548880f7cc030e0c035c5c0d3ea0075af00ab94009c580b2eb00d72e01a2a2860ef0aba0214f22841315a54c8fd09c3c95b4ea2a71b855080d02c7f941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4812 : ℕ := Short.expand stream stride rawCell5636
noncomputable def rawCell5637 : ℕ := by
  run_tac
    let w := short (thin 40 0x26b02037a02847c0c08701713601453201d3500944701d9d800716204a1d004c4b8126eb030b0c0355f00cac480291103cf9803dc180b38b8107d4006b5e0357280c38b0085d601ae5c0745450345d94385b28c778549010abc1494947e2b6fd050a2b4a111fa0b8792829d450e370a5901a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4813 : ℕ := Short.expand stream stride rawCell5637
noncomputable def rawCell5638 : ℕ := by
  run_tac
    let w := short (thin 10 0x47c01be600e5af032b9404e7e8ad51515aa932ab0f25693a8a0c6e141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4814 : ℕ := Short.expand stream stride rawCell5638
noncomputable def rawCell5639 : ℕ := by
  run_tac
    let w := short (thin 35 0xfc0084580e0de80411f03621c0584d80694c8154d401511c02a2c40ab7581857c00ab1200a44409be6009706030e2e045f500a2d78025ca018e2c01975805b9700b15140f3f45620a4ada3f1537e82a9454562a4ca891420e8ad29647e82e1e4ae275141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4815 : ℕ := Short.expand stream stride rawCell5639
noncomputable def rawCell5640 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1634)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4816 : ℕ := Short.expand stream stride rawCell5640
noncomputable def rawCell5641 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 1635)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4817 : ℕ := Short.expand stream stride rawCell5641
noncomputable def rawCell5642 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2102)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4818 : ℕ := Short.expand stream stride rawCell5642
noncomputable def rawCell5643 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2107)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4819 : ℕ := Short.expand stream stride rawCell5643
noncomputable def rawCell5644 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2124)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4820 : ℕ := Short.expand stream stride rawCell5644
noncomputable def rawCell5645 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2125)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4821 : ℕ := Short.expand stream stride rawCell5645
noncomputable def rawCell5646 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2126)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4822 : ℕ := Short.expand stream stride rawCell5646
noncomputable def rawCell5647 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2127)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4823 : ℕ := Short.expand stream stride rawCell5647
noncomputable def rawCell5648 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2132)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4824 : ℕ := Short.expand stream stride rawCell5648
noncomputable def rawCell5649 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2137)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4825 : ℕ := Short.expand stream stride rawCell5649
noncomputable def rawCell5650 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4826 : ℕ := Short.expand stream stride rawCell5650
noncomputable def rawCell5651 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2146)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4827 : ℕ := Short.expand stream stride rawCell5651
noncomputable def rawCell5652 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4828 : ℕ := Short.expand stream stride rawCell5652
noncomputable def rawCell5653 : ℕ := by
  run_tac
    let w := short (thin 10 0x48001ac480e5c0032dd204e048ad23f15a7e82ab23256a2c4a08da201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4829 : ℕ := Short.expand stream stride rawCell5653
noncomputable def rawCell5654 : ℕ := by
  run_tac
    let w := short (thin 10 0x43401abe00e6fa032b8004dfb0ad41495a47e2aa3d686a464a0c58941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4830 : ℕ := Short.expand stream stride rawCell5654
noncomputable def rawCell5655 : ℕ := by
  run_tac
    let w := short (thin 28 0x7f01022c01445c0e0868091200249600562580537580f586030af80356240d36a80758800ab42009be80b2e000d6e901a1c4861fb0abc0914f8292928fc54dfa0a9c2015b4342a70c25507ad02c8c941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4831 : ℕ := Short.expand stream stride rawCell5655
noncomputable def rawCell5656 : ℕ := by
  run_tac
    let w := short (thin 10 0x45c01ac300e588032b4204c7f90d1de15a4042ab0805690d0a0c30941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4832 : ℕ := Short.expand stream stride rawCell5656
noncomputable def rawCell5657 : ℕ := by
  run_tac
    let w := short (thin 35 0xfe0086d00e08b00411703621a058480069678154b001538c02a2580ab7181871900ae1e009bac09ac300957c030b12045b540a2c40025a1018df401970005b7480b0e240e3fc8608990dc9b153166428778561010a8c1494e47e296fd052e100ae21a141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4833 : ℕ := Short.expand stream stride rawCell5657
noncomputable def rawCell5658 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4834 : ℕ := Short.expand stream stride rawCell5658
noncomputable def rawCell5659 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2172)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4835 : ℕ := Short.expand stream stride rawCell5659
noncomputable def rawCell5660 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2178)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4836 : ℕ := Short.expand stream stride rawCell5660
noncomputable def rawCell5661 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4837 : ℕ := Short.expand stream stride rawCell5661
noncomputable def rawCell5662 : ℕ := by
  run_tac
    let w := short (thin 10 0x45801b7580e57c032b1204def0ad45d95a85b2ab0525691f8a0bf4141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4838 : ℕ := Short.expand stream stride rawCell5662
noncomputable def rawCell5663 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2189)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4839 : ℕ := Short.expand stream stride rawCell5663
noncomputable def rawCell5664 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4840 : ℕ := Short.expand stream stride rawCell5664
noncomputable def rawCell5665 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2198)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4841 : ℕ := Short.expand stream stride rawCell5665
noncomputable def rawCell5666 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4842 : ℕ := Short.expand stream stride rawCell5666
noncomputable def rawCell5667 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2210)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4843 : ℕ := Short.expand stream stride rawCell5667
noncomputable def rawCell5668 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2214)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4844 : ℕ := Short.expand stream stride rawCell5668
noncomputable def rawCell5669 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2219)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4845 : ℕ := Short.expand stream stride rawCell5669
noncomputable def rawCell5670 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2223)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4846 : ℕ := Short.expand stream stride rawCell5670
noncomputable def rawCell5671 : ℕ := by
  run_tac
    let w := short (thin 10 0x6d001b7180e719032e1e04c7a90d40e15a8002aa44c86a4d8a08b3201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4847 : ℕ := Short.expand stream stride rawCell5671
noncomputable def rawCell5672 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2229)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4848 : ℕ := Short.expand stream stride rawCell5672
noncomputable def rawCell5673 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2234)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4849 : ℕ := Short.expand stream stride rawCell5673
noncomputable def rawCell5674 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2239)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4850 : ℕ := Short.expand stream stride rawCell5674
noncomputable def rawCell5675 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4851 : ℕ := Short.expand stream stride rawCell5675
noncomputable def rawCell5676 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2249)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4852 : ℕ := Short.expand stream stride rawCell5676
noncomputable def rawCell5677 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2258)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4853 : ℕ := Short.expand stream stride rawCell5677
noncomputable def rawCell5678 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4854 : ℕ := Short.expand stream stride rawCell5678
noncomputable def rawCell5679 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2262)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4855 : ℕ := Short.expand stream stride rawCell5679
noncomputable def rawCell5680 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2271)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4856 : ℕ := Short.expand stream stride rawCell5680
noncomputable def rawCell5681 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2276)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4857 : ℕ := Short.expand stream stride rawCell5681
noncomputable def rawCell5682 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2280)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4858 : ℕ := Short.expand stream stride rawCell5682
noncomputable def rawCell5683 : ℕ := by
  run_tac
    let w := short (thin 10 0xa1801c4b80e88d03337404cd150d1bd21a66f42adb2869afd00ca9201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4859 : ℕ := Short.expand stream stride rawCell5683
noncomputable def rawCell5684 : ℕ := by
  run_tac
    let w := short (thin 10 0x93c01c3a00e98103311a04cd250d36fa1a37a42b370869b6500b5fa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4860 : ℕ := Short.expand stream stride rawCell5684
noncomputable def rawCell5685 : ℕ := by
  run_tac
    let w := short (thin 28 0x18b0104d6014a0c0e12780928602508a054112554ec00f8b10310e803625c0d4d280787100b18200a6040b44680d9ba01aefa860d250b9a2a0f6df4126f484d9bd09b45a1b3e6426d628526e102b6ca01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4861 : ℕ := Short.expand stream stride rawCell5685
noncomputable def rawCell5686 : ℕ := by
  run_tac
    let w := short (thin 40 0x5ef0204d6028a0c0c127817286014c8601e114090234bd0489460892c80ae54821cb288e03112c0361880cc4e0029d803d16203e1d00b44b8109a50070e20363040c4c080888d01b374075df50318320331640c692848d150bb53a0933e436d5e808de901337a0b68b4027cc80dac505cdc201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4862 : ℕ := Short.expand stream stride rawCell5686
noncomputable def rawCell5687 : ℕ := by
  run_tac
    let w := short (thin 10 0xa0c01c5880e87103318204d9d50d18f21a39f42ad16868f9900b58a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4863 : ℕ := Short.expand stream stride rawCell5687
noncomputable def rawCell5688 : ℕ := by
  run_tac
    let w := short (thin 35 0x3160089680e13580428303649e058a1806b2181584501408d2a81125ac4701886200b13800a76009c5880987403112e0466940a4388028c101930201a23405cdd00b77d40ecea861a9d0d99f2136af42863c860e7d08b6fa0e37a416cde82da2d0e1f3201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4864 : ℕ := Short.expand stream stride rawCell5688
noncomputable def rawCell5689 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2298)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4865 : ℕ := Short.expand stream stride rawCell5689
noncomputable def rawCell5690 : ℕ := by
  run_tac
    let w := short (thin 10 0xb9001c6e00e90b03345004cf5d0d24821a77642af90869ee100d57201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4866 : ℕ := Short.expand stream stride rawCell5690
noncomputable def rawCell5691 : ℕ := by
  run_tac
    let w := short (thin 10 0x8b401bdb80e91303321604c0510d22221a49042b00e869f2100bdc201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4867 : ℕ := Short.expand stream stride rawCell5691
noncomputable def rawCell5692 : ℕ := by
  run_tac
    let w := short (thin 10 0xbe401c7500ea1203322604cf110d3aea1a44442a063aea01d00be4201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4868 : ℕ := Short.expand stream stride rawCell5692
noncomputable def rawCell5693 : ℕ := by
  run_tac
    let w := short (thin 28 0x1500103ec0147880e17c80922d024fca0560a00546780f7850311d4035edc0d4770078fb00afa200a8480b48980d90b01a710860f110b80a20f75d41288884d24109bce21b4574269228500c752c03a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4869 : ℕ := Short.expand stream stride rawCell5693
noncomputable def rawCell5694 : ℕ := by
  run_tac
    let w := short (thin 40 0x2260203ec0287880c17c81722d014aca01df940941701d81d00705004a4e804c1f012771030ed60363540cbd60028cf03cf0a03e3a80b3db8108ee0071f6035f440c50900891301b216074e21031f5a0303940c7888480510bbbc2094484368648091110124820b79c4028ae80d24505818ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4870 : ℕ := Short.expand stream stride rawCell5694
noncomputable def rawCell5695 : ℕ := by
  run_tac
    let w := short (thin 10 0x86001bc700e7d10331e404cfa90d04ea1a40c42a8ae86924500bac201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4871 : ℕ := Short.expand stream stride rawCell5695
noncomputable def rawCell5696 : ℕ := by
  run_tac
    let w := short (thin 10 0x78801bc280e8fb032fa204cf8d0d21ba1a09d42af3886915d00a48a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4872 : ℕ := Short.expand stream stride rawCell5696
noncomputable def rawCell5697 : ℕ := by
  run_tac
    let w := short (thin 28 0x1350103c8014abc0e0f1009218024d640564dc054b200f952030f0a035e380d5420078ee00b20200a3ec0b3e880d8f201a614860f8d0b9f520f43741213a84d03109bc3a1b4f4426f02851e7102a2ba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4873 : ℕ := Short.expand stream stride rawCell5697
noncomputable def rawCell5698 : ℕ := by
  run_tac
    let w := short (thin 40 0x1f80203c8028abc0c0f101721801486201dac80940001d81700726e04a0a004c2081272a031106035dac0cbb900296403d2a403de140b3c7010a840071dc0364040c47d8087d101b1e4074c290352c143a4128c7c6848fa90b9e22090144367ae8082750120620b7874029e880de0505bce201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4874 : ℕ := Short.expand stream stride rawCell5698
noncomputable def rawCell5699 : ℕ := by
  run_tac
    let w := short (thin 10 0xabc01ca900e8ee03320204e3c50d30521a65742af0e8693d100bc0a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4875 : ℕ := Short.expand stream stride rawCell5699
noncomputable def rawCell5700 : ℕ := by
  run_tac
    let w := short (thin 35 0x26a0087080e0f20042af0363c405886006a188156b201500002a4dc0ab9501876b00aee400a59009ca9009785030f1c046a100a4770029010191f6019f4405c7900b30a40f1e2860f110d80a2133d7428c1486195d08a1ba0e09d41681882de1d0e27a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4876 : ℕ := Short.expand stream stride rawCell5700
noncomputable def rawCell5701 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2358)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4877 : ℕ := Short.expand stream stride rawCell5701
noncomputable def rawCell5702 : ℕ := by
  run_tac
    let w := short (thin 10 0x84801c6500e7b70331b804e904ad22121a73a42a88886924100bbb201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4878 : ℕ := Short.expand stream stride rawCell5702
noncomputable def rawCell5703 : ℕ := by
  run_tac
    let w := short (thin 10 0x7d801c6780e8ea032f6e04e960ad39c21a44242aeba86911100a48201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4879 : ℕ := Short.expand stream stride rawCell5703
noncomputable def rawCell5704 : ℕ := by
  run_tac
    let w := short (thin 28 0x13301054c0147900e0fb009212024d2205605c0553980f96403119e0363280d4a900778500af1c00a3a80b3db80d8dc01add4862960abd2094f73841288484dce909a1ba1b09d426818851d7502a22201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4880 : ℕ := Short.expand stream stride rawCell5704
noncomputable def rawCell5705 : ℕ := by
  run_tac
    let w := short (thin 40 0x20a02054c0287900c0fb01721201485601da440940781d93600702e04a07404c120128a6030e54035dc40cbb0802a7303d2c803e33c0b465010952006f0a035e380c4750087b701b1b8075ba90320ca033af40d4b054a904ab9f5a0903943679c8091090139d20b43740213a80d03105baea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4881 : ℕ := Short.expand stream stride rawCell5705
noncomputable def rawCell5706 : ℕ := by
  run_tac
    let w := short (thin 10 0x79001cb200e785032f1c04d3d50d2ee21a5cc42a86e86827500a06201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4882 : ℕ := Short.expand stream stride rawCell5706
noncomputable def rawCell5707 : ℕ := by
  run_tac
    let w := short (thin 35 0x2660087340e1530041e40363ec05884806a1581569101501e02a05c0ac5301877100aec200a9cc09cb20098cf0311940465480a3c280278e0191d4019edc05c6e00b6ea40e9ea860fad0d81ca133ce428bb886173108b9c20e442416e7482d0dd0e04ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4883 : ℕ := Short.expand stream stride rawCell5707
noncomputable def rawCell5708 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2366)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4884 : ℕ := Short.expand stream stride rawCell5708
noncomputable def rawCell5709 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4885 : ℕ := Short.expand stream stride rawCell5709
noncomputable def rawCell5710 : ℕ := by
  run_tac
    let w := short (thin 10 0xa9801d3980e8cf03319404d4c50d45da1a90c42ae7086910900b9d201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4886 : ℕ := Short.expand stream stride rawCell5710
noncomputable def rawCell5711 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2381)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4887 : ℕ := Short.expand stream stride rawCell5711
noncomputable def rawCell5712 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4888 : ℕ := Short.expand stream stride rawCell5712
noncomputable def rawCell5713 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2385)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4889 : ℕ := Short.expand stream stride rawCell5713
noncomputable def rawCell5714 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2386)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4890 : ℕ := Short.expand stream stride rawCell5714
noncomputable def rawCell5715 : ℕ := by
  run_tac
    let w := short (thin 10 0x7c001bb880e8d5032f5804cf2d0d1f5a1a03942aef086912100a19201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4891 : ℕ := Short.expand stream stride rawCell5715
noncomputable def rawCell5716 : ℕ := by
  run_tac
    let w := short (thin 28 0x13201039a0147080e0f80091fd024cfc0560000545300f72a030ee2035d840d44180776b00aee400a3540b3d600d8be01ad6c860f2d0ba04a0f3eb41207284cf39099e221b0144267ae851de102a24201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4892 : ℕ := Short.expand stream stride rawCell5716
noncomputable def rawCell5717 : ℕ := by
  run_tac
    let w := short (thin 40 0x21602039a0287080c0f80171fd0148ca01d9f80949701d80f00700004a0b804c1d01287e0311240363e00cc640028a603ce5403ddc40b3b0810883006ed6035dc80c46a8087ac01b17c075ad9031c420337340c7968490250bbba20945b436e188080e5011e720b3c440202880cf5d05bbc201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4893 : ℕ := Short.expand stream stride rawCell5717
noncomputable def rawCell5718 : ℕ := by
  run_tac
    let w := short (thin 10 0x70801b9500e76b032ee404dd190d52c15aa412aa788868051009eba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4894 : ℕ := Short.expand stream stride rawCell5718
noncomputable def rawCell5719 : ℕ := by
  run_tac
    let w := short (thin 35 0x264008a940e0e68041c20363e00587f406a3281567e01525c02a0000ac3f0188f800b19000a29809b95009771030ec204620c0a3b58027720191aa019eb005c5f00b6b640ee8c861dd10da2da1370c4294b0562904a89f5a0e03941679c82cf110e00a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4895 : ℕ := Short.expand stream stride rawCell5719
noncomputable def rawCell5720 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 2408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4896 : ℕ := Short.expand stream stride rawCell5720
noncomputable def rawCell5721 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5160)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4897 : ℕ := Short.expand stream stride rawCell5721
noncomputable def rawCell5722 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5181)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4898 : ℕ := Short.expand stream stride rawCell5722
noncomputable def rawCell5723 : ℕ := by
  run_tac
    let w := short (thin 10 0x73401c5300e771032ec204cc290d20ca1a3af42a7d68680e5009e7201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4899 : ℕ := Short.expand stream stride rawCell5723
noncomputable def rawCell5724 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5210)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4900 : ℕ := Short.expand stream stride rawCell5724
noncomputable def rawCell5725 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5253)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4901 : ℕ := Short.expand stream stride rawCell5725
noncomputable def rawCell5726 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4902 : ℕ := Short.expand stream stride rawCell5726
noncomputable def rawCell5727 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5294)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4903 : ℕ := Short.expand stream stride rawCell5727
noncomputable def rawCell5728 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4904 : ℕ := Short.expand stream stride rawCell5728
noncomputable def rawCell5729 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5364)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4905 : ℕ := Short.expand stream stride rawCell5729
noncomputable def rawCell5730 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5397)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4906 : ℕ := Short.expand stream stride rawCell5730
noncomputable def rawCell5731 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5421)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4907 : ℕ := Short.expand stream stride rawCell5731
noncomputable def rawCell5732 : ℕ := by
  run_tac
    let w := short (thin 10 0xa9401c3f00e8f803319004dcd50d1c421a37342aee886916d00b86201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4908 : ℕ := Short.expand stream stride rawCell5732
noncomputable def rawCell5733 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5445)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4909 : ℕ := Short.expand stream stride rawCell5733
noncomputable def rawCell5734 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5466)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4910 : ℕ := Short.expand stream stride rawCell5734
noncomputable def rawCell5735 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x33191461f7c9c8ccd2234468966260aae8395da36f478ab0140400a0000000000000000000000000,13), (0x9f99819deb0a8c391b499e621150e4e48f32fe1eb0cda9882aae4a4b44bd360578f5e102ce0157,14), (0xa22c79cfbd7f368409d4ccc88c9e6aaeb9dda1f508c1acb288cbcc01000b06400024000000000000,15), (0x40006c000200000220981400001983885606f1e27b892c4013066d222b0ec337d5c03b60428905,16), (0x5ce0e622129befbd547a3e48f9c81e8f02d54fdbf3b5eb24d02b305c0000aa400003800000000060,17), (0x3c00900010034000a600685c214000036843d5524e8a5d6a63d94a66309010dee6bcfd4b356be0e,18), (0x44008000003800000000000000000000000000003c00e00070010001a860028100100,19), (0x28004c000000000000900089e344ab49366b803b05cf6212b0e864f32ade97567099b20c0,20), (0x6000002a00000a000004000768b00008000000004400001000000002c0000000000000000010000,21), (0x2cdd554ca3bdb99c5c7e7f487624f0c34120200002200003a00008c000400000e001a00700000000,22), (0xc0748db30f071866d9684c814cf35bc7d78ebcb4c20e30fae9f99cf0574272662e7699f051e6b5,23), (0x680b00100002367264028000e0000f38000001b06000d829bdf4cbe0c05,24), (0x3e4c3ebab4d7bbad9e5bc5f232040f3001b00000000001800800173b958f02000481800001a00c00,25), (0xbc71cc8b97a7000a2a9175dce45e80b1806ceadaa2a1d5db7c3bc88cb2c5a8f5c79b5686380bbe15,26), (0x4a065e8ce18c3af1059d17545d42a82f7071908ba927a980c88af5cdf828190bec830e60e036439e,27), (0x2dd7daf5774c1d84c1fd0039200007001c00440000000002ef0014005abc0029e480069f8d6e36d2,28), (0x8605cbeecbcd0c30007b2c78ace5494b3db960a5891accecc20336ee7b76d891bcb4496553803bd3,29), (0x7e8d391d7a33ab6adf13b525883f53e50ccba0c22247185ca813a9c2447d8287a5dbb00e17175ef9,30), (0x42c7d368577cc7e2d6a2304d161e90d56630e0139c683d6c3d082b4b8c7b895679c01934a416f3ac,31), (0xf0014034007004d6deed0024700000c60a46d17eab29b3d8575f9e0018e003ac2188fa9010578979,32), (0x120f0014000000001b00030831e0f0000a0260074000540f00180c000b00000001430000000400,33), (0x2c00603600680000217000090700058000b8160000100480010000a0360038000001350000983c2,34), (0xcc8004800000000180097e241e0320000a0c001c050001a8060000028000500000640b000207001a,35), (0xaf1e29c785000d5062a7111401012f12dc0d01c0,36), (0x554e1b3dc7cb19b369271e4e0502a038000000000001e0000d6d19ce000000000002c00007122800,37), (0x82259349a9064130000e00619e30ae16b1bc10dc18ef5b47953f033511c62702cf3a25404041d0cd,38), (0x63aedd552f70ec63c886dac406e126001832d92e373c5c10eb02944a8000834f11d4120200,39), (0xbfaf6ce3dbd71690af2e9bf88b8441b84c64ee567bd4a9245287561a3cd4f4f4684d2054878370e0,40), (0x1c3966432905b37079e72eb738e1936fa83e16d6af1bc6656eb42b27e5db6f99adbc939c83e2ada7,41), (0x1678940000012c29e2d9f4ccd46b65300549a3bf70acb878d6fbdd5e757d8f504d735aa63,42), (0x48c0c2c4d9e91f33e853b6de50a4fb61b5ef2f125497c25800000000014000000000000000000000,43), (0xd8a9d5847c11a70e3533b72a08000b49ab20368ec7744dc65f1fc6632c5b9522268115a2f2e649b,44), (0x9b0b1155fb396b98d2d31f01ca46e3d280bcf2eee54efd4a690860d0cde7bc79268c808cea9da979,45), (0x91d7690ac92afb9e5f313e943d074ac1ba2e4ef5522cef590eab5c1d2f37c0ab8180e45b6dbb628f,46), (0x73d6c65687be9471b28d143736a35cc9c08f1955f2579eec0586a2a5a9b5c732b0d8cccaea04a691,47), (0xc150201906818040c95cf32cbb3a2bc74b44b8ed80329648be29a31d573c59eb5b72f6b2d112b5,48), (0x300f37b1c8c420018004001e04c00d6078f3000280005031702d400038000220f30000781c04412,49), (0x8a905c52d1237950f9e3c80af03c06647602807700320f404663c1e200c03ef49028120000500f00,50), (0xd04dac2f4d84fab4d883a54dde284ad308f94a678c8c7f4235aeeb05c5352509104f98a39bd33783,51), (0x1d3a32a94232d56cecb1c311eaa5fbaf775a9879482375991d20803354e12559267aaa782a20124e,52), (0xd1f8e60603352de147997f3b5a33aa70037d54b32c58755c0cc72e99a0d444af5bec1b957cc78d1b,53), (0xe8b3677a5aa7796386e86beee4dd892cd768d8f39461d1c2e53175298a4084340627ab23ca648f35,54), (0x3fb9c01b309a203165bb1a398e74ebb304b0c4831e47708094b4176baeba782d34638e069691a60c,55), (0x15b664f94a02f43e8d6e00501edad87479f5a64,56), (0x6f0d056200e710000000000000000000000000000000000000000000000000000000000000000000,57), (0x80000000000000003200000000000880000800000000000072680006698dabcc,58), (0x5c000000000000000000000000000000000000000000000000000000000000000000000000,59), (0x26851e6acf175a9421000148f7bb0496d64400c0014001c003c008001a,60), (0x1000000000a000000000000000088005001e00022500019002200780058000000000022000000,61), (0x30000b800e00000d8011002540200f0540904c160000090000000005001800000000140000000000,62), (0x42c043e8b5c10d0694048280882e0eb74714017000c0652a0380070034019c00000000000000007,63), (0x81fae9de39dcbb7de4db000000000000180000000000003dc000260000000081000000000000000c,64), (0x9000028140000000000000000054000008000000002602820088100000000c40000000bd9f582144,65), (0x1000005014064e0e8443abf4800000001d95a8f720c0aa8a1ad00b10e440881804c800,66), (0xd8000000000000004000501000000000000000140001e064000001400000003600001206cc000000,67), (0x881e54d3af8803b0601e256a0881000000000000b9d95a0f2d61a7cf5804dd3379eb400000000200,68), (0x4c000670060000d0070025e0600090000200400000000000000000000000140d000000000003400,69), (0xe16028360b83604801d06800b0300a838d0300c02800002005801c0300b014150041d0048050000,70), (0x240705a798dc1d0004004f797000a001a0bf40007801024160740300000681b488000902bc435a4,71), (0xc72000141902c030032003c10034060700d070150530005da0781e707980da60930ecb6821b0380d,72), (0x2c01026407d4802002004c00dd6b8f364061f583010d98c6094d2068016a0c0f06011a00006d15a,73), (0x160f032f003400200c00000000000000000000500a0b000900260e6c0000000e00007800e0001d,74), (0x5f311000bed44407e3312a38278360f755eb82007803b0000b0000004c0a07800180000240100000,75), (0xb1003000000017000881c00780092000e838000000002f500340c001e00014008090018750054,76), (0x13300000301a02000501c054820b004087000000803034001800f0600100000001009830006800,77), (0xa8000b0360e0280c0000030d97c04220025460722c4fc6a63c077c00641a00c007800a003a0581a0,78), (0x744c0b0172017b00200e0481c0681e040d02c0f80000093ce00500c0481905de0a83c00000001048,79), (0x3a000801f3004010041602c25ddd600280950f74300e0282855cd20a813a0441e6fa40003a9b5a76,80), (0x88300f010967400b83d300017f18050680bb28d90000004418074ad6c74002c0902bc084fad,81), (0xb801c005f9399c40f85e98000201c000000f020067598ea400600c000000103209a61bbdc0090360,82), (0x241a055cf055000601e05c150380205c07e219bbf800073a003c00101606a419402e30fa44c1767,83), (0x40380b9400200206e87c9300020080883405981e0680eddcc7a40000680614fc5003dcea2dc076c0,84), (0x4b5421b1aa2ee0f7af3ce8d71d15f69701e0001b5ea79580170181c0041101806b234ace80000300,85), (0x8b3527275e48c90f557aa4ea491468212e5f331ba14d146f133e3777585af49a64daf24d73849564,86), (0xb78cf566c2de133e9c0cad766f752e073562670779ad56d22191e7d6c6761c8be51ed3b830b15da,87), (0xc9055960f6c1744ccdc20f5b323b24c4a7cf3c4be13c96c451bc0d6c04fb2444ebb2c43d6a2112c4,88), (0x7a07761a38c2d6bc12e5a6012874d1a6c1186ba4666f23230,89)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def v824 : ℕ := Short.expand stream stride rawCell5735
noncomputable def rawCell5736 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 5466)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4911 : ℕ := Short.expand stream stride rawCell5736
noncomputable def rawCell5737 : ℕ := by
  run_tac
    let w := short (thin 10 0x6c401b6480e6de032f4004e7acad21d95a99b2ab1a056a1c0a0932a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4912 : ℕ := Short.expand stream stride rawCell5737
noncomputable def rawCell5738 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4913 : ℕ := Short.expand stream stride rawCell5738
noncomputable def rawCell5739 : ℕ := by
  run_tac
    let w := short (thin 10 0x5dc01bfc80e615032c4604e044ad48a95a9092aad465689a0a0b70941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4914 : ℕ := Short.expand stream stride rawCell5739
noncomputable def rawCell5740 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4915 : ℕ := Short.expand stream stride rawCell5740
noncomputable def rawCell5741 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4916 : ℕ := Short.expand stream stride rawCell5741
noncomputable def rawCell5742 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4917 : ℕ := Short.expand stream stride rawCell5742
noncomputable def rawCell5743 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4918 : ℕ := Short.expand stream stride rawCell5743
noncomputable def rawCell5744 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4919 : ℕ := Short.expand stream stride rawCell5744
noncomputable def rawCell5745 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4920 : ℕ := Short.expand stream stride rawCell5745
noncomputable def rawCell5746 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4921 : ℕ := Short.expand stream stride rawCell5746
noncomputable def rawCell5747 : ℕ := by
  run_tac
    let w := short (thin 10 0x7ec01ab480e600032f7e04de265d445cba16f2aa686568c48a0c48141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4922 : ℕ := Short.expand stream stride rawCell5747
noncomputable def rawCell5748 : ℕ := by
  run_tac
    let w := short (thin 10 0x48401a3b80e608032c0004d1c65d4574ba88b96a79e568d0ca0989141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4923 : ℕ := Short.expand stream stride rawCell5748
noncomputable def rawCell5749 : ℕ := by
  run_tac
    let w := short (thin 10 0x4b401a3800e5f5032c1004d14e5d437cba8ae96a658568f3ca09a1941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4924 : ℕ := Short.expand stream stride rawCell5749
noncomputable def rawCell5750 : ℕ := by
  run_tac
    let w := short (thin 10 0x71c01ab400e73b032bea04dd365d0b315a86f96b012568cb0a09e7941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4925 : ℕ := Short.expand stream stride rawCell5750
noncomputable def rawCell5751 : ℕ := by
  run_tac
    let w := short (thin 28 0xb30101ea0143e00e0e380912d024890054f44052a700f427030ad00351c00d2d900757800a8c4009cec0b2fa80d60801ae952e1d365ba29caf1662930df2ce2ba598bb95b8659671512d2024a2996141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4926 : ℕ := Short.expand stream stride rawCell5751
noncomputable def rawCell5752 : ℕ := by
  run_tac
    let w := short (thin 40 0xb50201ea0283e00c0e381712d014cae01d120091ea01d3ef0067a204946004a0c81241e03082203557c0ca3300254e03c84e03d5a00b2380105b2006af00351880c39d8085f501ac10075d2a533ba4a344b94ce9b2c914e5b871149829976fc528a1be514574ab1772830cb28e2a255c04941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4927 : ℕ := Short.expand stream stride rawCell5752
noncomputable def rawCell5753 : ℕ := by
  run_tac
    let w := short (thin 10 0x41401a1b80e487032b3204de025d24ccba7a196b1512ea24e508b4941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4928 : ℕ := Short.expand stream stride rawCell5753
noncomputable def rawCell5754 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e80199c00e46203290e04d35a5d2644ba49996b0cb2ea2a250c49ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4929 : ℕ := Short.expand stream stride rawCell5754
noncomputable def rawCell5755 : ℕ := by
  run_tac
    let w := short (thin 10 0x3e001a1380e5780328c404dd9a5d3db4ba4c896a2ee56a19650c544a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4930 : ℕ := Short.expand stream stride rawCell5755
noncomputable def rawCell5756 : ℕ := by
  run_tac
    let w := short (thin 28 0x310100c00143fc0e07c00907a0245bc0550140523f80f49903084e034ce00d2fe0075b200a99a0095e00b23100d48701a7412e1d9a5ba6b4af7b69529912cd266598c195b8bc9670b32d05dca2c32ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4931 : ℕ := Short.expand stream stride rawCell5756
noncomputable def rawCell5757 : ℕ := by
  run_tac
    let w := short (thin 40 0x470200c00283fc0c07c01707a0149aa01cb780914b81d2a700680a048f44049788122e103083e0350440c98d00247f03c93203d09c0b19c0105fc006b640353340c2bc00846201a90e074e82531d14a31c794cecd2c935a5bba6ca94539768e32893225124ccab18328317928e166558bb941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4932 : ℕ := Short.expand stream stride rawCell5757
noncomputable def rawCell5758 : ℕ := by
  run_tac
    let w := short (thin 10 0x3e801a5680e4cd032b0a04e76a5d2b94ba8f296b1792ea166508a6141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4933 : ℕ := Short.expand stream stride rawCell5758
noncomputable def rawCell5759 : ℕ := by
  run_tac
    let w := short (thin 10 0x3fc01a4c80e5b203299a04e2ca5d43ecba57296a30656a2f250c2cca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4934 : ℕ := Short.expand stream stride rawCell5759
noncomputable def rawCell5760 : ℕ := by
  run_tac
    let w := short (thin 28 0x6d0101d00146080e07f8090fa02469205566c052e900f5dd0309320352b40d3b98075fc00ac1a0096c80b26680d58501b0a12e22ca5bced4af87d952ae52ce3ca59a1515b0692a655e55060ca2c5e4a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4935 : ℕ := Short.expand stream stride rawCell5760
noncomputable def rawCell5761 : ℕ := by
  run_tac
    let w := short (thin 40 0xae0201d00286080c07f8170fa014a0e01cd24091e601d474006b3604901404a15012456030b5a03507c0ca108025d203cbba03d2640b256810773006bf80358340c2d90084cd01ab0a0761425324e4a355194d1652ca76a5bbb34a94d6976f012895ca514794ab42a2820d250cabca58c1941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4936 : ℕ := Short.expand stream stride rawCell5761
noncomputable def rawCell5762 : ℕ := by
  run_tac
    let w := short (thin 10 0x60801aee80e5fc032c1a04d334ad0ba15a1cd2aa8545681a4a0957941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4937 : ℕ := Short.expand stream stride rawCell5762
noncomputable def rawCell5763 : ℕ := by
  run_tac
    let w := short (thin 35 0xda0083480e0740041820361fe0583e806a8381534901479802966c0aa2b01841f00a84200974809aee80949903095a045dcc0a2fe00260d018b6401933405ac280b85094e99a561d9a5da6b4b37809682e8560734a8c3ecae5729571e52ad0a8ae034941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4938 : ℕ := Short.expand stream stride rawCell5763
noncomputable def rawCell5764 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 760)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4939 : ℕ := Short.expand stream stride rawCell5764
noncomputable def rawCell5765 : ℕ := by
  run_tac
    let w := short (thin 10 0x3e401abc80e477032ad204cf5a5d426cba0fd2ab15d2ea22e508b7941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4940 : ℕ := Short.expand stream stride rawCell5765
noncomputable def rawCell5766 : ℕ := by
  run_tac
    let w := short (thin 10 0x1dc01a3700e4700328ee04c71e5d403cba84d96b0df2ea2ba50c45ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4941 : ℕ := Short.expand stream stride rawCell5766
noncomputable def rawCell5767 : ℕ := by
  run_tac
    let w := short (thin 10 0x3d401aa700e5680328e004ce8a5d07a15a80796a2cc56a1be50c574a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t4942 : ℕ := Short.expand stream stride rawCell5767
noncomputable def wireM41R28S0 : ℕ × ℕ := by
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
    let x ← collect [1600, 1601, 1608, 1613, 1634, 1635, 2102, 2107, 2124, 2125, 2126, 2127]
    let y ← collect [5630, 5631, 5632, 5633, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM41R28S0 : Bundle.Follows s 35184372088832 wireM41R28S0.1 wireM41R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM41R28S1 : ℕ × ℕ := by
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
    let x ← collect [2132, 2137, 2141, 2146, 2150, 2167, 2172, 2178, 2182, 2189, 2194, 2198]
    let y ← collect [5648, 5649, 5650, 5651, 5652, 5658, 5659, 5660, 5661, 5663, 5664, 5665]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM41R28S1 : Bundle.Follows s 35184372088832 wireM41R28S1.1 wireM41R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM41R28S2 : ℕ × ℕ := by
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
    let x ← collect [2203, 2210, 2214, 2219, 2223, 2229, 2234, 2239, 2244, 2249, 2258, 2265]
    let y ← collect [5666, 5667, 5668, 5669, 5670, 5672, 5673, 5674, 5675, 5676, 5677, 5678]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM41R28S2 : Bundle.Follows s 35184372088832 wireM41R28S2.1 wireM41R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM41R28S3 : ℕ × ℕ := by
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
    let x ← collect [2262, 2271, 2276, 2280, 2298, 2358, 2366, 2367, 2381, 2383, 2385, 2386]
    let y ← collect [5679, 5680, 5681, 5682, 5689, 5701, 5708, 5709, 5711, 5712, 5713, 5714]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM41R28S3 : Bundle.Follows s 35184372088832 wireM41R28S3.1 wireM41R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM41R28S4 : ℕ × ℕ := by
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
    let x ← collect [2408, 5160, 5181, 5210, 5253, 5273, 5294, 5341, 5364, 5397, 5421, 5445]
    let y ← collect [5720, 5721, 5722, 5724, 5725, 5726, 5727, 5728, 5729, 5730, 5731, 5733]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM41R28S4 : Bundle.Follows s 35184372088832 wireM41R28S4.1 wireM41R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

noncomputable def wireM41R28S5 : ℕ × ℕ := by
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
    let x ← collect [5466, 650, 703, 705, 707, 710, 718, 722, 740, 760]
    let y ← collect [5734, 5738, 5740, 5741, 5742, 5743, 5744, 5745, 5746, 5764]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM41R28S5 : Bundle.Follows s 35184372088832 wireM41R28S5.1 wireM41R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q4799 : Good s t4799 := shift hs t4799 35185479385120 0x24f00587b001000010e0057d7000a0001150057fa00180001b800583a001700012700585e000a0003cd00349f00070005e000323f00120008620031ac001d0008740031a8000300087100319200120009810031cd000900088d0031ba001200057c0031a600180005880031a5000d0006fa0031db00190005c00031f90002000706003290001e0005af0031f4000f00071600320200160005d6003204001000074b0032a9000300071800321e000d0005f0003248001800086f00333300080007640032ea000d0007300033b6001d001db30016ab0006001dc000127c0003001a150012fc0006001dd70012d800120019cb00130d001700224d001a5b0009001eb00015e2001b001e48001a890002001e960013d10002001e820017f6000b0022ba0017f40001001ec00013bb0003001e77001826000b0026be00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4800 : Good s t4800 := shift hs t4800 35185479386113 0x12e0074e500030005ca0057d7000e0005f000583a001900073200585e0013001ea30031a5001a001a81003202001a001e730032040015001ec0003333001a001e770032ea000100227e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4801 : Good s t4801 := shift hs t4801 35185479386144 0x1150074e500030005af0057d7000e00071800583a00190005f000585e0013001dfd0031a5001a001e10003202001a001a8100320400150022ba003333001a001ec00032ea0001001e770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4802 : Good s t4802 := shift hs t4802 35185479386112 0x8d0074e5000800011f0057d700050001c50057fa001c00011500583a000900012e00585e00120004c800323f00150009a5003192000a0007cc003290000f0007d40031f400180005af003202000d0005ca003204001a0009200032a9000700074b00321e000500075f003248000200071800333300160005f00032ea000d0007320033b6000d001d530016ab0018001dfd0012d80017001ea300130d000f001e100017b80009001a810013d10013001e730017f600130023710017f4001b0020020013bb00130022e000182600140022ba00235e0005001ec0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4803 : Good s t4803 := shift hs t4803 35185479386112 0x28300587b001000011f0057d7000a0001c50057fa001800011500583a001700012e00585e000a0002b000349f00070004c800323f00120008960031ac001d0008b10031a800030009a500319200120008710031cd00090008c10031ba00120005860031a600180006d50031a5000d0005880031db00190005a10031f900020007cc003290001e0007d40031f4000f0005af00320200160005ca00320400100009200032a9000300074b00321e000d00075f003248001800071800333300080005f00032ea000d0007320033b6001d001d530016ab000600195300127c000300199b0012fc0006001dfd0012d80012001ea300130d0017001dd7001a5b00090019cb0015e2001b001df8001a890002001a810013d10002001e730017f6000b0023710017f400010020020013bb00030022e0001826000b0022ba00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4804 : Good s t4804 := shift hs t4804 35185479387136 0x1c50074e500030007d40057d7000e00074b00583a001900075f00585e00130023a20031a5001a001ff4003202001a0020030032040015002371003333001a0020020032ea00010022e00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4805 : Good s t4805 := shift hs t4805 35185479386112 0x8d0074e500020001170057e4001c00011f0057d700040001c50057fa001b00011500583a001600012e00585e000d0002b000349f00150004c800323f000a0008960031ac000a0009a500319200150005860031a600180005880031db00050005a10031f900020007cc00329000130007d40031f400090005af00320200180005ca00320400110009200032a9001400074b00321e000200075f003248000c00071800333300060005f00032ea000b0007320033b6000b001d530016ab00070023a20016fc0018001dd7001a5b001b0019cb0015e20013001df8001a890014001ff400139a00180020030013970011001e100017b8000e001a810013d1000b001e730017f6000b0023710017f4001c0020020013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4806 : Good s t4806 := Bundle.recover ready fiveMask_ok wiredM41R28S0 0 (by decide) t4806 q1406 (by decide +kernel) (by decide +kernel)
lemma q4807 : Good s t4807 := Bundle.recover ready fiveMask_ok wiredM41R28S0 5 (by decide) t4807 p194 (by decide +kernel) (by decide +kernel)
noncomputable def cells87 : List ℕ := [rawCell5568, rawCell5569, rawCell5570, rawCell5571, rawCell5572, rawCell5573, rawCell5574, rawCell5575, rawCell5576, rawCell5577, rawCell5578, rawCell5579, rawCell5580, rawCell5581, rawCell5582, rawCell5583, rawCell5584, rawCell5585, rawCell5586, rawCell5587, rawCell5588, rawCell5589, rawCell5590, rawCell5591, rawCell5592, rawCell5593, rawCell5594, rawCell5595, rawCell5596, rawCell5597, rawCell5598, rawCell5599, rawCell5600, rawCell5601, rawCell5602, rawCell5603, rawCell5604, rawCell5605, rawCell5606, rawCell5607, rawCell5608, rawCell5609, rawCell5610, rawCell5611, rawCell5612, rawCell5613, rawCell5614, rawCell5615, rawCell5616, rawCell5617, rawCell5618, rawCell5619, rawCell5620, rawCell5621, rawCell5622, rawCell5623, rawCell5624, rawCell5625, rawCell5626, rawCell5627, rawCell5628, rawCell5629, rawCell5630, rawCell5631]
noncomputable def group87 : Short.Bucket s stream stride := ⟨cells87,by decide +kernel,directPush (x:=rawCell5568) (by decide +kernel) q4746 (directPush (x:=rawCell5569) (by decide +kernel) q4747 (directPush (x:=rawCell5570) (by decide +kernel) q4748 (directPush (x:=rawCell5571) (by decide +kernel) q4749 (directPush (x:=rawCell5572) (by decide +kernel) q4750 (directPush (x:=rawCell5573) (by decide +kernel) q4751 (directPush (x:=rawCell5574) (by decide +kernel) q4752 (directPush (x:=rawCell5575) (by decide +kernel) q4753 (directPush (x:=rawCell5576) (by decide +kernel) q4754 (directPush (x:=rawCell5577) (by decide +kernel) q4755 (directPush (x:=rawCell5578) (by decide +kernel) q4756 (directPush (x:=rawCell5579) (by decide +kernel) q4757 (directPush (x:=rawCell5580) (by decide +kernel) q4758 (directPush (x:=rawCell5581) (by decide +kernel) q4759 (directPush (x:=rawCell5582) (by decide +kernel) q4760 (directPush (x:=rawCell5583) (by decide +kernel) q4761 (directPush (x:=rawCell5584) (by decide +kernel) q4762 (directPush (x:=rawCell5585) (by decide +kernel) q4763 (directPush (x:=rawCell5586) (by decide +kernel) q4764 (directPush (x:=rawCell5587) (by decide +kernel) q4765 (directPush (x:=rawCell5588) (by decide +kernel) q4766 (directPush (x:=rawCell5589) (by decide +kernel) q4767 (directPush (x:=rawCell5590) (by decide +kernel) q4768 (directPush (x:=rawCell5591) (by decide +kernel) q4769 (directPush (x:=rawCell5592) (by decide +kernel) q4770 (directPush (x:=rawCell5593) (by decide +kernel) q4771 (directPush (x:=rawCell5594) (by decide +kernel) q4772 (directPush (x:=rawCell5595) (by decide +kernel) q4773 (directPush (x:=rawCell5596) (by decide +kernel) q4774 (directPush (x:=rawCell5597) (by decide +kernel) q4775 (directPush (x:=rawCell5598) (by decide +kernel) q4776 (directPush (x:=rawCell5599) (by decide +kernel) q4777 (directPush (x:=rawCell5600) (by decide +kernel) q4778 (directPush (x:=rawCell5601) (by decide +kernel) q4779 (directPush (x:=rawCell5602) (by decide +kernel) q4780 (directPush (x:=rawCell5603) (by decide +kernel) q4781 (directPush (x:=rawCell5604) (by decide +kernel) q4782 (directPush (x:=rawCell5605) (by decide +kernel) q4783 (directPush (x:=rawCell5606) (by decide +kernel) q4784 (directPush (x:=rawCell5607) (by decide +kernel) q4785 (directPush (x:=rawCell5608) (by decide +kernel) q4786 (directPush (x:=rawCell5609) (by decide +kernel) q4787 (directPush (x:=rawCell5610) (by decide +kernel) q4788 (directPush (x:=rawCell5611) (by decide +kernel) q4789 (directPush (x:=rawCell5612) (by decide +kernel) q4790 (directPush (x:=rawCell5613) (by decide +kernel) q4791 (directPush (x:=rawCell5614) (by decide +kernel) q4792 (directPush (x:=rawCell5615) (by decide +kernel) p822 (directPush (x:=rawCell5616) (by decide +kernel) q4793 (directPush (x:=rawCell5617) (by decide +kernel) p823 (directPush (x:=rawCell5618) (by decide +kernel) q4794 (directPush (x:=rawCell5619) (by decide +kernel) q4795 (directPush (x:=rawCell5620) (by decide +kernel) q4796 (directPush (x:=rawCell5621) (by decide +kernel) q4797 (directPush (x:=rawCell5622) (by decide +kernel) q4798 (directPush (x:=rawCell5623) (by decide +kernel) q4799 (directPush (x:=rawCell5624) (by decide +kernel) q4800 (directPush (x:=rawCell5625) (by decide +kernel) q4801 (directPush (x:=rawCell5626) (by decide +kernel) q4802 (directPush (x:=rawCell5627) (by decide +kernel) q4803 (directPush (x:=rawCell5628) (by decide +kernel) q4804 (directPush (x:=rawCell5629) (by decide +kernel) q4805 (directPush (x:=rawCell5630) (by decide +kernel) q4806 (directPush (x:=rawCell5631) (by decide +kernel) q4807 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q4808 : Good s t4808 := Bundle.recover ready fiveMask_ok wiredM41R28S0 10 (by decide) t4808 p196 (by decide +kernel) (by decide +kernel)
lemma q4809 : Good s t4809 := Bundle.recover ready fiveMask_ok wiredM41R28S0 15 (by decide) t4809 p198 (by decide +kernel) (by decide +kernel)
lemma q4810 : Good s t4810 := shift hs t4810 35185479417857 0x1360074e500030007170057d7000e0005d600583a001900072e00585e001300199b0031a5001a001e44003202001a0022a10032040015001e96003333001a001e820032ea00010022a30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4811 : Good s t4811 := shift hs t4811 35185479417888 0x10e0074e500030007060057d7000e00071600583a00190005d600585e00130019530031a5001a00228a003202001a001e440032040015002265003333001a001e960032ea0001001e820033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4812 : Good s t4812 := shift hs t4812 35185479417856 0x7e0074e500080001bd0057d7000500011f0057fa001c00010e00583a000900013600585e00120004d400323f00150008b1003192000a000911003290000f0007cc0031f40018000706003202000d000717003204001a0007d40032a900070005af00321e00050005ca003248000200071600333300160005d60032ea000d00072e0033b6000d0021b30016ab00180019530012d8001700199b00130d000f00228a0017b80009001e440013d100130022a10017f60013001e100017f4001b001a810013bb0013001e73001826001400226500235e0005001e96001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4813 : Good s t4813 := shift hs t4813 35185479417856 0x26b00587b00100001bd0057d7000a00011f0057fa001800010e00583a001700013600585e000a00029900349f00070004d400323f001200088e0031ac001d0009d80031a800030008b100319200120008740031cd00090008970031ba00120006eb0031a600180005860031a5000d00057c0031db00190005890031f90002000911003290001e0007cc0031f4000f000706003202001600071700320400100007d40032a900030005af00321e000d0005ca003248001800071600333300080005d60032ea000d00072e0033b6001d0021b30016ab0006001e5200127c0003001df20012fc00060019530012d8001200199b00130d0017001dc0001a5b0009001a150015e2001b001d7f001a890002001e440013d100020022a10017f6000b001e100017f40001001a810013bb0003001e73001826000b00226500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4814 : Good s t4814 := shift hs t4814 35185479418880 0x11f0074e500030007cc0057d7000e0005af00583a00190005ca00585e0013001f910031a5001a001fc1003202001a00202a0032040015001e10003333001a001a810032ea0001001e730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4815 : Good s t4815 := shift hs t4815 35185479417856 0x7e0074e500020001160057e4001c0001bd0057d7000400011f0057fa001b00010e00583a001600013600585e000d00029900349f00150004d400323f000a00088e0031ac000a0008b100319200150006eb0031a6001800057c0031db00050005890031f9000200091100329000130007cc0031f40009000706003202001800071700320400110007d40032a900140005af00321e00020005ca003248000c00071600333300060005d60032ea000b00072e0033b6000b0021b30016ab0007001f910016fc0018001dc0001a5b001b001a150015e20013001d7f001a890014001fc100139a001800202a001397001100228a0017b8000e001e440013d1000b0022a10017f6000b001e100017f4001c001a810013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4816 : Good s t4816 := Bundle.recover ready fiveMask_ok wiredM41R28S0 20 (by decide) t4816 q1434 (by decide +kernel) (by decide +kernel)
lemma q4817 : Good s t4817 := Bundle.recover ready fiveMask_ok wiredM41R28S0 25 (by decide) t4817 p200 (by decide +kernel) (by decide +kernel)
lemma q4818 : Good s t4818 := Bundle.recover ready fiveMask_ok wiredM41R28S0 30 (by decide) t4818 p219 (by decide +kernel) (by decide +kernel)
lemma q4819 : Good s t4819 := Bundle.recover ready fiveMask_ok wiredM41R28S0 35 (by decide) t4819 p221 (by decide +kernel) (by decide +kernel)
lemma q4820 : Good s t4820 := Bundle.recover ready fiveMask_ok wiredM41R28S0 40 (by decide) t4820 q1901 (by decide +kernel) (by decide +kernel)
lemma q4821 : Good s t4821 := Bundle.recover ready fiveMask_ok wiredM41R28S0 45 (by decide) t4821 q1902 (by decide +kernel) (by decide +kernel)
lemma q4822 : Good s t4822 := Bundle.recover ready fiveMask_ok wiredM41R28S0 50 (by decide) t4822 q1903 (by decide +kernel) (by decide +kernel)
lemma q4823 : Good s t4823 := Bundle.recover ready fiveMask_ok wiredM41R28S0 55 (by decide) t4823 p223 (by decide +kernel) (by decide +kernel)
lemma q4824 : Good s t4824 := Bundle.recover ready fiveMask_ok wiredM41R28S1 0 (by decide) t4824 p225 (by decide +kernel) (by decide +kernel)
lemma q4825 : Good s t4825 := Bundle.recover ready fiveMask_ok wiredM41R28S1 5 (by decide) t4825 p227 (by decide +kernel) (by decide +kernel)
lemma q4826 : Good s t4826 := Bundle.recover ready fiveMask_ok wiredM41R28S1 10 (by decide) t4826 p229 (by decide +kernel) (by decide +kernel)
lemma q4827 : Good s t4827 := Bundle.recover ready fiveMask_ok wiredM41R28S1 15 (by decide) t4827 p231 (by decide +kernel) (by decide +kernel)
lemma q4828 : Good s t4828 := Bundle.recover ready fiveMask_ok wiredM41R28S1 20 (by decide) t4828 p233 (by decide +kernel) (by decide +kernel)
lemma q4829 : Good s t4829 := shift hs t4829 35185480433665 0x1200074e500030005890057d7000e0005c000583a00190006e900585e0013001da90031a5001a001a15003202001a001d7f0032040015001eb0003333001a001e480032ea00010022160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4830 : Good s t4830 := shift hs t4830 35185480433696 0x10d0074e5000300057c0057d7000e0006fa00583a00190005c000585e0013001d830031a5001a001dc0003202001a001a15003204001500224d003333001a001eb00032ea0001001e480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4831 : Good s t4831 := shift hs t4831 35185480433664 0x7f0074e500080001160057d700050001170057fa001c00010d00583a000900012000585e00120004b000323f0015000896003192000a0006eb003290000f0005860031f4001800057c003202000d000589003204001a0006d50032a9000700058800321e00050005a100324800020006fa00333300160005c00032ea000d0006e90033b6000d0021440016ab0018001d830012d80017001da900130d000f001dc00017b80009001a150013d10013001d7f0017f60013001dd70017f4001b0019cb0013bb0013001df8001826001400224d00235e0005001eb0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4832 : Good s t4832 := shift hs t4832 35185480434688 0x1170074e500030005860057d7000e00058800583a00190005a100585e00130022600031a5001a001953003202001a00199b0032040015001dd7003333001a0019cb0032ea0001001df80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4833 : Good s t4833 := shift hs t4833 35185480433664 0x7f0074e500020001b40057e4001c0001160057d700040001170057fa001b00010d00583a001600012000585e000d0002cf00349f00150004b000323f000a0009c60031ac000a00089600319200150006e30031a600180007190031db000500070f0031f900020006eb00329000130005860031f4000900057c003202001800058900320400110006d50032a9001400058800321e00020005a1003248000c0006fa00333300060005c00032ea000b0006e90033b6000b0021440016ab00070022600016fc0018002288001a5b001b001ecd0015e200130021c8001a89001400195300139a001800199b0013970011001dc00017b8000e001a150013d1000b001d7f0017f6000b001dd70017f4001c0019cb0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4834 : Good s t4834 := Bundle.recover ready fiveMask_ok wiredM41R28S1 25 (by decide) t4834 p235 (by decide +kernel) (by decide +kernel)
lemma q4835 : Good s t4835 := Bundle.recover ready fiveMask_ok wiredM41R28S1 30 (by decide) t4835 p237 (by decide +kernel) (by decide +kernel)
lemma q4836 : Good s t4836 := Bundle.recover ready fiveMask_ok wiredM41R28S1 35 (by decide) t4836 p239 (by decide +kernel) (by decide +kernel)
lemma q4837 : Good s t4837 := Bundle.recover ready fiveMask_ok wiredM41R28S1 40 (by decide) t4837 p241 (by decide +kernel) (by decide +kernel)
lemma q4838 : Good s t4838 := shift hs t4838 35185480466432 0x1160074e500030006eb0057d7000e00057c00583a001900058900585e0013001d530031a5001a001e52003202001a001df20032040015001dc0003333001a001a150032ea0001001d7f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4839 : Good s t4839 := Bundle.recover ready fiveMask_ok wiredM41R28S1 45 (by decide) t4839 p243 (by decide +kernel) (by decide +kernel)
lemma q4840 : Good s t4840 := Bundle.recover ready fiveMask_ok wiredM41R28S1 50 (by decide) t4840 p245 (by decide +kernel) (by decide +kernel)
lemma q4841 : Good s t4841 := Bundle.recover ready fiveMask_ok wiredM41R28S1 55 (by decide) t4841 p247 (by decide +kernel) (by decide +kernel)
lemma q4842 : Good s t4842 := Bundle.recover ready fiveMask_ok wiredM41R28S2 0 (by decide) t4842 p249 (by decide +kernel) (by decide +kernel)
lemma q4843 : Good s t4843 := Bundle.recover ready fiveMask_ok wiredM41R28S2 5 (by decide) t4843 p252 (by decide +kernel) (by decide +kernel)
lemma q4844 : Good s t4844 := Bundle.recover ready fiveMask_ok wiredM41R28S2 10 (by decide) t4844 p254 (by decide +kernel) (by decide +kernel)
lemma q4845 : Good s t4845 := Bundle.recover ready fiveMask_ok wiredM41R28S2 15 (by decide) t4845 p256 (by decide +kernel) (by decide +kernel)
lemma q4846 : Good s t4846 := Bundle.recover ready fiveMask_ok wiredM41R28S2 20 (by decide) t4846 p258 (by decide +kernel) (by decide +kernel)
lemma q4847 : Good s t4847 := shift hs t4847 35185481482240 0x1b40074e500030006e30057d7000e00071900583a001900070f00585e001300224c0031a5001a001db3003202001a001d970032040015002288003333001a001ecd0032ea00010021c80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4848 : Good s t4848 := Bundle.recover ready fiveMask_ok wiredM41R28S2 25 (by decide) t4848 p260 (by decide +kernel) (by decide +kernel)
lemma q4849 : Good s t4849 := Bundle.recover ready fiveMask_ok wiredM41R28S2 30 (by decide) t4849 p262 (by decide +kernel) (by decide +kernel)
lemma q4850 : Good s t4850 := Bundle.recover ready fiveMask_ok wiredM41R28S2 35 (by decide) t4850 p264 (by decide +kernel) (by decide +kernel)
lemma q4851 : Good s t4851 := Bundle.recover ready fiveMask_ok wiredM41R28S2 40 (by decide) t4851 p266 (by decide +kernel) (by decide +kernel)
lemma q4852 : Good s t4852 := Bundle.recover ready fiveMask_ok wiredM41R28S2 45 (by decide) t4852 p268 (by decide +kernel) (by decide +kernel)
lemma q4853 : Good s t4853 := Bundle.recover ready fiveMask_ok wiredM41R28S2 50 (by decide) t4853 p272 (by decide +kernel) (by decide +kernel)
lemma q4854 : Good s t4854 := Bundle.recover ready fiveMask_ok wiredM41R28S2 55 (by decide) t4854 p275 (by decide +kernel) (by decide +kernel)
lemma q4855 : Good s t4855 := Bundle.recover ready fiveMask_ok wiredM41R28S3 0 (by decide) t4855 p274 (by decide +kernel) (by decide +kernel)
lemma q4856 : Good s t4856 := Bundle.recover ready fiveMask_ok wiredM41R28S3 5 (by decide) t4856 p277 (by decide +kernel) (by decide +kernel)
lemma q4857 : Good s t4857 := Bundle.recover ready fiveMask_ok wiredM41R28S3 10 (by decide) t4857 p279 (by decide +kernel) (by decide +kernel)
lemma q4858 : Good s t4858 := Bundle.recover ready fiveMask_ok wiredM41R28S3 15 (by decide) t4858 p281 (by decide +kernel) (by decide +kernel)
lemma q4859 : Good s t4859 := shift hs t4859 35185512939521 0x2860074e500030008970057d7000e00088d00583a00190009ba00585e00130023a70031a5001a0023dc003202001a0026d1003204001500273b003333001a0027210032ea00010029b40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4860 : Good s t4860 := shift hs t4860 35185512939552 0x24f0074e500030008740057d7000e00098100583a001900088d00585e00130023ab0031a5001a002741003202001a0023dc0032040015002a1a003333001a00273b0032ea00010027210033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4861 : Good s t4861 := shift hs t4861 35185512939520 0x18b0074e5000800026b0057d700050002830057fa001c00024f00583a000900028600585e001200084500323f0015000b10003192000a0009d8003290000f0008b10031f40018000874003202000d000897003204001a0009a50032a9000700087100321e00050008c10032480002000981003333001600088d0032ea000d0009ba0033b6000d0027df0016ab00180023ab0012d800170023a700130d000f0027410017b800090023dc0013d100130026d10017f600130026ed0017f4001b0024480013bb00130027130018260014002a1a00235e000500273b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4862 : Good s t4862 := shift hs t4862 35185512939520 0x5ef00587b001000026b0057d7000a0002830057fa001800024f00583a001700028600585e000a00064300349f000700084500323f0012000b120031ac001d000b140031a80003000b100031920012000af70031cd0009000b0f0031ba001200088e0031a600180008960031a5000d0008620031db001900089c0031f900020009d8003290001e0008b10031f4000f000874003202001600089700320400100009a50032a9000300087100321e000d0008c10032480018000981003333000800088d0032ea000d0009ba0033b6001d0027df0016ab000600236800127c00030023780012fc00060023ab0012d800120023a700130d0017002709001a5b00090023a00015e2001b002711001a8900020023dc0013d100020026d10017f6000b0026ed0017f400010024480013bb0003002713001826000b002a1a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4863 : Good s t4863 := shift hs t4863 35185512940544 0x2830074e500030008b10057d7000e00087100583a00190008c100585e00130026d70031a5001a002380003202001a00240100320400150026ed003333001a0024480032ea00010027130033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4864 : Good s t4864 := shift hs t4864 35185512939520 0x18b0074e5000200025a0057e4001c00026b0057d700040002830057fa001b00024f00583a001600028600585e000d00064300349f001500084500323f000a000b120031ac000a000b10003192001500088e0031a600180008620031db000500089c0031f900020009d800329000130008b10031f40009000874003202001800089700320400110009a50032a9001400087100321e00020008c1003248000c000981003333000600088d0032ea000b0009ba0033b6000b0027df0016ab00070026d70016fc0018002709001a5b001b0023a00015e20013002711001a89001400238000139a001800240100139700110027410017b8000e0023dc0013d1000b0026d10017f6000b0026ed0017f4001c0024480013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4865 : Good s t4865 := Bundle.recover ready fiveMask_ok wiredM41R28S3 20 (by decide) t4865 p283 (by decide +kernel) (by decide +kernel)
lemma q4866 : Good s t4866 := shift hs t4866 35186519572482 0x2e40074e500030008dc0057d7000e00090b00583a0019000a2800585e00130024390031a5001a0024f2003202001a0027d8003204001500282a003333001a00281a0032ea0001002b100033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4867 : Good s t4867 := shift hs t4867 35186519572513 0x22d0074e500030007b70057d7000e00091300583a001900090b00585e00130020760031a5001a0024a6003202001a0024f20032040015002869003333001a00282a0032ea000100281a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4868 : Good s t4868 := shift hs t4868 35186519572544 0x2f90074e500030008ea0057d7000e000a1200583a001900091300585e00130024260031a5001a0027bf003202001a0024a60032040015002b5f003333001a0028690032ea000100282a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4869 : Good s t4869 := shift hs t4869 35186519572512 0x1500074e500080001f60057d700050001e20057fa001c0002f900583a000900022d00585e00120007e500323f0015000828003192000a0008cf003290000f0007850031f400180008ea003202000d0007b7003204001a0008ee0032a900070008fb00321e00050007d10032480002000a1200333300160009130032ea000d00090b0033b6000d0023ea0016ab00180024260012d8001700207600130d000f0027bf0017b800090024a60013d100130024f20017f600130027fe0017f4001b0024b90013bb00130024f30018260014002b5f00235e0005002869001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4870 : Good s t4870 := shift hs t4870 35186519572512 0x22600587b00100001f60057d7000a0001e20057fa00180002f900583a001700022d00585e000a00056500349f00070007e500323f001200082e0031ac001d00081d0031a80003000828003192001200093a0031cd000900083e0031ba00120007710031a6001800076b0031a5000d0008d50031db00190007ac0031f900020008cf003290001e0007850031f4000f0008ea00320200160007b700320400100008ee0032a900030008fb00321e000d0007d10032480018000a1200333300080009130032ea000d00090b0033b6001d0023ea0016ab000600244d00127c000300209b0012fc00060024260012d8001200207600130d00170027da001a5b00090024aa0015e2001b002494001a8900020024a60013d100020024f20017f6000b0027fe0017f400010024b90013bb00030024f3001826000b002b5f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4871 : Good s t4871 := shift hs t4871 35186519573505 0x2180074e5000300078e0057d7000e0007d100583a00190008f200585e001300244c0031a5001a0020ff003202001a00246e00320400150024b9003333001a0024f30032ea00010027ba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells88 : List ℕ := [rawCell5632, rawCell5633, rawCell5634, rawCell5635, rawCell5636, rawCell5637, rawCell5638, rawCell5639, rawCell5640, rawCell5641, rawCell5642, rawCell5643, rawCell5644, rawCell5645, rawCell5646, rawCell5647, rawCell5648, rawCell5649, rawCell5650, rawCell5651, rawCell5652, rawCell5653, rawCell5654, rawCell5655, rawCell5656, rawCell5657, rawCell5658, rawCell5659, rawCell5660, rawCell5661, rawCell5662, rawCell5663, rawCell5664, rawCell5665, rawCell5666, rawCell5667, rawCell5668, rawCell5669, rawCell5670, rawCell5671, rawCell5672, rawCell5673, rawCell5674, rawCell5675, rawCell5676, rawCell5677, rawCell5678, rawCell5679, rawCell5680, rawCell5681, rawCell5682, rawCell5683, rawCell5684, rawCell5685, rawCell5686, rawCell5687, rawCell5688, rawCell5689, rawCell5690, rawCell5691, rawCell5692, rawCell5693, rawCell5694, rawCell5695]
noncomputable def group88 : Short.Bucket s stream stride := ⟨cells88,by decide +kernel,directPush (x:=rawCell5632) (by decide +kernel) q4808 (directPush (x:=rawCell5633) (by decide +kernel) q4809 (directPush (x:=rawCell5634) (by decide +kernel) q4810 (directPush (x:=rawCell5635) (by decide +kernel) q4811 (directPush (x:=rawCell5636) (by decide +kernel) q4812 (directPush (x:=rawCell5637) (by decide +kernel) q4813 (directPush (x:=rawCell5638) (by decide +kernel) q4814 (directPush (x:=rawCell5639) (by decide +kernel) q4815 (directPush (x:=rawCell5640) (by decide +kernel) q4816 (directPush (x:=rawCell5641) (by decide +kernel) q4817 (directPush (x:=rawCell5642) (by decide +kernel) q4818 (directPush (x:=rawCell5643) (by decide +kernel) q4819 (directPush (x:=rawCell5644) (by decide +kernel) q4820 (directPush (x:=rawCell5645) (by decide +kernel) q4821 (directPush (x:=rawCell5646) (by decide +kernel) q4822 (directPush (x:=rawCell5647) (by decide +kernel) q4823 (directPush (x:=rawCell5648) (by decide +kernel) q4824 (directPush (x:=rawCell5649) (by decide +kernel) q4825 (directPush (x:=rawCell5650) (by decide +kernel) q4826 (directPush (x:=rawCell5651) (by decide +kernel) q4827 (directPush (x:=rawCell5652) (by decide +kernel) q4828 (directPush (x:=rawCell5653) (by decide +kernel) q4829 (directPush (x:=rawCell5654) (by decide +kernel) q4830 (directPush (x:=rawCell5655) (by decide +kernel) q4831 (directPush (x:=rawCell5656) (by decide +kernel) q4832 (directPush (x:=rawCell5657) (by decide +kernel) q4833 (directPush (x:=rawCell5658) (by decide +kernel) q4834 (directPush (x:=rawCell5659) (by decide +kernel) q4835 (directPush (x:=rawCell5660) (by decide +kernel) q4836 (directPush (x:=rawCell5661) (by decide +kernel) q4837 (directPush (x:=rawCell5662) (by decide +kernel) q4838 (directPush (x:=rawCell5663) (by decide +kernel) q4839 (directPush (x:=rawCell5664) (by decide +kernel) q4840 (directPush (x:=rawCell5665) (by decide +kernel) q4841 (directPush (x:=rawCell5666) (by decide +kernel) q4842 (directPush (x:=rawCell5667) (by decide +kernel) q4843 (directPush (x:=rawCell5668) (by decide +kernel) q4844 (directPush (x:=rawCell5669) (by decide +kernel) q4845 (directPush (x:=rawCell5670) (by decide +kernel) q4846 (directPush (x:=rawCell5671) (by decide +kernel) q4847 (directPush (x:=rawCell5672) (by decide +kernel) q4848 (directPush (x:=rawCell5673) (by decide +kernel) q4849 (directPush (x:=rawCell5674) (by decide +kernel) q4850 (directPush (x:=rawCell5675) (by decide +kernel) q4851 (directPush (x:=rawCell5676) (by decide +kernel) q4852 (directPush (x:=rawCell5677) (by decide +kernel) q4853 (directPush (x:=rawCell5678) (by decide +kernel) q4854 (directPush (x:=rawCell5679) (by decide +kernel) q4855 (directPush (x:=rawCell5680) (by decide +kernel) q4856 (directPush (x:=rawCell5681) (by decide +kernel) q4857 (directPush (x:=rawCell5682) (by decide +kernel) q4858 (directPush (x:=rawCell5683) (by decide +kernel) q4859 (directPush (x:=rawCell5684) (by decide +kernel) q4860 (directPush (x:=rawCell5685) (by decide +kernel) q4861 (directPush (x:=rawCell5686) (by decide +kernel) q4862 (directPush (x:=rawCell5687) (by decide +kernel) q4863 (directPush (x:=rawCell5688) (by decide +kernel) q4864 (directPush (x:=rawCell5689) (by decide +kernel) q4865 (directPush (x:=rawCell5690) (by decide +kernel) q4866 (directPush (x:=rawCell5691) (by decide +kernel) q4867 (directPush (x:=rawCell5692) (by decide +kernel) q4868 (directPush (x:=rawCell5693) (by decide +kernel) q4869 (directPush (x:=rawCell5694) (by decide +kernel) q4870 (directPush (x:=rawCell5695) (by decide +kernel) q4871 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q4872 : Good s t4872 := shift hs t4872 35186519573536 0x1e20074e500030007850057d7000e0008fb00583a00190007d100585e00130024450031a5001a002499003202001a0020ff00320400150027fe003333001a0024b90032ea00010024f30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4873 : Good s t4873 := shift hs t4873 35186519573504 0x1350074e500080001e40057d700050002af0057fa001c0001e200583a000900021800585e00120006b200323f0015000937003192000a000964003290000f0009520031f40018000785003202000d00078e003204001a000a840032a900070008ee00321e000500090100324800020008fb00333300160007d10032ea000d0008f20033b6000d00236c0016ab00180024450012d8001700244c00130d000f0024990017b800090020ff0013d1001300246e0017f600130027e90017f4001b0025560013bb00130027e300182600140027fe00235e00050024b9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4874 : Good s t4874 := shift hs t4874 35186519573504 0x1f800587b00100001e40057d7000a0002af0057fa00180001e200583a001700021800585e000a00043100349f00070006b200323f00120008000031ac001d0008170031a8000300093700319200120008280031cd00090008410031ba001200072a0031a600180008830031a5000d00076b0031db00190007720031f90002000964003290001e0009520031f4000f000785003202001600078e0032040010000a840032a900030008ee00321e000d00090100324800180008fb00333300080007d10032ea000d0008f20033b6001d00236c0016ab0006001fef00127c0003001fd80012fc00060024450012d8001200244c00130d0017002426001a5b00090020760015e2001b002439001a8900020020ff0013d1000200246e0017f6000b0027e90017f400010025560013bb00030027e3001826000b0027fe00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4875 : Good s t4875 := shift hs t4875 35186519574528 0x2af0074e500030009520057d7000e0008ee00583a001900090100585e00130029530031a5001a00266c003202001a0026b900320400150027e9003333001a0025560032ea00010027e30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4876 : Good s t4876 := shift hs t4876 35186519573504 0x1350074e500020001c20057e4001c0001e40057d700040002af0057fa001b0001e200583a001600021800585e000d00043100349f00150006b200323f000a0008000031ac000a000937003192001500072a0031a6001800076b0031db00050007720031f9000200096400329000130009520031f40009000785003202001800078e0032040011000a840032a900140008ee00321e0002000901003248000c0008fb00333300060007d10032ea000b0008f20033b6000b00236c0016ab00070029530016fc0018002426001a5b001b0020760015e20013002439001a89001400266c00139a00180026b900139700110024990017b8000e0020ff0013d1000b00246e0017f6000b0027e90017f4001c0025560013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4877 : Good s t4877 := Bundle.recover ready fiveMask_ok wiredM41R28S3 25 (by decide) t4877 q2073 (by decide +kernel) (by decide +kernel)
lemma q4878 : Good s t4878 := shift hs t4878 35186519605249 0x2120074e500030008ca0057d7000e0007b700583a00190008dc00585e0013001fd80031a5001a0024a4003202001a00279c00320400150024a6003333001a0024f20032ea00010027d80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4879 : Good s t4879 := shift hs t4879 35186519605280 0x1f60074e500030008cf0057d7000e0008ea00583a00190007b700585e0013001fef0031a5001a00279a003202001a0024a400320400150027bf003333001a0024a60032ea00010024f20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4880 : Good s t4880 := shift hs t4880 35186519605248 0x1330074e500080002a60057d700050001e40057fa001c0001f600583a000900021200585e001200069100323f0015000817003192000a000a73003290000f0009640031f400180008cf003202000d0008ca003204001a0009520032a9000700078500321e000500078e00324800020008ea00333300160007b70032ea000d0008dc0033b6000d00274c0016ab0018001fef0012d80017001fd800130d000f00279a0017b800090024a40013d1001300279c0017f600130024990017f4001b0020ff0013bb001300246e00182600140027bf00235e00050024a6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4881 : Good s t4881 := shift hs t4881 35186519605248 0x20a00587b00100002a60057d7000a0001e40057fa00180001f600583a001700021200585e000a00042b00349f000700069100323f001200080f0031ac001d0009360031a80003000817003192001200081d0031cd00090008240031ba00120008a60031a6001800072a0031a5000d0007710031db00190007610031f90002000a73003290001e0009640031f4000f0008cf00320200160008ca00320400100009520032a9000300078500321e000d00078e00324800180008ea00333300080007b70032ea000d0008dc0033b6001d00274c0016ab000600247b00127c00030024110012fc0006001fef0012d80012001fd800130d001700244d001a5b000900209b0015e2001b002430001a8900020024a40013d1000200279c0017f6000b0024990017f400010020ff0013bb000300246e001826000b0027bf00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4882 : Good s t4882 := shift hs t4882 35186519606272 0x1e40074e500030009640057d7000e00078500583a001900078e00585e00130025570031a5001a00263e003202001a00262e0032040015002499003333001a0020ff0032ea000100246e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4883 : Good s t4883 := shift hs t4883 35186519605248 0x1330074e500020001cd0057e4001c0002a60057d700040001e40057fa001b0001f600583a001600021200585e000d00042b00349f001500069100323f000a00080f0031ac000a00081700319200150008a60031a600180007710031db00050007610031f90002000a7300329000130009640031f400090008cf00320200180008ca00320400110009520032a9001400078500321e000200078e003248000c0008ea00333300060007b70032ea000b0008dc0033b6000b00274c0016ab00070025570016fc001800244d001a5b001b00209b0015e20013002430001a89001400263e00139a001800262e001397001100279a0017b8000e0024a40013d1000b00279c0017f6000b0024990017f4001c0020ff0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4884 : Good s t4884 := Bundle.recover ready fiveMask_ok wiredM41R28S3 30 (by decide) t4884 q2081 (by decide +kernel) (by decide +kernel)
lemma q4885 : Good s t4885 := Bundle.recover ready fiveMask_ok wiredM41R28S3 35 (by decide) t4885 p285 (by decide +kernel) (by decide +kernel)
lemma q4886 : Good s t4886 := shift hs t4886 35186519638016 0x2a60074e50003000a730057d7000e0008cf00583a00190008ca00585e00130025930031a5001a00291d003202001a00296e003204001500279a003333001a0024a40032ea000100279c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4887 : Good s t4887 := Bundle.recover ready fiveMask_ok wiredM41R28S3 40 (by decide) t4887 q2094 (by decide +kernel) (by decide +kernel)
lemma q4888 : Good s t4888 := Bundle.recover ready fiveMask_ok wiredM41R28S3 45 (by decide) t4888 q2096 (by decide +kernel) (by decide +kernel)
lemma q4889 : Good s t4889 := Bundle.recover ready fiveMask_ok wiredM41R28S3 50 (by decide) t4889 q2098 (by decide +kernel) (by decide +kernel)
lemma q4890 : Good s t4890 := Bundle.recover ready fiveMask_ok wiredM41R28S3 55 (by decide) t4890 p287 (by decide +kernel) (by decide +kernel)
lemma q4891 : Good s t4891 := shift hs t4891 35186520621088 0x1f00074e500030007710057d7000e0008d500583a00190007ac00585e001300242d0031a5001a00244d003202001a00209b00320400150027da003333001a0024aa0032ea00010024940033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4892 : Good s t4892 := shift hs t4892 35186520621056 0x1320074e500080001cd0057d700050001c20057fa001c0001f000583a00090001fd00585e001200067e00323f0015000800003192000a0008a6003290000f00072a0031f40018000771003202000d000761003204001a0008830032a9000700076b00321e000500077200324800020008d500333300160007ac0032ea000d0008be0033b6000d0027180016ab001800242d0012d8001700246b00130d000f00244d0017b8000900209b0013d100130024300017f600130024260017f4001b0020760013bb001300243900182600140027da00235e00050024aa001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4893 : Good s t4893 := shift hs t4893 35186520621056 0x21600587b00100001cd0057d7000a0001c20057fa00180001f000583a00170001fd00585e000a00046500349f000700067e00323f001200092e0031ac001d00080f0031a80003000800003192001200082e0031cd000900083a0031ba001200087e0031a600180008920031a5000d0008f80031db00190008c80031f900020008a6003290001e00072a0031f4000f000771003202001600076100320400100008830032a9000300076b00321e000d00077200324800180008d500333300080007ac0032ea000d0008be0033b6001d0027180016ab00060023ea00127c00030023d50012fc000600242d0012d8001200246b00130d00170027d6001a5b00090024bd0015e2001b00276e001a89000200209b0013d100020024300017f6000b0024260017f400010020760013bb0003002439001826000b0027da00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4894 : Good s t4894 := shift hs t4894 35186520622080 0x1c20074e5000300072a0057d7000e00076b00583a001900077200585e00130027a80031a5001a001fef003202001a001fd80032040015002426003333001a0020760032ea00010024390033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4895 : Good s t4895 := shift hs t4895 35186520621056 0x1320074e500020002a50057e4001c0001cd0057d700040001c20057fa001b0001f000583a00160001fd00585e000d00046500349f001500067e00323f000a00092e0031ac000a000800003192001500087e0031a600180008f80031db00050008c80031f900020008a6003290001300072a0031f40009000771003202001800076100320400110008830032a9001400076b00321e0002000772003248000c0008d500333300060007ac0032ea000b0008be0033b6000b0027180016ab00070027a80016fc00180027d6001a5b001b0024bd0015e2001300276e001a890014001fef00139a0018001fd8001397001100244d0017b8000e00209b0013d1000b0024300017f6000b0024260017f4001c0020760013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4896 : Good s t4896 := Bundle.recover ready fiveMask_ok wiredM41R28S4 0 (by decide) t4896 p290 (by decide +kernel) (by decide +kernel)
lemma q4897 : Good s t4897 := Bundle.recover ready fiveMask_ok wiredM41R28S4 5 (by decide) t4897 p692 (by decide +kernel) (by decide +kernel)
lemma q4898 : Good s t4898 := Bundle.recover ready fiveMask_ok wiredM41R28S4 10 (by decide) t4898 p702 (by decide +kernel) (by decide +kernel)
lemma q4899 : Good s t4899 := shift hs t4899 35186520653824 0x1cd0074e500030008a60057d7000e00077100583a001900076100585e001300236c0031a5001a00247b003202001a002411003204001500244d003333001a00209b0032ea00010024300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4900 : Good s t4900 := Bundle.recover ready fiveMask_ok wiredM41R28S4 15 (by decide) t4900 p712 (by decide +kernel) (by decide +kernel)
lemma q4901 : Good s t4901 := Bundle.recover ready fiveMask_ok wiredM41R28S4 20 (by decide) t4901 p732 (by decide +kernel) (by decide +kernel)
lemma q4902 : Good s t4902 := Bundle.recover ready fiveMask_ok wiredM41R28S4 25 (by decide) t4902 p742 (by decide +kernel) (by decide +kernel)
lemma q4903 : Good s t4903 := Bundle.recover ready fiveMask_ok wiredM41R28S4 30 (by decide) t4903 p752 (by decide +kernel) (by decide +kernel)
lemma q4904 : Good s t4904 := Bundle.recover ready fiveMask_ok wiredM41R28S4 35 (by decide) t4904 p764 (by decide +kernel) (by decide +kernel)
lemma q4905 : Good s t4905 := Bundle.recover ready fiveMask_ok wiredM41R28S4 40 (by decide) t4905 p775 (by decide +kernel) (by decide +kernel)
lemma q4906 : Good s t4906 := Bundle.recover ready fiveMask_ok wiredM41R28S4 45 (by decide) t4906 p785 (by decide +kernel) (by decide +kernel)
lemma q4907 : Good s t4907 := Bundle.recover ready fiveMask_ok wiredM41R28S4 50 (by decide) t4907 p796 (by decide +kernel) (by decide +kernel)
lemma q4908 : Good s t4908 := shift hs t4908 35186521669632 0x2a50074e5000300087e0057d7000e0008f800583a00190008c800585e00130027970031a5001a0023ea003202001a0023d500320400150027d6003333001a0024bd0032ea000100276e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4909 : Good s t4909 := Bundle.recover ready fiveMask_ok wiredM41R28S4 55 (by decide) t4909 p806 (by decide +kernel) (by decide +kernel)
lemma q4910 : Good s t4910 := Bundle.recover ready fiveMask_ok wiredM41R28S5 0 (by decide) t4910 p816 (by decide +kernel) (by decide +kernel)
lemma p824 : Good s v824 := Short.verify (d:=stride) hs stream_ok v824 [(0x33191461f7c9c8ccd2234468966260aae8395da36f478ab0140400a0000000000000000000000000,group13), (0x9f99819deb0a8c391b499e621150e4e48f32fe1eb0cda9882aae4a4b44bd360578f5e102ce0157,group14), (0xa22c79cfbd7f368409d4ccc88c9e6aaeb9dda1f508c1acb288cbcc01000b06400024000000000000,group15), (0x40006c000200000220981400001983885606f1e27b892c4013066d222b0ec337d5c03b60428905,group16), (0x5ce0e622129befbd547a3e48f9c81e8f02d54fdbf3b5eb24d02b305c0000aa400003800000000060,group17), (0x3c00900010034000a600685c214000036843d5524e8a5d6a63d94a66309010dee6bcfd4b356be0e,group18), (0x44008000003800000000000000000000000000003c00e00070010001a860028100100,group19), (0x28004c000000000000900089e344ab49366b803b05cf6212b0e864f32ade97567099b20c0,group20), (0x6000002a00000a000004000768b00008000000004400001000000002c0000000000000000010000,group21), (0x2cdd554ca3bdb99c5c7e7f487624f0c34120200002200003a00008c000400000e001a00700000000,group22), (0xc0748db30f071866d9684c814cf35bc7d78ebcb4c20e30fae9f99cf0574272662e7699f051e6b5,group23), (0x680b00100002367264028000e0000f38000001b06000d829bdf4cbe0c05,group24), (0x3e4c3ebab4d7bbad9e5bc5f232040f3001b00000000001800800173b958f02000481800001a00c00,group25), (0xbc71cc8b97a7000a2a9175dce45e80b1806ceadaa2a1d5db7c3bc88cb2c5a8f5c79b5686380bbe15,group26), (0x4a065e8ce18c3af1059d17545d42a82f7071908ba927a980c88af5cdf828190bec830e60e036439e,group27), (0x2dd7daf5774c1d84c1fd0039200007001c00440000000002ef0014005abc0029e480069f8d6e36d2,group28), (0x8605cbeecbcd0c30007b2c78ace5494b3db960a5891accecc20336ee7b76d891bcb4496553803bd3,group29), (0x7e8d391d7a33ab6adf13b525883f53e50ccba0c22247185ca813a9c2447d8287a5dbb00e17175ef9,group30), (0x42c7d368577cc7e2d6a2304d161e90d56630e0139c683d6c3d082b4b8c7b895679c01934a416f3ac,group31), (0xf0014034007004d6deed0024700000c60a46d17eab29b3d8575f9e0018e003ac2188fa9010578979,group32), (0x120f0014000000001b00030831e0f0000a0260074000540f00180c000b00000001430000000400,group33), (0x2c00603600680000217000090700058000b8160000100480010000a0360038000001350000983c2,group34), (0xcc8004800000000180097e241e0320000a0c001c050001a8060000028000500000640b000207001a,group35), (0xaf1e29c785000d5062a7111401012f12dc0d01c0,group36), (0x554e1b3dc7cb19b369271e4e0502a038000000000001e0000d6d19ce000000000002c00007122800,group37), (0x82259349a9064130000e00619e30ae16b1bc10dc18ef5b47953f033511c62702cf3a25404041d0cd,group38), (0x63aedd552f70ec63c886dac406e126001832d92e373c5c10eb02944a8000834f11d4120200,group39), (0xbfaf6ce3dbd71690af2e9bf88b8441b84c64ee567bd4a9245287561a3cd4f4f4684d2054878370e0,group40), (0x1c3966432905b37079e72eb738e1936fa83e16d6af1bc6656eb42b27e5db6f99adbc939c83e2ada7,group41), (0x1678940000012c29e2d9f4ccd46b65300549a3bf70acb878d6fbdd5e757d8f504d735aa63,group42), (0x48c0c2c4d9e91f33e853b6de50a4fb61b5ef2f125497c25800000000014000000000000000000000,group43), (0xd8a9d5847c11a70e3533b72a08000b49ab20368ec7744dc65f1fc6632c5b9522268115a2f2e649b,group44), (0x9b0b1155fb396b98d2d31f01ca46e3d280bcf2eee54efd4a690860d0cde7bc79268c808cea9da979,group45), (0x91d7690ac92afb9e5f313e943d074ac1ba2e4ef5522cef590eab5c1d2f37c0ab8180e45b6dbb628f,group46), (0x73d6c65687be9471b28d143736a35cc9c08f1955f2579eec0586a2a5a9b5c732b0d8cccaea04a691,group47), (0xc150201906818040c95cf32cbb3a2bc74b44b8ed80329648be29a31d573c59eb5b72f6b2d112b5,group48), (0x300f37b1c8c420018004001e04c00d6078f3000280005031702d400038000220f30000781c04412,group49), (0x8a905c52d1237950f9e3c80af03c06647602807700320f404663c1e200c03ef49028120000500f00,group50), (0xd04dac2f4d84fab4d883a54dde284ad308f94a678c8c7f4235aeeb05c5352509104f98a39bd33783,group51), (0x1d3a32a94232d56cecb1c311eaa5fbaf775a9879482375991d20803354e12559267aaa782a20124e,group52), (0xd1f8e60603352de147997f3b5a33aa70037d54b32c58755c0cc72e99a0d444af5bec1b957cc78d1b,group53), (0xe8b3677a5aa7796386e86beee4dd892cd768d8f39461d1c2e53175298a4084340627ab23ca648f35,group54), (0x3fb9c01b309a203165bb1a398e74ebb304b0c4831e47708094b4176baeba782d34638e069691a60c,group55), (0x15b664f94a02f43e8d6e00501edad87479f5a64,group56), (0x6f0d056200e710000000000000000000000000000000000000000000000000000000000000000000,group57), (0x80000000000000003200000000000880000800000000000072680006698dabcc,group58), (0x5c000000000000000000000000000000000000000000000000000000000000000000000000,group59), (0x26851e6acf175a9421000148f7bb0496d64400c0014001c003c008001a,group60), (0x1000000000a000000000000000088005001e00022500019002200780058000000000022000000,group61), (0x30000b800e00000d8011002540200f0540904c160000090000000005001800000000140000000000,group62), (0x42c043e8b5c10d0694048280882e0eb74714017000c0652a0380070034019c00000000000000007,group63), (0x81fae9de39dcbb7de4db000000000000180000000000003dc000260000000081000000000000000c,group64), (0x9000028140000000000000000054000008000000002602820088100000000c40000000bd9f582144,group65), (0x1000005014064e0e8443abf4800000001d95a8f720c0aa8a1ad00b10e440881804c800,group66), (0xd8000000000000004000501000000000000000140001e064000001400000003600001206cc000000,group67), (0x881e54d3af8803b0601e256a0881000000000000b9d95a0f2d61a7cf5804dd3379eb400000000200,group68), (0x4c000670060000d0070025e0600090000200400000000000000000000000140d000000000003400,group69), (0xe16028360b83604801d06800b0300a838d0300c02800002005801c0300b014150041d0048050000,group70), (0x240705a798dc1d0004004f797000a001a0bf40007801024160740300000681b488000902bc435a4,group71), (0xc72000141902c030032003c10034060700d070150530005da0781e707980da60930ecb6821b0380d,group72), (0x2c01026407d4802002004c00dd6b8f364061f583010d98c6094d2068016a0c0f06011a00006d15a,group73), (0x160f032f003400200c00000000000000000000500a0b000900260e6c0000000e00007800e0001d,group74), (0x5f311000bed44407e3312a38278360f755eb82007803b0000b0000004c0a07800180000240100000,group75), (0xb1003000000017000881c00780092000e838000000002f500340c001e00014008090018750054,group76), (0x13300000301a02000501c054820b004087000000803034001800f0600100000001009830006800,group77), (0xa8000b0360e0280c0000030d97c04220025460722c4fc6a63c077c00641a00c007800a003a0581a0,group78), (0x744c0b0172017b00200e0481c0681e040d02c0f80000093ce00500c0481905de0a83c00000001048,group79), (0x3a000801f3004010041602c25ddd600280950f74300e0282855cd20a813a0441e6fa40003a9b5a76,group80), (0x88300f010967400b83d300017f18050680bb28d90000004418074ad6c74002c0902bc084fad,group81), (0xb801c005f9399c40f85e98000201c000000f020067598ea400600c000000103209a61bbdc0090360,group82), (0x241a055cf055000601e05c150380205c07e219bbf800073a003c00101606a419402e30fa44c1767,group83), (0x40380b9400200206e87c9300020080883405981e0680eddcc7a40000680614fc5003dcea2dc076c0,group84), (0x4b5421b1aa2ee0f7af3ce8d71d15f69701e0001b5ea79580170181c0041101806b234ace80000300,group85), (0x8b3527275e48c90f557aa4ea491468212e5f331ba14d146f133e3777585af49a64daf24d73849564,group86), (0xb78cf566c2de133e9c0cad766f752e073562670779ad56d22191e7d6c6761c8be51ed3b830b15da,group87), (0xc9055960f6c1744ccdc20f5b323b24c4a7cf3c4be13c96c451bc0d6c04fb2444ebb2c43d6a2112c4,group88)] (Packet.join (Packet.add 16 q4872 (Packet.add 17 q4873 (Packet.add 12 q4874 (Packet.add 4 q4875 (Packet.add 15 q4876 (Packet.add 19 q4877 (Packet.add 25 q4878 (Packet.add 8 q4879 (Packet.add 26 q4880 (Packet.add 21 q4881 (Packet.add 1 q4882 (Packet.add 3 q4883 (Packet.add 1 q4884 (Packet.add 22 q4885 (Packet.add 9 q4886 (Packet.add 3 q4887 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 13 q4888 (Packet.add 26 q4889 (Packet.add 1 q4890 (Packet.add 5 q4891 (Packet.add 1 q4892 (Packet.add 16 q4893 (Packet.add 9 q4894 (Packet.add 11 q4895 (Packet.add 14 q4896 (Packet.add 9 q4897 (Packet.add 16 q4898 (Packet.add 23 q4899 (Packet.add 22 q4900 (Packet.add 22 q4901 (Packet.add 16 q4902 (Packet.add 17 q4903 (partial_zero s))))))))))))))))) (Packet.add 3 q4904 (Packet.add 13 q4905 (Packet.add 24 q4906 (Packet.add 14 q4907 (Packet.add 7 q4908 (Packet.add 16 q4909 (Packet.add 30 q4910 (partial_zero s)))))))))) (by decide +kernel)
lemma q4911 : Good s t4911 := Quick.move hs ready readyGate0 t4911 p816 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4912 : Good s t4912 := shift hs t4912 35218731829249 0x1b10074e500030006c90057d7000e0006de00583a00190007a000585e0013001f820031a5001a0019d2003202001a001f320032040015001e67003333001a001e070032ea00010022c70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4913 : Good s t4913 := Bundle.recover ready fiveMask_ok wiredM41R28S5 5 (by decide) t4913 q551 (by decide +kernel) (by decide +kernel)
lemma q4914 : Good s t4914 := shift hs t4914 35218732941312 0x1770074e500030007f90057d7000e00061500583a001900062300585e0013001da80031a5001a001eac003202001a001ea00032040015001c3a003333001a0017ff0032ea0001001c780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4915 : Good s t4915 := Bundle.recover ready fiveMask_ok wiredM41R28S5 10 (by decide) t4915 p101 (by decide +kernel) (by decide +kernel)
lemma q4916 : Good s t4916 := Bundle.recover ready fiveMask_ok wiredM41R28S5 15 (by decide) t4916 p102 (by decide +kernel) (by decide +kernel)
lemma q4917 : Good s t4917 := Bundle.recover ready fiveMask_ok wiredM41R28S5 20 (by decide) t4917 p103 (by decide +kernel) (by decide +kernel)
lemma q4918 : Good s t4918 := Bundle.recover ready fiveMask_ok wiredM41R28S5 25 (by decide) t4918 p104 (by decide +kernel) (by decide +kernel)
lemma q4919 : Good s t4919 := Bundle.recover ready fiveMask_ok wiredM41R28S5 30 (by decide) t4919 p106 (by decide +kernel) (by decide +kernel)
lemma q4920 : Good s t4920 := Bundle.recover ready fiveMask_ok wiredM41R28S5 35 (by decide) t4920 p107 (by decide +kernel) (by decide +kernel)
lemma q4921 : Good s t4921 := Bundle.recover ready fiveMask_ok wiredM41R28S5 40 (by decide) t4921 p109 (by decide +kernel) (by decide +kernel)
lemma q4922 : Good s t4922 := shift hs t4922 36283883716611 0x1fb0074e500030005690057d7000e00060000583a00190007bf00585e00130012550031a5001a001357003202001a00170600320400150018da003333001a0018a90032ea0001001e270033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4923 : Good s t4923 := shift hs t4923 36283883716642 0x1210074e500030004770057d7000e00060800583a001900060000585e0013000f3d0031a5001a00137a003202001a0013570032040015001966003333001a0018da0032ea00010018a90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4924 : Good s t4924 := shift hs t4924 36283883716673 0x12d0074e500030004700057d7000e0005f500583a001900060800585e0013000f1f0031a5001a00133b003202001a00137a00320400150018c3003333001a0019660032ea00010018da0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4925 : Good s t4925 := shift hs t4925 36283883716704 0x1c70074e500030005680057d7000e00073b00583a00190005f500585e00130012190031a5001a0016fd003202001a00133b0032040015001da0003333001a0018c30032ea00010019660033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4926 : Good s t4926 := shift hs t4926 36283883716672 0xb30074e500080000f50057d700050000f80057fa001c0001c700583a000900012d00585e001200044800323f00150003d1003192000a00054e003290000f0004270031f40018000568003202000d000470003204001a0005b20032a9000700057800321e0005000462003248000200073b00333300160005f50032ea000d0006080033b6000d0012160016ab00180012190012d80017000f1f00130d000f0016fd0017b8000900133b0013d1001300137a0017f6001300170e0017f4001b0013310013bb00130013740018260014001da000235e00050018c3001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4927 : Good s t4927 := shift hs t4927 36283883716672 0xb500587b00100000f50057d7000a0000f80057fa00180001c700583a001700012d00585e000a00065700349f000700044800323f00120003d40031ac001d0003ef0031a800030003d100319200120005180031cd00090004190031ba001200041e0031a600180004110031a5000d00055f0031db00190004660031f9000200054e003290001e0004270031f4000f000568003202001600047000320400100005b20032a9000300057800321e000d000462003248001800073b00333300080005f50032ea000d0006080033b6001d0012160016ab000600124000127c0003000f170012fc00060012190012d80012000f1f00130d0017001679001a5b00090012f50015e2001b0012ae001a89000200133b0013d1000200137a0017f6000b00170e0017f400010013310013bb0003001374001826000b001da000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4928 : Good s t4928 := shift hs t4928 36283883717634 0x1050074e500030004370057d7000e00048700583a001900059900585e001300124c0031a5001a000f65003202001a00126d0032040015001374003333001a00135f0032ea00010017000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4929 : Good s t4929 := shift hs t4929 36283883717665 0x7a0074e500030003380057d7000e00046200583a001900048700585e0013000fa20031a5001a000f94003202001a000f650032040015001331003333001a0013740032ea000100135f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4930 : Good s t4930 := shift hs t4930 36283883717696 0xf80074e500030004270057d7000e00057800583a001900046200585e00130012320031a5001a001282003202001a000f94003204001500170e003333001a0013310032ea00010013740033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4931 : Good s t4931 := shift hs t4931 36283883717664 0x310074e500080000600057d700050000ff0057fa001c0000f800583a000900007a00585e00120002de00323f0015000405003192000a00047f003290000f0004990031f40018000427003202000d000338003204001a0005fc0032a900070005b200321e00050004cd003248000200057800333300160004620032ea000d0004870033b6000d000e6c0016ab00180012320012d80017000fa200130d000f0012820017b80009000f940013d10013000f650017f6001300171a0017f4001b0013880013bb0013001325001826001400170e00235e0005001331001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4932 : Good s t4932 := shift hs t4932 36283883717664 0x4700587b00100000600057d7000a0000ff0057fa00180000f800583a001700007a00585e000a0004d500349f00070002de00323f00120002970031ac001d0002a70031a8000300040500319200120003d10031cd00090002f10031ba00120002e10031a6001800041f0031a5000d0004110031db001900031a0031f9000200047f003290001e0004990031f4000f000427003202001600033800320400100005fc0032a900030005b200321e000d0004cd003248001800057800333300080004620032ea000d0004870033b6001d000e6c0016ab0006000e6e00127c0003000c930012fc00060012320012d80012000fa200130d0017001219001a5b0009000f1f0015e2001b000f3d001a890002000f940013d10002000f650017f6000b00171a0017f400010013880013bb0003001325001826000b00170e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4933 : Good s t4933 := shift hs t4933 36283883718657 0xfa0074e500030004ad0057d7000e0004cd00583a001900058500585e00130014a60031a5001a00103e003202001a0013be0032040015001388003333001a0013250032ea00010016e30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4934 : Good s t4934 := shift hs t4934 36283883718688 0xff0074e500030004990057d7000e0005b200583a00190004cd00585e001300137e0031a5001a001349003202001a00103e003204001500171a003333001a0013880032ea00010013250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells89 : List ℕ := [rawCell5696, rawCell5697, rawCell5698, rawCell5699, rawCell5700, rawCell5701, rawCell5702, rawCell5703, rawCell5704, rawCell5705, rawCell5706, rawCell5707, rawCell5708, rawCell5709, rawCell5710, rawCell5711, rawCell5712, rawCell5713, rawCell5714, rawCell5715, rawCell5716, rawCell5717, rawCell5718, rawCell5719, rawCell5720, rawCell5721, rawCell5722, rawCell5723, rawCell5724, rawCell5725, rawCell5726, rawCell5727, rawCell5728, rawCell5729, rawCell5730, rawCell5731, rawCell5732, rawCell5733, rawCell5734, rawCell5735, rawCell5736, rawCell5737, rawCell5738, rawCell5739, rawCell5740, rawCell5741, rawCell5742, rawCell5743, rawCell5744, rawCell5745, rawCell5746, rawCell5747, rawCell5748, rawCell5749, rawCell5750, rawCell5751, rawCell5752, rawCell5753, rawCell5754, rawCell5755, rawCell5756, rawCell5757, rawCell5758, rawCell5759]
noncomputable def group89 : Short.Bucket s stream stride := ⟨cells89,by decide +kernel,directPush (x:=rawCell5696) (by decide +kernel) q4872 (directPush (x:=rawCell5697) (by decide +kernel) q4873 (directPush (x:=rawCell5698) (by decide +kernel) q4874 (directPush (x:=rawCell5699) (by decide +kernel) q4875 (directPush (x:=rawCell5700) (by decide +kernel) q4876 (directPush (x:=rawCell5701) (by decide +kernel) q4877 (directPush (x:=rawCell5702) (by decide +kernel) q4878 (directPush (x:=rawCell5703) (by decide +kernel) q4879 (directPush (x:=rawCell5704) (by decide +kernel) q4880 (directPush (x:=rawCell5705) (by decide +kernel) q4881 (directPush (x:=rawCell5706) (by decide +kernel) q4882 (directPush (x:=rawCell5707) (by decide +kernel) q4883 (directPush (x:=rawCell5708) (by decide +kernel) q4884 (directPush (x:=rawCell5709) (by decide +kernel) q4885 (directPush (x:=rawCell5710) (by decide +kernel) q4886 (directPush (x:=rawCell5711) (by decide +kernel) q4887 (directPush (x:=rawCell5712) (by decide +kernel) q4888 (directPush (x:=rawCell5713) (by decide +kernel) q4889 (directPush (x:=rawCell5714) (by decide +kernel) q4890 (directPush (x:=rawCell5715) (by decide +kernel) q4891 (directPush (x:=rawCell5716) (by decide +kernel) q4892 (directPush (x:=rawCell5717) (by decide +kernel) q4893 (directPush (x:=rawCell5718) (by decide +kernel) q4894 (directPush (x:=rawCell5719) (by decide +kernel) q4895 (directPush (x:=rawCell5720) (by decide +kernel) q4896 (directPush (x:=rawCell5721) (by decide +kernel) q4897 (directPush (x:=rawCell5722) (by decide +kernel) q4898 (directPush (x:=rawCell5723) (by decide +kernel) q4899 (directPush (x:=rawCell5724) (by decide +kernel) q4900 (directPush (x:=rawCell5725) (by decide +kernel) q4901 (directPush (x:=rawCell5726) (by decide +kernel) q4902 (directPush (x:=rawCell5727) (by decide +kernel) q4903 (directPush (x:=rawCell5728) (by decide +kernel) q4904 (directPush (x:=rawCell5729) (by decide +kernel) q4905 (directPush (x:=rawCell5730) (by decide +kernel) q4906 (directPush (x:=rawCell5731) (by decide +kernel) q4907 (directPush (x:=rawCell5732) (by decide +kernel) q4908 (directPush (x:=rawCell5733) (by decide +kernel) q4909 (directPush (x:=rawCell5734) (by decide +kernel) q4910 (directPush (x:=rawCell5735) (by decide +kernel) p824 (directPush (x:=rawCell5736) (by decide +kernel) q4911 (directPush (x:=rawCell5737) (by decide +kernel) q4912 (directPush (x:=rawCell5738) (by decide +kernel) q4913 (directPush (x:=rawCell5739) (by decide +kernel) q4914 (directPush (x:=rawCell5740) (by decide +kernel) q4915 (directPush (x:=rawCell5741) (by decide +kernel) q4916 (directPush (x:=rawCell5742) (by decide +kernel) q4917 (directPush (x:=rawCell5743) (by decide +kernel) q4918 (directPush (x:=rawCell5744) (by decide +kernel) q4919 (directPush (x:=rawCell5745) (by decide +kernel) q4920 (directPush (x:=rawCell5746) (by decide +kernel) q4921 (directPush (x:=rawCell5747) (by decide +kernel) q4922 (directPush (x:=rawCell5748) (by decide +kernel) q4923 (directPush (x:=rawCell5749) (by decide +kernel) q4924 (directPush (x:=rawCell5750) (by decide +kernel) q4925 (directPush (x:=rawCell5751) (by decide +kernel) q4926 (directPush (x:=rawCell5752) (by decide +kernel) q4927 (directPush (x:=rawCell5753) (by decide +kernel) q4928 (directPush (x:=rawCell5754) (by decide +kernel) q4929 (directPush (x:=rawCell5755) (by decide +kernel) q4930 (directPush (x:=rawCell5756) (by decide +kernel) q4931 (directPush (x:=rawCell5757) (by decide +kernel) q4932 (directPush (x:=rawCell5758) (by decide +kernel) q4933 (directPush (x:=rawCell5759) (by decide +kernel) q4934 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q4935 : Good s t4935 := shift hs t4935 36283883718656 0x6d0074e500080000e80057d700050001820057fa001c0000ff00583a00090000fa00585e001200034900323f001500059b003192000a0005d2003290000f0005dd0031f40018000499003202000d0004ad003204001a0007730032a900070005fc00321e000500060d00324800020005b200333300160004cd0032ea000d0005850033b6000d00131c0016ab001800137e0012d800170014a600130d000f0013490017b8000900103e0013d100130013be0017f600130019c10017f4001b0016000013bb0013001846001826001400171a00235e0005001388001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4936 : Good s t4936 := shift hs t4936 36283883718656 0xae00587b00100000e80057d7000a0001820057fa00180000ff00583a00170000fa00585e000a00050700349f000700034900323f00120003cc0031ac001d0004740031a8000300059b00319200120004050031cd000900042a0031ba00120004560031a600180005ad0031a5000d00041f0031db00190004210031f900020005d2003290001e0005dd0031f4000f00049900320200160004ad00320400100007730032a900030005fc00321e000d00060d00324800180005b200333300080004cd0032ea000d0005850033b6001d00131c0016ab0006000f6800127c000300101d0012fc000600137e0012d800120014a600130d0017001232001a5b0009000fa20015e2001b00124c001a89000200103e0013d100020013be0017f6000b0019c10017f400010016000013bb0003001846001826000b00171a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4937 : Good s t4937 := shift hs t4937 36283883719680 0x1820074e500030005dd0057d7000e0005fc00583a001900060d00585e0013001a640031a5001a00170b003202001a00176400320400150019c1003333001a0016000032ea00010018460033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4938 : Good s t4938 := shift hs t4938 36283883718656 0x6d0074e500020000d20057e4001c0000e80057d700040001820057fa001b0000ff00583a00160000fa00585e000d00050700349f001500034900323f000a0003cc0031ac000a00059b00319200150004560031a6001800041f0031db00050004210031f900020005d200329000130005dd0031f4000900049900320200180004ad00320400110007730032a900140005fc00321e000200060d003248000c0005b200333300060004cd0032ea000b0005850033b6000b00131c0016ab0007001a640016fc0018001232001a5b001b000fa20015e2001300124c001a89001400170b00139a001800176400139700110013490017b8000e00103e0013d1000b0013be0017f6000b0019c10017f4001c0016000013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4939 : Good s t4939 := Bundle.recover ready fiveMask_ok wiredM41R28S5 45 (by decide) t4939 q650 (by decide +kernel) (by decide +kernel)
lemma q4940 : Good s t4940 := shift hs t4940 36283883749378 0xf90074e500030005790057d7000e00047700583a001900056900585e0013000ea20031a5001a001319003202001a001694003204001500137a003333001a0013570032ea00010017060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4941 : Good s t4941 := shift hs t4941 36283883749409 0x770074e5000300046e0057d7000e00047000583a001900047700585e0013000c930031a5001a0012d3003202001a001319003204001500133b003333001a00137a0032ea00010013570033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q4942 : Good s t4942 := shift hs t4942 36283883749440 0xf50074e5000300054e0057d7000e00056800583a001900047000585e0013000e6e0031a5001a00168b003202001a0012d300320400150016fd003333001a00133b0032ea000100137a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
