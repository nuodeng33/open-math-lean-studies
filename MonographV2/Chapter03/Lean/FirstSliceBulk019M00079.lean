module
public import FirstSliceBulk019M00078
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell9620 : ℕ := by
  run_tac
    let w := short (thin 40 0x878020bc4029f240c38a0176540143bb29d9925910095d252286db8549518a493b9525669710e92b603a5caf74a20d72bc16853e1325b2f34b06fd2868265344d0ac08614885695b1e92f5814532d58a313914c07d549b085bd450a95c8176cd2289828513608ab775a8271750c476a5a0c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8000 : ℕ := Short.expand stream stride rawCell9620
noncomputable def rawCell9621 : ℕ := by
  run_tac
    let w := short (thin 10 0x24740197c14e1342b298054cfcaad5460ba419aaa717568476a0ab8d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8001 : ℕ := Short.expand stream stride rawCell9621
noncomputable def rawCell9622 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f240185a14e4132b226854ccf2ad1a9d5aa8c16aeeb568e2ea088ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8002 : ℕ := Short.expand stream stride rawCell9622
noncomputable def rawCell9623 : ℕ := by
  run_tac
    let w := short (thin 28 0x5380112fa0169380e3e480991d024390555ded0548d14f9222b0168534be0ad0dfa076fd28af3a50904cab09a14d4c029a749560cf2ab9f954f353a935182cd066a9c87d5b598aa7115551dd6a29c5d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8003 : ℕ := Short.expand stream stride rawCell9623
noncomputable def rawCell9624 : ℕ := by
  run_tac
    let w := short (thin 40 0xa9e0212fa02a9380c3e481791d0144d529c720a94ca95d4e0406ef6849b70a4d3215223e2b0aca5361d25c8ae94291a2bd24453c2d0ab17c1501bf406dfa535e74ac20994813429a980574e92a34b70a3012a8c679548fcaab81f5496c217627750aa305120cd4b90fa82b3150e22aa5bbad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8004 : ℕ := Short.expand stream stride rawCell9624
noncomputable def rawCell9625 : ℕ := by
  run_tac
    let w := short (thin 10 0x293801c9114e6fd2b2f3a54e36ead2cf55a5cfaab21f569662a0c45541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8005 : ℕ := Short.expand stream stride rawCell9625
noncomputable def rawCell9626 : ℕ := by
  run_tac
    let w := short (thin 35 0xa7000a3640e4be804a4e036f9205a474069354b51c829532a529ded0a91f15887494a2ba50a468a9c911490b42b05f05446fd0a37e94279d2988265184d0a5a6014b3a4a8f1b75600faadb610b313baa8b3d56173ea89a9d4ea8c15683352e43eae2cc541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8006 : ℕ := Short.expand stream stride rawCell9626
noncomputable def rawCell9627 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3445)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8007 : ℕ := Short.expand stream stride rawCell9627
noncomputable def rawCell9628 : ℕ := by
  run_tac
    let w := short (thin 10 0x23a401a2a14e8ec97293854df985d02f55a552aaa00356825ea0a9fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8008 : ℕ := Short.expand stream stride rawCell9628
noncomputable def rawCell9629 : ℕ := by
  run_tac
    let w := short (thin 10 0x18c401c6a4ae87f9731d92cc4e45d55d8ba05eaaa08f568006a084bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8009 : ℕ := Short.expand stream stride rawCell9629
noncomputable def rawCell9630 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c380185794e0ce2b30ff2cd6ac5d1e9d5aabb16a81156811ea0800d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8010 : ℕ := Short.expand stream stride rawCell9630
noncomputable def rawCell9631 : ℕ := by
  run_tac
    let w := short (thin 28 0x253010e440157880e387009631024c652d4948a521414f0d72b015e5363525d05a14784c94abcd288338ab43fcad8ec95a0f35616ac5b89c8af3d3a935762cc17aa980fd5b60a166d822d1022a2823d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8011 : ℕ := Short.expand stream stride rawCell9631
noncomputable def rawCell9632 : ℕ := by
  run_tac
    let w := short (thin 40 0x86b020e440297880c3870176310143c329d8ca590e495d5942864a4549578a491f9529fb970acd2b600e5cab3ca24282bc1ae53c2bcab46a4b00b42870992b579a5c06714887f95b1d92f41e6a355e0a367b14cb562c84e45bd3b0a95ac176ca228aaec5102f54b01fa82c1428db0455a04541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8012 : ℕ := Short.expand stream stride rawCell9632
noncomputable def rawCell9633 : ℕ := by
  run_tac
    let w := short (thin 10 0x17880186b94e84c972bcd2ce5b85d152d5a9d016a03f56982850b608a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8013 : ℕ := Short.expand stream stride rawCell9633
noncomputable def rawCell9634 : ℕ := by
  run_tac
    let w := short (thin 28 0x42f0113060165f40e2f10098230247ff2d5381054cc94f91a2b01ae534c08ad4911470b428a5f050a1325b2f34ad13e29a6fd5625b85b80954f2a5a933a02cd0daa99a9d5ba8c16683355007ea2b050a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8014 : ℕ := Short.expand stream stride rawCell9634
noncomputable def rawCell9635 : ℕ := by
  run_tac
    let w := short (thin 40 0x9ff02130602a5f40c2f101782301421329cffe592f795d5264069c0848948a4b3015226d2b047c53559a5cc5d4a29992bd23453c35cab181150922286168534be0ac4264a85e695a27c574dfaa35018a3008a8d2dc2c804aabad58a9139176fcc28a7405121b54b353a8351828d066a580fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8015 : ℕ := Short.expand stream stride rawCell9635
noncomputable def rawCell9636 : ℕ := by
  run_tac
    let w := short (thin 10 0x25f401c8d14e0b42b25f054d4daad2b7d5a568aaa6a756aa3050a0cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8016 : ℕ := Short.expand stream stride rawCell9636
noncomputable def rawCell9637 : ℕ := by
  run_tac
    let w := short (thin 35 0x85e009fbc0e4c180497d036bc405a08c06884cb53ff954bde5293810a93695856694b17528a664a9c8d1490d72b0604546488aa05a1422f829909929979a5589f14b37ea8ea6d5616ac5d89c8b37e6168adf5615a2a8952d4e9d015686d52cd4eae5460a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8017 : ℕ := Short.expand stream stride rawCell9637
noncomputable def rawCell9638 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3457)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8018 : ℕ := Short.expand stream stride rawCell9638
noncomputable def rawCell9639 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5501)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8019 : ℕ := Short.expand stream stride rawCell9639
noncomputable def rawCell9640 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5502)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8020 : ℕ := Short.expand stream stride rawCell9640
noncomputable def rawCell9641 : ℕ := by
  run_tac
    let w := short (thin 10 0x23f801aef94e8d49728a854c022ad1a455a7fdaab5762e817aa0aa9541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8021 : ℕ := Short.expand stream stride rawCell9641
noncomputable def rawCell9642 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c8801a1414e0af2b31a92ce80c5d39c55a348aaa7a756aaec5082f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8022 : ℕ := Short.expand stream stride rawCell9642
noncomputable def rawCell9643 : ℕ := by
  run_tac
    let w := short (thin 28 0x50f01148c01660c0e3910098fe024d212d5499050d220f9992b085053577cad48d1470d728a6045082bcab46a4ad45429b07756280c5b80454f738a9269154dff6a9952d5b9d016686d550f4ea2d5d8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8023 : ℕ := Short.expand stream stride rawCell9643
noncomputable def rawCell9644 : ℕ := by
  run_tac
    let w := short (thin 40 0xabd02148c02a60c0c3910178fe01440129da42594e115d78d406a4c849650a4cb81526e02b04da5367ee5c8829421a443d33253d0a0ab2ef95091a2861ae534c08ac0579488d495a8a85760eea31ea5433cda8d4062c8022abd5e0a967b1761ff508d22a13fed4b2a5a833a028d0daa59e9d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8024 : ℕ := Short.expand stream stride rawCell9644
noncomputable def rawCell9645 : ℕ := by
  run_tac
    let w := short (thin 10 0x260c01ccc94e0d72b260454d45ead2ac55a59aaaa54b56a74050a1b541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8025 : ℕ := Short.expand stream stride rawCell9645
noncomputable def rawCell9646 : ℕ := by
  run_tac
    let w := short (thin 35 0xa1e00a30c0e523004983036e4405a3f8069004b56909553845294990ab701589fb94a20a50869109ccc9494282b0bbe546468aa06b94230229815e51a35255a2a14b83ba8ea2f562af05db3d8b30ffaa8ab156166aa8b9c54e348a96ffb52ca96ae4e80a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8026 : ℕ := Short.expand stream stride rawCell9646
noncomputable def rawCell9647 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3464)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8027 : ℕ := Short.expand stream stride rawCell9647
noncomputable def rawCell9648 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3465)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8028 : ℕ := Short.expand stream stride rawCell9648
noncomputable def rawCell9649 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5503)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8029 : ℕ := Short.expand stream stride rawCell9649
noncomputable def rawCell9650 : ℕ := by
  run_tac
    let w := short (thin 10 0x2918018d220e4282b2bbe54d566ad47955a90baaae71568d22a0bfed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8030 : ℕ := Short.expand stream stride rawCell9650
noncomputable def rawCell9651 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3467)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8031 : ℕ := Short.expand stream stride rawCell9651
noncomputable def rawCell9652 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3468)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8032 : ℕ := Short.expand stream stride rawCell9652
noncomputable def rawCell9653 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3469)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8033 : ℕ := Short.expand stream stride rawCell9653
noncomputable def rawCell9654 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5504)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8034 : ℕ := Short.expand stream stride rawCell9654
noncomputable def rawCell9655 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3470)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8035 : ℕ := Short.expand stream stride rawCell9655
noncomputable def rawCell9656 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5505)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8036 : ℕ := Short.expand stream stride rawCell9656
noncomputable def rawCell9657 : ℕ := by
  run_tac
    let w := short (thin 10 0x237c0184094e8cd97278854c42ead3288ba11eaab5102e817ea0a8fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8037 : ℕ := Short.expand stream stride rawCell9657
noncomputable def rawCell9658 : ℕ := by
  run_tac
    let w := short (thin 10 0x17b801ab3cae87797319b2cdab45d2d60ba65116b5222eaa205082fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8038 : ℕ := Short.expand stream stride rawCell9658
noncomputable def rawCell9659 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b7c01c01cae08c2b30ef2ceae05d53b0ba5ac16a7dd56aa4450d440a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8039 : ℕ := Short.expand stream stride rawCell9659
noncomputable def rawCell9660 : ℕ := by
  run_tac
    let w := short (thin 28 0x244010b760157540e36f8095ee0249d72d4804a54fdcaf5669710072b559e5d43a4a780e94abdd288230ab43bcad8cd95a057562ae05bb568afa76152b582cd94459d450bb5c8166cd22d0fbaa2d488a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8040 : ℕ := Short.expand stream stride rawCell9660
noncomputable def rawCell9661 : ℕ := by
  run_tac
    let w := short (thin 40 0x872020b760297540c36f8175ee0142a129d3ae592e995d1c92864025493b0a491e15283f97121b2b48ecacd28ca29fb97cacd2be00e5b2b3cb087494701d2b57ba5c04614887795b19b2f40aea35498a368e14d5702c9ab45ba07d49090ab61735096b0513288aba8a142b9028d9a4559f7541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8041 : ℕ := Short.expand stream stride rawCell9661
noncomputable def rawCell9662 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ff801c5d4ae5ee9721e454c366ad09c8ba7e616ab902e99a450895541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8042 : ℕ := Short.expand stream stride rawCell9662
noncomputable def rawCell9663 : ℕ := by
  run_tac
    let w := short (thin 10 0x175401ab34ae80e972bdd2ceb185d2d58ba13916b5142e972050b348a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8043 : ℕ := Short.expand stream stride rawCell9663
noncomputable def rawCell9664 : ℕ := by
  run_tac
    let w := short (thin 28 0x3ac010fde0163640e2ea8097fe02475b2d6654a513694f23e2b0acd2b62ea5d2b294787494a2ba50a03a5b2f74ad0f229a171562b185b86cd4f5ab1522722cdf985981f55b6c2166277552a2852ae40a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8044 : ℕ := Short.expand stream stride rawCell9664
noncomputable def rawCell9665 : ℕ := by
  run_tac
    let w := short (thin 40 0x9fb020fde02a3640c2ea8177fe0141e129ceb65947c95d5ef28732a548804a4a9295207a2b0ac05364365c86c14226d2bc47c53d59a5b45d4b05652870e92b4574ac4074a85ee95a1e45742e2a33028a37c114d58c2c8366abd5c0a96ad1762175084e4513f30ab03ea82d8428c4eea5d450a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8045 : ℕ := Short.expand stream stride rawCell9665
noncomputable def rawCell9666 : ℕ := by
  run_tac
    let w := short (thin 10 0x23640191f14e8749722ba54dfd6ad4b70ba012aaa07d569b085089dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8046 : ℕ := Short.expand stream stride rawCell9666
noncomputable def rawCell9667 : ℕ := by
  run_tac
    let w := short (thin 35 0x75800a3980e3f78048d9036baa059ff8068784b53ad9551f252a654aa83d15890d94a1b05089b4a991f1495669711752c5594aa43a4a215d29901d2997ba5587914b0b8a8efeb562ae05db568b310baa92dc2e004aa8ad58ae139156fcc2ac0faae3610a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8047 : ℕ := Short.expand stream stride rawCell9667
noncomputable def rawCell9668 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 6984)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8048 : ℕ := Short.expand stream stride rawCell9668
noncomputable def rawCell9669 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3483)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8049 : ℕ := Short.expand stream stride rawCell9669
noncomputable def rawCell9670 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5506)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8050 : ℕ := Short.expand stream stride rawCell9670
noncomputable def rawCell9671 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5507)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8051 : ℕ := Short.expand stream stride rawCell9671
noncomputable def rawCell9672 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fe00188294e56797210254df045d33d8ba0ffaaab582e99445088f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8052 : ℕ := Short.expand stream stride rawCell9672
noncomputable def rawCell9673 : ℕ := by
  run_tac
    let w := short (thin 10 0x16ec01cfdcae803972acf2cd8145d55e0ba67b16b4ec2e96b050b288a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8053 : ℕ := Short.expand stream stride rawCell9673
noncomputable def rawCell9674 : ℕ := by
  run_tac
    let w := short (thin 28 0x3bb011186015fbc0e2dd8097f80245052d57bca537014f26d2b13f72b4414ad11f14756694b17528a00e5b2b3cad08129a89d5618145bbe08afabc152cf62cc3fea9ad58bb139166fcc2d29d852ad60a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8054 : ℕ := Short.expand stream stride rawCell9674
noncomputable def rawCell9675 : ℕ := by
  run_tac
    let w := short (thin 40 0x9f8021186029fbc0c2dd8177f801416d29ca0a5942515d9c2286bde548724a4a749523c52b00f45360fe5c8749426e02bc4da53e7ee5b08295023e286acd2b62ea5c401ca856795a10257513aa303cd430b3a8cc0a2c9f045bd498a968e1761855099ec5107fd4b5ab14227228df9855d3b0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8055 : ℕ := Short.expand stream stride rawCell9675
noncomputable def rawCell9676 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fbc0193694e5669731752cce92ad5018ba008aaab562e84e450bf30a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8056 : ℕ := Short.expand stream stride rawCell9676
noncomputable def rawCell9677 : ℕ := by
  run_tac
    let w := short (thin 35 0x77600a3680e4618047ef036b76059fe00685b4b52829550945297bcaa9e295883f94a1d2509b80a99369499fb97020a5448f8aa2b34a28ba95900729959e5584094b44ea8e749562a4c5db470b30c2aa94062e0022a8d5e0ae67b1561ff52d6ac5e09c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8057 : ℕ := Short.expand stream stride rawCell9677
noncomputable def rawCell9678 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 6994)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8058 : ℕ := Short.expand stream stride rawCell9678
noncomputable def rawCell9679 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3491)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8059 : ℕ := Short.expand stream stride rawCell9679
noncomputable def rawCell9680 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5508)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8060 : ℕ := Short.expand stream stride rawCell9680
noncomputable def rawCell9681 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5509)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8061 : ℕ := Short.expand stream stride rawCell9681
noncomputable def rawCell9682 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3493)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8062 : ℕ := Short.expand stream stride rawCell9682
noncomputable def rawCell9683 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3494)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8063 : ℕ := Short.expand stream stride rawCell9683
noncomputable def rawCell9684 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3495)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8064 : ℕ := Short.expand stream stride rawCell9684
noncomputable def rawCell9685 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5510)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8065 : ℕ := Short.expand stream stride rawCell9685
noncomputable def rawCell9686 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3496)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8066 : ℕ := Short.expand stream stride rawCell9686
noncomputable def rawCell9687 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5511)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8067 : ℕ := Short.expand stream stride rawCell9687
noncomputable def rawCell9688 : ℕ := by
  run_tac
    let w := short (thin 10 0x23800187494ea5197276454c3e6ad3470ba0c2aaa1215682e6a0a61d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8068 : ℕ := Short.expand stream stride rawCell9688
noncomputable def rawCell9689 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bf001c1fcae23b2b34a32cc16ead5498ba68e16a81f568242a085cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8069 : ℕ := Short.expand stream stride rawCell9689
noncomputable def rawCell9690 : ℕ := by
  run_tac
    let w := short (thin 28 0x4830111b40163980e37e0098e0024db12d63e4a51e294f07a2b107f2b43a4ad2b014790d94a1b05088ecab528cad3b229a91956016eab87cd4fa93152d1c2cc30aa9d5c0bb6ad16621755103ea2848541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8070 : ℕ := Short.expand stream stride rawCell9690
noncomputable def rawCell9691 : ℕ := by
  run_tac
    let w := short (thin 40 0xac90211b402a3980c37e0178e00144bd29db625914fa1d84a2871f254974ca4cf51523a42b0a3253505cacac71423c52bc0f453e0fe5b07495056028721b2b4360ac11d948a5195a764575232a3015d430daa8c0b75483e6abac35491cbab69b5509a385106154bab8142d5a28c42ea5a07d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8071 : ℕ := Short.expand stream stride rawCell9691
noncomputable def rawCell9692 : ℕ := by
  run_tac
    let w := short (thin 10 0x23980183d14e90d9721b054df7aad3028ba7c116b5702e9ab450885d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8072 : ℕ := Short.expand stream stride rawCell9692
noncomputable def rawCell9693 : ℕ := by
  run_tac
    let w := short (thin 35 0x90600a8a80e46d0048e6036df805a3800692f4b56d895453e82a3e4aa9d215841728ab1c508f14a983d14983f9701d2545580aa486ca20d829847651a946559d914b48ca8efbd56161aad8e5d534daaa8c0a2e1f0458d498ae68e15618552eae05e3568a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8073 : ℕ := Short.expand stream stride rawCell9693
noncomputable def rawCell9694 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3503)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8074 : ℕ := Short.expand stream stride rawCell9694
noncomputable def rawCell9695 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3504)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8075 : ℕ := Short.expand stream stride rawCell9695
noncomputable def rawCell9696 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3505)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8076 : ℕ := Short.expand stream stride rawCell9696
noncomputable def rawCell9697 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5512)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8077 : ℕ := Short.expand stream stride rawCell9697
noncomputable def rawCell9698 : ℕ := by
  run_tac
    let w := short (thin 10 0x2368019e294e83f9721d254c2e2ad03cd5a0b3aab5262e9a3850861541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8078 : ℕ := Short.expand stream stride rawCell9698
noncomputable def rawCell9699 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3507)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8079 : ℕ := Short.expand stream stride rawCell9699
noncomputable def rawCell9700 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3508)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8080 : ℕ := Short.expand stream stride rawCell9700
noncomputable def rawCell9701 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3510)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8081 : ℕ := Short.expand stream stride rawCell9701
noncomputable def rawCell9702 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5513)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8082 : ℕ := Short.expand stream stride rawCell9702
noncomputable def rawCell9703 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3511)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8083 : ℕ := Short.expand stream stride rawCell9703
noncomputable def rawCell9704 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3512)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8084 : ℕ := Short.expand stream stride rawCell9704
noncomputable def rawCell9705 : ℕ := by
  run_tac
    let w := short (thin 10 0x28a8019d214e4172b2b1c54e096ad015d5a0daaaab0d56872ea0a6d541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8085 : ℕ := Short.expand stream stride rawCell9705
noncomputable def rawCell9706 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3514)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8086 : ℕ := Short.expand stream stride rawCell9706
noncomputable def rawCell9707 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3515)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8087 : ℕ := Short.expand stream stride rawCell9707
noncomputable def rawCell9708 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3516)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8088 : ℕ := Short.expand stream stride rawCell9708
noncomputable def rawCell9709 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3517)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8089 : ℕ := Short.expand stream stride rawCell9709
noncomputable def rawCell9710 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3518)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8090 : ℕ := Short.expand stream stride rawCell9710
noncomputable def rawCell9711 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3519)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8091 : ℕ := Short.expand stream stride rawCell9711
noncomputable def rawCell9712 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3520)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8092 : ℕ := Short.expand stream stride rawCell9712
noncomputable def rawCell9713 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3521)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8093 : ℕ := Short.expand stream stride rawCell9713
noncomputable def rawCell9714 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3522)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8094 : ℕ := Short.expand stream stride rawCell9714
noncomputable def rawCell9715 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5514)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8095 : ℕ := Short.expand stream stride rawCell9715
noncomputable def rawCell9716 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5515)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8096 : ℕ := Short.expand stream stride rawCell9716
noncomputable def rawCell9717 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3523)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8097 : ℕ := Short.expand stream stride rawCell9717
noncomputable def rawCell9718 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3524)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8098 : ℕ := Short.expand stream stride rawCell9718
noncomputable def rawCell9719 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a4801c1714e60c2b217684d4eead13ad5a8dfaaad97569afaa08cae01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8099 : ℕ := Short.expand stream stride rawCell9719
noncomputable def rawCell9720 : ℕ := by
  run_tac
    let w := short (thin 10 0x22800191f94e5892b2c1854e6785d15155a275aaad57569b2ea0b5f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8100 : ℕ := Short.expand stream stride rawCell9720
noncomputable def rawCell9721 : ℕ := by
  run_tac
    let w := short (thin 10 0x256001aaf14e8cc2b2b1254ca1aad34c55a2a2aab3b3569aaea0b65d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8101 : ℕ := Short.expand stream stride rawCell9721
noncomputable def rawCell9722 : ℕ := by
  run_tac
    let w := short (thin 28 0xab70106ba014d300e16000938902435e0557940528780f42f0304a6034ef00d29c00726200a7a4008c600b15480d4b201b1b40617540bbff00f70e012c6204e3a409b8a01b6540271e605210c02b90801)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8102 : ℕ := Short.expand stream stride rawCell9722
noncomputable def rawCell9723 : ℕ := by
  run_tac
    let w := short (thin 28 0x512010bbc0157940e25000960202511e0541ea5555e80f9ff0310d603680c0d54f00787800b42a00a5600b45000da9201b094560804aba9294f55e29247e54e0b8a9aa315b2772a705e552330a2ac4941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8103 : ℕ := Short.expand stream stride rawCell9723
noncomputable def rawCell9724 : ℕ := by
  run_tac
    let w := short (thin 28 0x4a00110d60161e00e4ac0098a00242bc554cbd052ca14f2522b0abc5348fcad36e14754628a4ee50a330ab2c494d60c29a44b560a1aabccf0af698a9254554c9d6a9b74d5b2b4aa64ed552766a2b55d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8104 : ℕ := Short.expand stream stride rawCell9724
noncomputable def rawCell9725 : ℕ := by
  run_tac
    let w := short (thin 10 0x2adc019ae80e2c003271204ceb00d12981a3bc02a630068aa400a59001)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8105 : ℕ := Short.expand stream stride rawCell9725
noncomputable def rawCell9726 : ℕ := by
  run_tac
    let w := short (thin 10 0x144801aef00e4a0032c0404e7ec0d43581aa0302b2b006a28000d49001)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8106 : ℕ := Short.expand stream stride rawCell9726
noncomputable def rawCell9727 : ℕ := by
  run_tac
    let w := short (thin 10 0x179401cff80e87803342a04e654ad12915a6602aaa8c5689dca0c17941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8107 : ℕ := Short.expand stream stride rawCell9727
noncomputable def rawCell9728 : ℕ := by
  run_tac
    let w := short (thin 10 0x285401b3014e2772b305e54d5faad4d08ba57daaa5695689daa0c7ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8108 : ℕ := Short.expand stream stride rawCell9728
noncomputable def rawCell9729 : ℕ := by
  run_tac
    let w := short (thin 10 0x21e00192914e5462b24ee54ca3ead151d5a9a116add3568ad2a093b541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8109 : ℕ := Short.expand stream stride rawCell9729
noncomputable def rawCell9730 : ℕ := by
  run_tac
    let w := short (thin 28 0x5e50113fe016a780e43c009a1502469e5563010529320f4e04304a4535980ad3bda076dc28b4c8509518ab13b94d82f29a9bd560a3eababf54f2a3a933422cd5f6a9cb555b5eeaa7263551ba6a295a541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8110 : ℕ := Short.expand stream stride rawCell9730
noncomputable def rawCell9731 : ℕ := by
  run_tac
    let w := short (thin 40 0x7a9613fe02aa780c43c017a15014f8529cd3ca913a21d663407180848cbd04b522125ef2b132a534804aca9294252643c9c083c948ab33015077b406db8536990ac2a314827729b05e57537aa34ba0a3170a8c51f5495faab94354999e176a7750a684512bed4b96aa82bdd50e4c6a5b74d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8111 : ℕ := Short.expand stream stride rawCell9731
noncomputable def rawCell9732 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a7801a7020e6dc2b34c854e8c2ad38c55a71eaab2d55697baa0c98d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8112 : ℕ := Short.expand stream stride rawCell9732
noncomputable def rawCell9733 : ℕ := by
  run_tac
    let w := short (thin 35 0xbca00a7ec0e4ff804a9e0370f005a85406be14b534f2944e882a3010aaf795820128aa4a50949909a702092522b0cc0545ded0a36e142a64298a8c5189dca5c1794b4dea8f461560a1aadccf0b353baa8e31561c7aa8951d4e9a1156afb52e5aaae2f7541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8113 : ℕ := Short.expand stream stride rawCell9733
noncomputable def rawCell9734 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5525)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8114 : ℕ := Short.expand stream stride rawCell9734
noncomputable def rawCell9735 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5526)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8115 : ℕ := Short.expand stream stride rawCell9735
noncomputable def rawCell9736 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5527)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8116 : ℕ := Short.expand stream stride rawCell9736
noncomputable def rawCell9737 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5528)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8117 : ℕ := Short.expand stream stride rawCell9737
noncomputable def rawCell9738 : ℕ := by
  run_tac
    let w := short (thin 10 0x280c01cb814e23f2b305c54c5c2ad14855a902aaa5455689d6a0c6fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8118 : ℕ := Short.expand stream stride rawCell9738
noncomputable def rawCell9739 : ℕ := by
  run_tac
    let w := short (thin 10 0x21ac01aca14e55e2b247e54e5d05d34355a290aaad31568a8aa093ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8119 : ℕ := Short.expand stream stride rawCell9739
noncomputable def rawCell9740 : ℕ := by
  run_tac
    let w := short (thin 28 0x5de01157a0167fc0e435809a030252f12d598d053c6a0f526430b285365c0ad27020725228acc0509578ab11f94d82e29b0bd5625d05b8b854f686a9252154e40aa9951d5b9a1166afb551a62a2951541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8120 : ℕ := Short.expand stream stride rawCell9740
noncomputable def rawCell9741 : ℕ := by
  run_tac
    let w := short (thin 40 0x7596157a02a7fc0c435817a0301472f29e5e25932521da39406cc684a5a8a492ea129c22b0bde534724aca7494278d43ca4c83d650ab4b81504e04064a4535980ac2af14823f29b05c57617aa32a15434f2a8d2e82c85c2ab920549965176993508a42a148154b2a3a8334228d5f6a5b4c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8121 : ℕ := Short.expand stream stride rawCell9741
noncomputable def rawCell9742 : ℕ := by
  run_tac
    let w := short (thin 10 0x27fc01a9320e2522b2cc054dc46ad3a255a733aaa54756a68450abed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8122 : ℕ := Short.expand stream stride rawCell9742
noncomputable def rawCell9743 : ℕ := by
  run_tac
    let w := short (thin 35 0xbbc00a7e00e55e8049ff0370d605a80c069cbcb5978954c9482998d0ace11581c928a9d2509e3509a932095942b12e05453810a129142660298abc5188fca5c1714b85ea8ee23560902adcb28b34c9aa8e89561ccea8b4354e290a9720552ca8eae4d08a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8123 : ℕ := Short.expand stream stride rawCell9743
noncomputable def rawCell9744 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5535)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8124 : ℕ := Short.expand stream stride rawCell9744
noncomputable def rawCell9745 : ℕ := by
  run_tac
    let w := short (thin 10 0x2af401bc6a0e5942b32e054dbfead51cd5aa57aaad0d568a42a0c81541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8125 : ℕ := Short.expand stream stride rawCell9745
noncomputable def rawCell9746 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5538)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8126 : ℕ := Short.expand stream stride rawCell9746
noncomputable def rawCell9747 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5539)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8127 : ℕ := Short.expand stream stride rawCell9747
noncomputable def rawCell9748 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5540)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8128 : ℕ := Short.expand stream stride rawCell9748
noncomputable def rawCell9749 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8129 : ℕ := Short.expand stream stride rawCell9749
noncomputable def rawCell9750 : ℕ := by
  run_tac
    let w := short (thin 10 0x280401a7494e23c2b2ffa54d406ad4b28ba4c9aaa55f568a12a0c4fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8130 : ℕ := Short.expand stream stride rawCell9750
noncomputable def rawCell9751 : ℕ := by
  run_tac
    let w := short (thin 10 0x21c8018e494e4ec2b247854c946ad12055a96516aca5568abea0942541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8131 : ℕ := Short.expand stream stride rawCell9751
noncomputable def rawCell9752 : ℕ := by
  run_tac
    let w := short (thin 28 0x6090113f00167ec0e439009a010246905549d1054e114f5ef2b03925353a4ad4ca94720128aa4a5093b0ab11e14d7fd29b0a3560946aba80d4f240a932ca2cd326a994355b99e166a7755194aa2957d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8132 : ℕ := Short.expand stream stride rawCell9752
noncomputable def rawCell9753 : ℕ := by
  run_tac
    let w := short (thin 40 0x729613f002a7ec0c439017a01014f2929cd20a945121d64a4064e8848cb504b3521284a2b11f253574caccf51429c22bcbde53c724ab274950995286402535494ac27614823c29affa576146a3112d43496a8c4a3549406abc58d4954eab70f150a59451264d4b286a8333c28d4eea5b29541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8133 : ℕ := Short.expand stream stride rawCell9753
noncomputable def rawCell9754 : ℕ := by
  run_tac
    let w := short (thin 10 0x27ec01af794e2012b2a4a54e382ad4ba0ba170aaa50d56a67850a9dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8134 : ℕ := Short.expand stream stride rawCell9754
noncomputable def rawCell9755 : ℕ := by
  run_tac
    let w := short (thin 35 0xc1200ab240e4fc0049fb0370e405a80406bca4b53482951448289d10ac251585d328b3d450a708a9af79491c92b09d2546654aa1009425252989d85188f0a5bfe94b851a8f1c15622c6adaa7553878aa92e82e05c2a892054e96515699352ca1aae4cf0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8135 : ℕ := Short.expand stream stride rawCell9755
noncomputable def rawCell9756 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5549)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8136 : ℕ := Short.expand stream stride rawCell9756
noncomputable def rawCell9757 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5550)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8137 : ℕ := Short.expand stream stride rawCell9757
noncomputable def rawCell9758 : ℕ := by
  run_tac
    let w := short (thin 10 0x27e001ce114e1c92b29d254d37aad2a155a4f2aaa48156a59450a64d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8138 : ℕ := Short.expand stream stride rawCell9758
noncomputable def rawCell9759 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5552)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8139 : ℕ := Short.expand stream stride rawCell9759
noncomputable def rawCell9760 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5553)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8140 : ℕ := Short.expand stream stride rawCell9760
noncomputable def rawCell9761 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5554)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8141 : ℕ := Short.expand stream stride rawCell9761
noncomputable def rawCell9762 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5555)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8142 : ℕ := Short.expand stream stride rawCell9762
noncomputable def rawCell9763 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5556)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8143 : ℕ := Short.expand stream stride rawCell9763
private noncomputable def wireM79R28S0 : ℕ × ℕ := ⟨(t3140 + ((t3152 + ((t4679 + ((t4680 + ((t3159 + ((t3160 + ((t4681 + ((t3162 + ((t3163 + ((t3164 + ((t4682 + ((t3165 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8007 + ((t8018 + ((t8019 + ((t8020 + ((t8027 + ((t8028 + ((t8029 + ((t8031 + ((t8032 + ((t8033 + ((t8034 + ((t8035 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM79R28S0 : Bundle.Follows s 35184372088832 wireM79R28S0.1 wireM79R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM79R28S1 : ℕ × ℕ := ⟨(t4683 + ((t3178 + ((t4684 + ((t4685 + ((t3186 + ((t4686 + ((t4687 + ((t3188 + ((t3189 + ((t3190 + ((t4688 + ((t3191 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8036 + ((t8049 + ((t8050 + ((t8051 + ((t8059 + ((t8060 + ((t8061 + ((t8062 + ((t8063 + ((t8064 + ((t8065 + ((t8066 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM79R28S1 : Bundle.Follows s 35184372088832 wireM79R28S1.1 wireM79R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM79R28S2 : ℕ × ℕ := ⟨(t4689 + ((t3198 + ((t3199 + ((t3200 + ((t4690 + ((t3202 + ((t3203 + ((t3205 + ((t4691 + ((t3206 + ((t3207 + ((t3209 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8067 + ((t8074 + ((t8075 + ((t8076 + ((t8077 + ((t8079 + ((t8080 + ((t8081 + ((t8082 + ((t8083 + ((t8084 + ((t8086 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM79R28S2 : Bundle.Follows s 35184372088832 wireM79R28S2.1 wireM79R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM79R28S3 : ℕ × ℕ := ⟨(t3210 + ((t3211 + ((t3212 + ((t3213 + ((t3214 + ((t3215 + ((t3216 + ((t3217 + ((t4692 + ((t4693 + ((t3218 + ((t3219 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8087 + ((t8088 + ((t8089 + ((t8090 + ((t8091 + ((t8092 + ((t8093 + ((t8094 + ((t8095 + ((t8096 + ((t8097 + ((t8098 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM79R28S3 : Bundle.Follows s 35184372088832 wireM79R28S3.1 wireM79R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM79R28S4 : ℕ × ℕ := ⟨(t4703 + ((t4704 + ((t4705 + ((t4706 + ((t4713 + ((t4716 + ((t4717 + ((t4718 + ((t4719 + ((t4727 + ((t4728 + ((t4730 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8114 + ((t8115 + ((t8116 + ((t8117 + ((t8124 + ((t8126 + ((t8127 + ((t8128 + ((t8129 + ((t8136 + ((t8137 + ((t8139 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM79R28S4 : Bundle.Follows s 35184372088832 wireM79R28S4.1 wireM79R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM79R28S5 : ℕ × ℕ := ⟨(t4731 + ((t4732 + ((t4733 + ((t4734 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8140 + ((t8141 + ((t8142 + ((t8143 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM79R28S5 : Bundle.Follows s 35184372088832 wireM79R28S5.1 wireM79R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM79R15S0 : ℕ × ℕ := ⟨(t5753 + ((t5763 + (0 <<< 5)) <<< 5)), (t8048 + ((t8058 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM79R15S0 : Bundle.Follows s 33554432 wireM79R15S0.1 wireM79R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

lemma q8000 : Good s t8000 := shift hs t8000 70368777733152 0x87800587b00100005e20057d7000a0007c90057fa001800071400583a001700065400585e000a000ca900349f000700113000323f00120017980031ac001d0017e90031a80003001c730031920012001add0031cd000900180e0031ba00120010320031a600180013400031a5000d0012da0031db00190010ba0031f9000200166e003290001e00164b0031f4000f00131800320200160010b20032040010001c940032a900030019aa00321e000d0016cb00324800180016a300333300080013220032ea000d0013c00033b6001d0051940016ab000600513a00127c0003004cc80012fc00060056990012d8001200525100130d0017005619001a5b00090051570015e2001b0051f8001a8900020051990013d100020052500017f6000b005dd00017f400010059e60013bb0003005778001826000b005a7300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8001 : Good s t8001 := shift hs t8001 70368777734145 0x91d0074e5000300188f0057d7000e0016cb00583a0019001a5700585e0013005a4d0031a5001a00561b003202001a005a7400320400150059e6003333001a0057780032ea0001005bcc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8002 : Good s t8002 := shift hs t8002 70368777734176 0x7c90074e5000300164b0057d7000e0019aa00583a00190016cb00585e00130059970031a5001a0059ae003202001a00561b0032040015005dd0003333001a0059e60032ea00010057780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8003 : Good s t8003 := shift hs t8003 70368777734144 0x5380074e5000800097d0057d70005000a4e0057fa001c0007c900583a000900091d00585e001200175f00323f00150027dd003192000a001eb1003290000f001eb90031f4001800164b003202000d00188f003204001a0022210032a90007001c9400321e0005001d3400324800020019aa00333300160016cb0032ea000d001a570033b6000d0059ff0016ab00180059970012d80017005a4d00130d000f0059ae0017b8000900561b0013d10013005a740017f60013005f6a0017f4001b005bf30013bb0013005ee50018260014005dd000235e00050059e6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8004 : Good s t8004 := shift hs t8004 70368777734144 0xa9e00587b001000097d0057d7000a000a4e0057fa00180007c900583a001700091d00585e000a000d3600349f000700175f00323f0012001f2c0031ac001d0025420031a800030027dd0031920012001c730031cd0009001ffb0031ba00120017d50031a60018001afc0031a5000d0013400031db00190016f40031f90002001eb1003290001e001eb90031f4000f00164b003202001600188f00320400100022210032a90003001c9400321e000d001d3400324800180019aa00333300080016cb0032ea000d001a570033b6001d0059ff0016ab00060054fd00127c000300566d0012fc00060059970012d80012005a4d00130d0017005699001a5b00090052510015e2001b005796001a89000200561b0013d10002005a740017f6000b005f6a0017f40001005bf30013bb0003005ee5001826000b005dd000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8005 : Good s t8005 := shift hs t8005 70368777735168 0xa4e0074e50003001eb90057d7000e001c9400583a0019001d3400585e0013005f360031a5001a005bf9003202001a005c2a0032040015005f6a003333001a005bf30032ea0001005ee50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8006 : Good s t8006 := shift hs t8006 70368777734144 0x5380074e500020008d90057e4001c00097d0057d70004000a4e0057fa001b0007c900583a001600091d00585e000d000d3600349f001500175f00323f000a001f2c0031ac000a0027dd00319200150017d50031a600180013400031db00050016f40031f90002001eb10032900013001eb90031f4000900164b003202001800188f00320400110022210032a90014001c9400321e0002001d34003248000c0019aa00333300060016cb0032ea000b001a570033b6000b0059ff0016ab0007005f360016fc0018005699001a5b001b0052510015e20013005796001a890014005bf900139a0018005c2a00139700110059ae0017b8000e00561b0013d1000b005a740017f6000b005f6a0017f4001c005bf30013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8007 : Good s t8007 := Bundle.recover ready fiveMask_ok wiredM79R28S0 0 (by decide) t8007 q3140 (by decide +kernel) (by decide +kernel)
lemma q8008 : Good s t8008 := shift hs t8008 70368777764866 0x8e90074e500030019eb0057d7000e0013b800583a0019001a3300585e00130053750031a5001a0056b9003202001a005bad003204001500565c003333001a0056f20032ea0001005b9a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8009 : Good s t8009 := shift hs t8009 70368777764897 0x6310074e500030013a00057d7000e00134b00583a00190013b800585e0013004cc80031a5001a00564a003202001a0056b900320400150056a2003333001a00565c0032ea00010056f20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8010 : Good s t8010 := shift hs t8010 70368777764928 0x70e0074e500030016460057d7000e00166500583a001900134b00585e001300513a0031a5001a005a2e003202001a00564a0032040015005a63003333001a0056a20032ea000100565c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8011 : Good s t8011 := shift hs t8011 70368777764896 0x2530074e500080007220057d700050005e20057fa001c00070e00583a000900063100585e00120010fe00323f00150017e9003192000a0019bf003290000f00166e0031f40018001646003202000d0013a0003204001a00164b0032a9000700131800321e00050010b20032480002001665003333001600134b0032ea000d0013b80033b6000d0056d40016ab001800513a0012d80017004cc800130d000f005a2e0017b8000900564a0013d100130056b90017f6001300567a0017f4001b0051990013bb00130052500018260014005a6300235e00050056a2001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8012 : Good s t8012 := shift hs t8012 70368777764896 0x86b00587b00100007220057d7000a0005e20057fa001800070e00583a001700063100585e000a000cad00349f00070010fe00323f00120017600031ac001d001b2b0031a800030017e90031920012001af50031cd00090017d60031ba00120014c70031a600180010320031a5000d0012cf0031db00190010330031f900020019bf003290001e00166e0031f4000f00164600320200160013a0003204001000164b0032a9000300131800321e000d0010b20032480018001665003333000800134b0032ea000d0013b80033b6001d0056d40016ab000600564b00127c000300520a0012fc000600513a0012d80012004cc800130d0017005605001a5b000900513b0015e2001b0051e0001a89000200564a0013d100020056b90017f6000b00567a0017f400010051990013bb0003005250001826000b005a6300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8013 : Good s t8013 := shift hs t8013 70368777765920 0x5e20074e5000300166e0057d7000e00131800583a00190010b200585e00130054fd0031a5001a005900003202001a00555f003204001500567a003333001a0051990032ea00010052500033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8014 : Good s t8014 := shift hs t8014 70368777765888 0x42f0074e500080009830057d7000500097d0057fa001c0005e200583a000900082300585e0012000ecb00323f0015002542003192000a001f30003290000f001eb10031f4001800166e003202000d001899003204001a001eb90032a9000700164b00321e000500188f003248000200131800333300160010b20032ea000d0016d50033b6000d0059d90016ab00180054fd0012d8001700566d00130d000f0059000017b8000900555f0013d10013005a910017f600130059ae0017f4001b00561b0013bb0013005a74001826001400567a00235e0005005199001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8015 : Good s t8015 := shift hs t8015 70368777765888 0x9ff00587b00100009830057d7000a00097d0057fa00180005e200583a001700082300585e000a000bd500349f0007000ecb00323f0012001b860031ac001d0025880031a8000300254200319200120017e90031cd0009001bf70031ba00120018040031a600180017d50031a5000d0010320031db00190013860031f90002001f30003290001e001eb10031f4000f00166e00320200160018990032040010001eb90032a9000300164b00321e000d00188f003248001800131800333300080010b20032ea000d0016d50033b6001d0059d90016ab000600559200127c00030056630012fc00060054fd0012d8001200566d00130d001700513a001a5b0009004cc80015e2001b005375001a89000200555f0013d10002005a910017f6000b0059ae0017f4000100561b0013bb0003005a74001826000b00567a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8016 : Good s t8016 := shift hs t8016 70368777766912 0x97d0074e50003001eb10057d7000e00164b00583a001900188f00585e0013005b910031a5001a005bca003202001a005bc300320400150059ae003333001a00561b0032ea0001005a740033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8017 : Good s t8017 := shift hs t8017 70368777765888 0x42f0074e500020007ef0057e4001c0009830057d7000400097d0057fa001b0005e200583a001600082300585e000d000bd500349f0015000ecb00323f000a001b860031ac000a00254200319200150018040031a600180010320031db00050013860031f90002001f300032900013001eb10031f4000900166e00320200180018990032040011001eb90032a9001400164b00321e000200188f003248000c00131800333300060010b20032ea000b0016d50033b6000b0059d90016ab0007005b910016fc001800513a001a5b001b004cc80015e20013005375001a890014005bca00139a0018005bc300139700110059000017b8000e00555f0013d1000b005a910017f6000b0059ae0017f4001c00561b0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8018 : Good s t8018 := Bundle.recover ready fiveMask_ok wiredM79R28S0 5 (by decide) t8018 q3152 (by decide +kernel) (by decide +kernel)
lemma q8019 : Good s t8019 := Bundle.recover ready fiveMask_ok wiredM79R28S0 10 (by decide) t8019 q4679 (by decide +kernel) (by decide +kernel)
lemma q8020 : Good s t8020 := Bundle.recover ready fiveMask_ok wiredM79R28S0 15 (by decide) t8020 q4680 (by decide +kernel) (by decide +kernel)
lemma q8021 : Good s t8021 := shift hs t8021 70368777797633 0x8fe0074e50003001b760057d7000e0013a000583a00190019eb00585e00130056630031a5001a0059a3003202001a005e58003204001500564a003333001a0056b90032ea0001005bad0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8022 : Good s t8022 := shift hs t8022 70368777797664 0x7220074e500030019bf0057d7000e00164600583a00190013a000585e00130055920031a5001a005d93003202001a0059a30032040015005a2e003333001a00564a0032ea00010056b90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8023 : Good s t8023 := shift hs t8023 70368777797632 0x50f0074e50008000a460057d700050009830057fa001c00072200583a00090008fe00585e001200115c00323f0015002588003192000a002206003290000f001f300031f400180019bf003202000d001b76003204001a001eb10032a9000700166e00321e0005001899003248000200164600333300160013a00032ea000d0019eb0033b6000d005e960016ab00180055920012d8001700566300130d000f005d930017b800090059a30013d10013005e580017f600130059000017f4001b00555f0013bb0013005a910018260014005a2e00235e000500564a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8024 : Good s t8024 := shift hs t8024 70368777797632 0xabd00587b0010000a460057d7000a0009830057fa001800072200583a00170008fe00585e000a000ccc00349f000700115c00323f0012001f590031ac001d0027ef0031a800030025880031920012001b2b0031cd0009001f070031ba0012001c770031a600180018040031a5000d0014c70031db001900169c0031f90002002206003290001e001f300031f4000f0019bf0032020016001b760032040010001eb10032a9000300166e00321e000d001899003248001800164600333300080013a00032ea000d0019eb0033b6001d005e960016ab0006005a2f00127c0003005a280012fc00060055920012d8001200566300130d001700564b001a5b000900520a0015e2001b00575a001a8900020059a30013d10002005e580017f6000b0059000017f4000100555f0013bb0003005a91001826000b005a2e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8025 : Good s t8025 := shift hs t8025 70368777798656 0x9830074e50003001f300057d7000e00166e00583a001900189900585e0013005b720031a5001a005bb3003202001a005bf50032040015005900003333001a00555f0032ea0001005a910033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8026 : Good s t8026 := shift hs t8026 70368777797632 0x50f0074e500020008c30057e4001c000a460057d700040009830057fa001b00072200583a00160008fe00585e000d000ccc00349f001500115c00323f000a001f590031ac000a0025880031920015001c770031a600180014c70031db000500169c0031f900020022060032900013001f300031f400090019bf0032020018001b760032040011001eb10032a9001400166e00321e0002001899003248000c00164600333300060013a00032ea000b0019eb0033b6000b005e960016ab0007005b720016fc001800564b001a5b001b00520a0015e2001300575a001a890014005bb300139a0018005bf50013970011005d930017b8000e0059a30013d1000b005e580017f6000b0059000017f4001c00555f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8027 : Good s t8027 := Bundle.recover ready fiveMask_ok wiredM79R28S0 20 (by decide) t8027 q3159 (by decide +kernel) (by decide +kernel)
lemma q8028 : Good s t8028 := Bundle.recover ready fiveMask_ok wiredM79R28S0 25 (by decide) t8028 q3160 (by decide +kernel) (by decide +kernel)
lemma q8029 : Good s t8029 := Bundle.recover ready fiveMask_ok wiredM79R28S0 30 (by decide) t8029 q4681 (by decide +kernel) (by decide +kernel)
lemma q8030 : Good s t8030 := shift hs t8030 70368777830400 0xa460074e500030022060057d7000e0019bf00583a0019001b7600585e0013005bb40031a5001a005f4d003202001a005f660032040015005d93003333001a0059a30032ea0001005e580033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8031 : Good s t8031 := Bundle.recover ready fiveMask_ok wiredM79R28S0 35 (by decide) t8031 q3162 (by decide +kernel) (by decide +kernel)
lemma q8032 : Good s t8032 := Bundle.recover ready fiveMask_ok wiredM79R28S0 40 (by decide) t8032 q3163 (by decide +kernel) (by decide +kernel)
lemma q8033 : Good s t8033 := Bundle.recover ready fiveMask_ok wiredM79R28S0 45 (by decide) t8033 q3164 (by decide +kernel) (by decide +kernel)
lemma q8034 : Good s t8034 := Bundle.recover ready fiveMask_ok wiredM79R28S0 50 (by decide) t8034 q4682 (by decide +kernel) (by decide +kernel)
lemma q8035 : Good s t8035 := Bundle.recover ready fiveMask_ok wiredM79R28S0 55 (by decide) t8035 q3165 (by decide +kernel) (by decide +kernel)
lemma q8036 : Good s t8036 := Bundle.recover ready fiveMask_ok wiredM79R28S1 0 (by decide) t8036 q4683 (by decide +kernel) (by decide +kernel)
lemma q8037 : Good s t8037 := shift hs t8037 70368778780674 0x8df0074e500030016180057d7000e00139900583a001900195b00585e00130057660031a5001a0051e0003202001a0057790032040015005617003333001a0056ba0032ea0001005b7a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8038 : Good s t8038 := shift hs t8038 70368778780705 0x5ee0074e500030010330057d7000e00134300583a001900139900585e001300523c0031a5001a00513b003202001a0051e00032040015005620003333001a0056170032ea00010056ba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8039 : Good s t8039 := shift hs t8039 70368778780736 0x6df0074e500030012cf0057d7000e00162300583a001900134300585e00130056470031a5001a005605003202001a00513b0032040015005a49003333001a0056200032ea00010056170033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8040 : Good s t8040 := shift hs t8040 70368778780704 0x2440074e500080005bb0057d700050005d50057fa001c0006df00583a00090005ee00585e0012000fb700323f0015001798003192000a0014c7003290000f0010320031f400180012cf003202000d001033003204001a0013400032a900070012da00321e00050010ba003248000200162300333300160013430032ea000d0013990033b6000d0056860016ab00180056470012d8001700523c00130d000f0056050017b8000900513b0013d100130051e00017f600130056190017f4001b0051570013bb00130051f80018260014005a4900235e0005005620001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8041 : Good s t8041 := shift hs t8041 70368778780704 0x87200587b00100005bb0057d7000a0005d50057fa00180006df00583a00170005ee00585e000a000c1c00349f0007000fb700323f0012001b6a0031ac001d0017600031a800030017980031920012001a830031cd00090017d30031ba001200130b0031a600180013d90031a5000d0017d20031db001900151d0031f900020014c7003290001e0010320031f4000f0012cf003202001600103300320400100013400032a900030012da00321e000d0010ba003248001800162300333300080013430032ea000d0013990033b6001d0056860016ab000600562200127c000300521d0012fc00060056470012d8001200523c00130d0017005a6a001a5b00090056eb0015e2001b005714001a89000200513b0013d100020051e00017f6000b0056190017f400010051570013bb00030051f8001826000b005a4900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8042 : Good s t8042 := shift hs t8042 70368778781697 0x7fe0074e500030013860057d7000e0010ba00583a001900168900585e00130057340031a5001a004cc8003202001a0053750032040015005157003333001a0051f80032ea00010057850033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8043 : Good s t8043 := shift hs t8043 70368778781728 0x5d50074e500030010320057d7000e0012da00583a00190010ba00585e00130056550031a5001a00513a003202001a004cc80032040015005619003333001a0051570032ea00010051f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells150 : List ℕ := [rawCell9600, rawCell9601, rawCell9602, rawCell9603, rawCell9604, rawCell9605, rawCell9606, rawCell9607, rawCell9608, rawCell9609, rawCell9610, rawCell9611, rawCell9612, rawCell9613, rawCell9614, rawCell9615, rawCell9616, rawCell9617, rawCell9618, rawCell9619, rawCell9620, rawCell9621, rawCell9622, rawCell9623, rawCell9624, rawCell9625, rawCell9626, rawCell9627, rawCell9628, rawCell9629, rawCell9630, rawCell9631, rawCell9632, rawCell9633, rawCell9634, rawCell9635, rawCell9636, rawCell9637, rawCell9638, rawCell9639, rawCell9640, rawCell9641, rawCell9642, rawCell9643, rawCell9644, rawCell9645, rawCell9646, rawCell9647, rawCell9648, rawCell9649, rawCell9650, rawCell9651, rawCell9652, rawCell9653, rawCell9654, rawCell9655, rawCell9656, rawCell9657, rawCell9658, rawCell9659, rawCell9660, rawCell9661, rawCell9662, rawCell9663]
noncomputable def group150 : Short.Bucket s stream stride := ⟨cells150,by decide +kernel,directPush (x:=rawCell9600) (by decide +kernel) q7980 (directPush (x:=rawCell9601) (by decide +kernel) q7981 (directPush (x:=rawCell9602) (by decide +kernel) q7982 (directPush (x:=rawCell9603) (by decide +kernel) q7983 (directPush (x:=rawCell9604) (by decide +kernel) q7984 (directPush (x:=rawCell9605) (by decide +kernel) q7985 (directPush (x:=rawCell9606) (by decide +kernel) q7986 (directPush (x:=rawCell9607) (by decide +kernel) q7987 (directPush (x:=rawCell9608) (by decide +kernel) q7988 (directPush (x:=rawCell9609) (by decide +kernel) q7989 (directPush (x:=rawCell9610) (by decide +kernel) q7990 (directPush (x:=rawCell9611) (by decide +kernel) q7991 (directPush (x:=rawCell9612) (by decide +kernel) q7992 (directPush (x:=rawCell9613) (by decide +kernel) q7993 (directPush (x:=rawCell9614) (by decide +kernel) q7994 (directPush (x:=rawCell9615) (by decide +kernel) q7995 (directPush (x:=rawCell9616) (by decide +kernel) q7996 (directPush (x:=rawCell9617) (by decide +kernel) q7997 (directPush (x:=rawCell9618) (by decide +kernel) q7998 (directPush (x:=rawCell9619) (by decide +kernel) q7999 (directPush (x:=rawCell9620) (by decide +kernel) q8000 (directPush (x:=rawCell9621) (by decide +kernel) q8001 (directPush (x:=rawCell9622) (by decide +kernel) q8002 (directPush (x:=rawCell9623) (by decide +kernel) q8003 (directPush (x:=rawCell9624) (by decide +kernel) q8004 (directPush (x:=rawCell9625) (by decide +kernel) q8005 (directPush (x:=rawCell9626) (by decide +kernel) q8006 (directPush (x:=rawCell9627) (by decide +kernel) q8007 (directPush (x:=rawCell9628) (by decide +kernel) q8008 (directPush (x:=rawCell9629) (by decide +kernel) q8009 (directPush (x:=rawCell9630) (by decide +kernel) q8010 (directPush (x:=rawCell9631) (by decide +kernel) q8011 (directPush (x:=rawCell9632) (by decide +kernel) q8012 (directPush (x:=rawCell9633) (by decide +kernel) q8013 (directPush (x:=rawCell9634) (by decide +kernel) q8014 (directPush (x:=rawCell9635) (by decide +kernel) q8015 (directPush (x:=rawCell9636) (by decide +kernel) q8016 (directPush (x:=rawCell9637) (by decide +kernel) q8017 (directPush (x:=rawCell9638) (by decide +kernel) q8018 (directPush (x:=rawCell9639) (by decide +kernel) q8019 (directPush (x:=rawCell9640) (by decide +kernel) q8020 (directPush (x:=rawCell9641) (by decide +kernel) q8021 (directPush (x:=rawCell9642) (by decide +kernel) q8022 (directPush (x:=rawCell9643) (by decide +kernel) q8023 (directPush (x:=rawCell9644) (by decide +kernel) q8024 (directPush (x:=rawCell9645) (by decide +kernel) q8025 (directPush (x:=rawCell9646) (by decide +kernel) q8026 (directPush (x:=rawCell9647) (by decide +kernel) q8027 (directPush (x:=rawCell9648) (by decide +kernel) q8028 (directPush (x:=rawCell9649) (by decide +kernel) q8029 (directPush (x:=rawCell9650) (by decide +kernel) q8030 (directPush (x:=rawCell9651) (by decide +kernel) q8031 (directPush (x:=rawCell9652) (by decide +kernel) q8032 (directPush (x:=rawCell9653) (by decide +kernel) q8033 (directPush (x:=rawCell9654) (by decide +kernel) q8034 (directPush (x:=rawCell9655) (by decide +kernel) q8035 (directPush (x:=rawCell9656) (by decide +kernel) q8036 (directPush (x:=rawCell9657) (by decide +kernel) q8037 (directPush (x:=rawCell9658) (by decide +kernel) q8038 (directPush (x:=rawCell9659) (by decide +kernel) q8039 (directPush (x:=rawCell9660) (by decide +kernel) q8040 (directPush (x:=rawCell9661) (by decide +kernel) q8041 (directPush (x:=rawCell9662) (by decide +kernel) q8042 (directPush (x:=rawCell9663) (by decide +kernel) q8043 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8044 : Good s t8044 := shift hs t8044 70368778781696 0x3ac0074e500080007ef0057d700050008d90057fa001c0005d500583a00090007fe00585e0012000e7900323f0015001f2c003192000a001804003290000f0017d50031f40018001032003202000d001386003204001a001afc0032a9000700134000321e00050016f400324800020012da00333300160010ba0032ea000d0016890033b6000d0057130016ab00180056550012d8001700573400130d000f00513a0017b80009004cc80013d100130053750017f600130056990017f4001b0052510013bb0013005796001826001400561900235e0005005157001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8045 : Good s t8045 := shift hs t8045 70368778781696 0x9fb00587b00100007ef0057d7000a0008d90057fa00180005d500583a00170007fe00585e000a000bbc00349f0007000e7900323f0012001e900031ac001d001b860031a80003001f2c00319200120017980031cd0009001abc0031ba00120016110031a60018001af70031a5000d0013d90031db001900166f0031f90002001804003290001e0017d50031f4000f00103200320200160013860032040010001afc0032a9000300134000321e000d0016f400324800180012da00333300080010ba0032ea000d0016890033b6001d0057130016ab000600519400127c00030053500012fc00060056550012d8001200573400130d0017005647001a5b000900523c0015e2001b005766001a890002004cc80013d100020053750017f6000b0056990017f400010052510013bb0003005796001826000b00561900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8046 : Good s t8046 := shift hs t8046 70368778782720 0x8d90074e500030017d50057d7000e00134000583a00190016f400585e0013005e500031a5001a0054fd003202001a00566d0032040015005699003333001a0052510032ea00010057960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8047 : Good s t8047 := shift hs t8047 70368778781696 0x3ac0074e500020008e60057e4001c0007ef0057d700040008d90057fa001b0005d500583a00160007fe00585e000d000bbc00349f0015000e7900323f000a001e900031ac000a001f2c00319200150016110031a600180013d90031db000500166f0031f9000200180400329000130017d50031f4000900103200320200180013860032040011001afc0032a9001400134000321e00020016f4003248000c0012da00333300060010ba0032ea000b0016890033b6000b0057130016ab0007005e500016fc0018005647001a5b001b00523c0015e20013005766001a8900140054fd00139a001800566d001397001100513a0017b8000e004cc80013d1000b0053750017f6000b0056990017f4001c0052510013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8048 : Good s t8048 := Bundle.recover ready fiveMask_ok wiredM79R15S0 0 (by decide) t8048 q5753 (by decide +kernel) (by decide +kernel)
lemma q8049 : Good s t8049 := Bundle.recover ready fiveMask_ok wiredM79R28S1 5 (by decide) t8049 q3178 (by decide +kernel) (by decide +kernel)
lemma q8050 : Good s t8050 := Bundle.recover ready fiveMask_ok wiredM79R28S1 10 (by decide) t8050 q4684 (by decide +kernel) (by decide +kernel)
lemma q8051 : Good s t8051 := Bundle.recover ready fiveMask_ok wiredM79R28S1 15 (by decide) t8051 q4685 (by decide +kernel) (by decide +kernel)
lemma q8052 : Good s t8052 := shift hs t8052 70368778813441 0x7f80074e5000300169c0057d7000e00103300583a001900161800585e00130053500031a5001a00520a003202001a00575a003204001500513b003333001a0051e00032ea00010057790033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8053 : Good s t8053 := shift hs t8053 70368778813472 0x5bb0074e500030014c70057d7000e0012cf00583a001900103300585e00130051940031a5001a00564b003202001a00520a0032040015005605003333001a00513b0032ea00010051e00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8054 : Good s t8054 := shift hs t8054 70368778813440 0x3bb0074e500080008c30057d700050007ef0057fa001c0005bb00583a00090007f800585e0012000d4e00323f0015001b86003192000a001c77003290000f0018040031f400180014c7003202000d00169c003204001a0017d50032a9000700103200321e000500138600324800020012cf00333300160010330032ea000d0016180033b6000d005aa90016ab00180051940012d8001700535000130d000f00564b0017b8000900520a0013d1001300575a0017f6001300513a0017f4001b004cc80013bb0013005375001826001400560500235e000500513b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8055 : Good s t8055 := shift hs t8055 70368778813440 0x9f800587b00100008c30057d7000a0007ef0057fa00180005bb00583a00170007f800585e000a000b8200349f0007000d4e00323f0012001de10031ac001d001f590031a80003001b8600319200120017600031cd0009001a800031ba001200195c0031a600180016110031a5000d00130b0031db00190016800031f90002001c77003290001e0018040031f4000f0014c7003202001600169c00320400100017d50032a9000300103200321e000d00138600324800180012cf00333300080010330032ea000d0016180033b6001d005aa90016ab00060056d400127c000300570e0012fc00060051940012d8001200535000130d0017005622001a5b000900521d0015e2001b00571d001a89000200520a0013d1000200575a0017f6000b00513a0017f40001004cc80013bb0003005375001826000b00560500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8056 : Good s t8056 := shift hs t8056 70368778814464 0x7ef0074e500030018040057d7000e00103200583a001900138600585e00130059ff0031a5001a005592003202001a005663003204001500513a003333001a004cc80032ea00010053750033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8057 : Good s t8057 := shift hs t8057 70368778813440 0x3bb0074e500020008da0057e4001c0008c30057d700040007ef0057fa001b0005bb00583a00160007f800585e000d000b8200349f0015000d4e00323f000a001de10031ac000a001b86003192001500195c0031a6001800130b0031db00050016800031f90002001c7700329000130018040031f400090014c7003202001800169c00320400110017d50032a9001400103200321e0002001386003248000c0012cf00333300060010330032ea000b0016180033b6000b005aa90016ab00070059ff0016fc0018005622001a5b001b00521d0015e2001300571d001a89001400559200139a0018005663001397001100564b0017b8000e00520a0013d1000b00575a0017f6000b00513a0017f4001c004cc80013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8058 : Good s t8058 := Bundle.recover ready fiveMask_ok wiredM79R15S0 5 (by decide) t8058 q5763 (by decide +kernel) (by decide +kernel)
lemma q8059 : Good s t8059 := Bundle.recover ready fiveMask_ok wiredM79R28S1 20 (by decide) t8059 q3186 (by decide +kernel) (by decide +kernel)
lemma q8060 : Good s t8060 := Bundle.recover ready fiveMask_ok wiredM79R28S1 25 (by decide) t8060 q4686 (by decide +kernel) (by decide +kernel)
lemma q8061 : Good s t8061 := Bundle.recover ready fiveMask_ok wiredM79R28S1 30 (by decide) t8061 q4687 (by decide +kernel) (by decide +kernel)
lemma q8062 : Good s t8062 := Bundle.recover ready fiveMask_ok wiredM79R28S1 35 (by decide) t8062 q3188 (by decide +kernel) (by decide +kernel)
lemma q8063 : Good s t8063 := Bundle.recover ready fiveMask_ok wiredM79R28S1 40 (by decide) t8063 q3189 (by decide +kernel) (by decide +kernel)
lemma q8064 : Good s t8064 := Bundle.recover ready fiveMask_ok wiredM79R28S1 45 (by decide) t8064 q3190 (by decide +kernel) (by decide +kernel)
lemma q8065 : Good s t8065 := Bundle.recover ready fiveMask_ok wiredM79R28S1 50 (by decide) t8065 q4688 (by decide +kernel) (by decide +kernel)
lemma q8066 : Good s t8066 := Bundle.recover ready fiveMask_ok wiredM79R28S1 55 (by decide) t8066 q3191 (by decide +kernel) (by decide +kernel)
lemma q8067 : Good s t8067 := Bundle.recover ready fiveMask_ok wiredM79R28S2 0 (by decide) t8067 q4689 (by decide +kernel) (by decide +kernel)
lemma q8068 : Good s t8068 := shift hs t8068 70368779829249 0x8e00074e500030016800057d7000e00151d00583a001900194900585e00130057540031a5001a00521d003202001a00571d00320400150056eb003333001a0057140032ea0001005b1e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8069 : Good s t8069 := shift hs t8069 70368779829280 0x6fc0074e5000300130b0057d7000e0017d200583a001900151d00585e00130056b60031a5001a005622003202001a00521d0032040015005a6a003333001a0056eb0032ea00010057140033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8070 : Good s t8070 := shift hs t8070 70368779829248 0x4830074e500080008da0057d700050008e60057fa001c0006fc00583a00090008e000585e00120011a400323f0015001e90003192000a00195c003290000f0016110031f4001800130b003202000d001680003204001a001af70032a900070013d900321e000500166f00324800020017d2003333001600151d0032ea000d0019490033b6000d005ae70016ab00180056b60012d8001700575400130d000f0056220017b8000900521d0013d1001300571d0017f600130056470017f4001b00523c0013bb00130057660018260014005a6a00235e00050056eb001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8071 : Good s t8071 := shift hs t8071 70368779829248 0xac900587b00100008da0057d7000a0008e60057fa00180006fc00583a00170008e000585e000a000d2a00349f00070011a400323f00120023010031ac001d001de10031a80003001e900031920012001b6a0031cd0009001f810031ba001200193b0031a60018001ab00031a5000d0019ae0031db0019001b250031f9000200195c003290001e0016110031f4000f00130b00320200160016800032040010001af70032a900030013d900321e000d00166f00324800180017d2003333000800151d0032ea000d0019490033b6001d005ae70016ab000600568600127c00030057350012fc00060056b60012d8001200575400130d0017005be1001a5b00090058260015e2001b005b35001a89000200521d0013d1000200571d0017f6000b0056470017f4000100523c0013bb0003005766001826000b005a6a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8072 : Good s t8072 := shift hs t8072 70368779830272 0x8e60074e500030016110057d7000e0013d900583a001900166f00585e0013005e390031a5001a005194003202001a0053500032040015005647003333001a00523c0032ea00010057660033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8073 : Good s t8073 := shift hs t8073 70368779829248 0x4830074e50002000a2a0057e4001c0008da0057d700040008e60057fa001b0006fc00583a00160008e000585e000d000d2a00349f00150011a400323f000a0023010031ac000a001e90003192001500193b0031a600180019ae0031db0005001b250031f9000200195c00329000130016110031f4000900130b00320200180016800032040011001af70032a900140013d900321e000200166f003248000c0017d2003333000600151d0032ea000b0019490033b6000b005ae70016ab0007005e390016fc0018005be1001a5b001b0058260015e20013005b35001a89001400519400139a001800535000139700110056220017b8000e00521d0013d1000b00571d0017f6000b0056470017f4001c00523c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8074 : Good s t8074 := Bundle.recover ready fiveMask_ok wiredM79R28S2 5 (by decide) t8074 q3198 (by decide +kernel) (by decide +kernel)
lemma q8075 : Good s t8075 := Bundle.recover ready fiveMask_ok wiredM79R28S2 10 (by decide) t8075 q3199 (by decide +kernel) (by decide +kernel)
lemma q8076 : Good s t8076 := Bundle.recover ready fiveMask_ok wiredM79R28S2 15 (by decide) t8076 q3200 (by decide +kernel) (by decide +kernel)
lemma q8077 : Good s t8077 := Bundle.recover ready fiveMask_ok wiredM79R28S2 20 (by decide) t8077 q4690 (by decide +kernel) (by decide +kernel)
lemma q8078 : Good s t8078 := shift hs t8078 70368779862016 0x8da0074e5000300195c0057d7000e00130b00583a001900168000585e00130057130031a5001a0056d4003202001a00570e0032040015005622003333001a00521d0032ea000100571d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8079 : Good s t8079 := Bundle.recover ready fiveMask_ok wiredM79R28S2 25 (by decide) t8079 q3202 (by decide +kernel) (by decide +kernel)
lemma q8080 : Good s t8080 := Bundle.recover ready fiveMask_ok wiredM79R28S2 30 (by decide) t8080 q3203 (by decide +kernel) (by decide +kernel)
lemma q8081 : Good s t8081 := Bundle.recover ready fiveMask_ok wiredM79R28S2 35 (by decide) t8081 q3205 (by decide +kernel) (by decide +kernel)
lemma q8082 : Good s t8082 := Bundle.recover ready fiveMask_ok wiredM79R28S2 40 (by decide) t8082 q4691 (by decide +kernel) (by decide +kernel)
lemma q8083 : Good s t8083 := Bundle.recover ready fiveMask_ok wiredM79R28S2 45 (by decide) t8083 q3206 (by decide +kernel) (by decide +kernel)
lemma q8084 : Good s t8084 := Bundle.recover ready fiveMask_ok wiredM79R28S2 50 (by decide) t8084 q3207 (by decide +kernel) (by decide +kernel)
lemma q8085 : Good s t8085 := shift hs t8085 70368780877824 0xa2a0074e5000300193b0057d7000e0019ae00583a0019001b2500585e0013005e800031a5001a005686003202001a0057350032040015005be1003333001a0058260032ea0001005b350033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8086 : Good s t8086 := Bundle.recover ready fiveMask_ok wiredM79R28S2 55 (by decide) t8086 q3209 (by decide +kernel) (by decide +kernel)
lemma q8087 : Good s t8087 := Bundle.recover ready fiveMask_ok wiredM79R28S3 0 (by decide) t8087 q3210 (by decide +kernel) (by decide +kernel)
lemma q8088 : Good s t8088 := Bundle.recover ready fiveMask_ok wiredM79R28S3 5 (by decide) t8088 q3211 (by decide +kernel) (by decide +kernel)
lemma q8089 : Good s t8089 := Bundle.recover ready fiveMask_ok wiredM79R28S3 10 (by decide) t8089 q3212 (by decide +kernel) (by decide +kernel)
lemma q8090 : Good s t8090 := Bundle.recover ready fiveMask_ok wiredM79R28S3 15 (by decide) t8090 q3213 (by decide +kernel) (by decide +kernel)
lemma q8091 : Good s t8091 := Bundle.recover ready fiveMask_ok wiredM79R28S3 20 (by decide) t8091 q3214 (by decide +kernel) (by decide +kernel)
lemma q8092 : Good s t8092 := Bundle.recover ready fiveMask_ok wiredM79R28S3 25 (by decide) t8092 q3215 (by decide +kernel) (by decide +kernel)
lemma q8093 : Good s t8093 := Bundle.recover ready fiveMask_ok wiredM79R28S3 30 (by decide) t8093 q3216 (by decide +kernel) (by decide +kernel)
lemma q8094 : Good s t8094 := Bundle.recover ready fiveMask_ok wiredM79R28S3 35 (by decide) t8094 q3217 (by decide +kernel) (by decide +kernel)
lemma q8095 : Good s t8095 := Bundle.recover ready fiveMask_ok wiredM79R28S3 40 (by decide) t8095 q4692 (by decide +kernel) (by decide +kernel)
lemma q8096 : Good s t8096 := Bundle.recover ready fiveMask_ok wiredM79R28S3 45 (by decide) t8096 q4693 (by decide +kernel) (by decide +kernel)
lemma q8097 : Good s t8097 := Bundle.recover ready fiveMask_ok wiredM79R28S3 50 (by decide) t8097 q3218 (by decide +kernel) (by decide +kernel)
lemma q8098 : Good s t8098 := Bundle.recover ready fiveMask_ok wiredM79R28S3 55 (by decide) t8098 q3219 (by decide +kernel) (by decide +kernel)
lemma q8099 : Good s t8099 := shift hs t8099 70368811286530 0xa920074e50003001dc50057d7000e001ba300583a001900211d00585e0013005b960031a5001a0058d0003202001a005f3a0032040015005d26003333001a005d190032ea00010062bb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8100 : Good s t8100 := shift hs t8100 70368811286561 0x8a00074e500030017d60057d7000e001b2000583a0019001ba300585e001300552d0031a5001a0058fd003202001a0058d00032040015005d06003333001a005d260032ea0001005d190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8101 : Good s t8101 := shift hs t8101 70368811286592 0x9580074e50003001af50057d7000e001e6300583a0019001b2000585e00130058e10031a5001a005cf3003202001a0058fd0032040015006034003333001a005d060032ea0001005d260033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8102 : Good s t8102 := shift hs t8102 70368777732096 0xab70074e5000800035d0057d7000500034c0057fa001c0002c000583a000900038900585e00120001af00323f00150005e5003192000a00050f003290000f00042f0031f40018000253003202000d0003bc003204001a0005380032a9000700026200321e00050003d2003248000200031800333300160002a90032ea000d0004b20033b6000d0008da0016ab00180005d50012d800170007fe00130d000f00070e0017b800090006310013d100130008e90017f600130007140017f4001b0006540013bb00130008f3001826001400084300235e0005000721001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8103 : Good s t8103 := shift hs t8103 70368811286528 0x5120074e500080005de0057d700050005e50057fa001c0004a000583a000900060200585e001200088f00323f0015000b46003192000a000abd003290000f0009ff0031f4001800086b003202000d000a03003204001a000a9e0032a9000700087800321e0005000a15003248000200095800333300160008a00032ea000d000a920033b6000d001de10016ab00180017980012d80017001abc00130d000f001af50017b800090017d60013d10013001dc50017f60013001add0017f4001b00180e0013bb0013001dc60018260014001e6300235e0005001b20001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8104 : Good s t8104 := shift hs t8104 70368811286560 0x4a00074e5000800086b0057d700050008780057fa001c00095800583a00090008a000585e00120016f500323f0015002391003192000a001b2b003290000f0017e90031f40018001af5003202000d0017d6003204001a001c730032a90007001add00321e000500180e0032480002001e630033330016001b200032ea000d001ba30033b6000d0058800016ab00180058e10012d8001700552d00130d000f005cf30017b800090058fd0013d100130058d00017f60013005d440017f4001b00590f0013bb00130058d1001826001400603400235e0005005d06001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8105 : Good s t8105 := shift hs t8105 70368777732096 0xab70074e5000300035d0057d7000e0002c000583a001900038900585e00130003ac0031a5001a000253003202001a0003bc0032040015000318003333001a0002a90032ea00010004b20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8106 : Good s t8106 := shift hs t8106 70368811286528 0x5120074e500030005de0057d7000e0004a000583a001900060200585e00130009fb0031a5001a00086b003202001a000a030032040015000958003333001a0008a00032ea0001000a920033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8107 : Good s t8107 := shift hs t8107 70368811287552 0x5e50074e500030009ff0057d7000e00087800583a0019000a1500585e0013001f2c0031a5001a0017e9003202001a001bf70032040015001add003333001a00180e0032ea0001001dc60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells151 : List ℕ := [rawCell9664, rawCell9665, rawCell9666, rawCell9667, rawCell9668, rawCell9669, rawCell9670, rawCell9671, rawCell9672, rawCell9673, rawCell9674, rawCell9675, rawCell9676, rawCell9677, rawCell9678, rawCell9679, rawCell9680, rawCell9681, rawCell9682, rawCell9683, rawCell9684, rawCell9685, rawCell9686, rawCell9687, rawCell9688, rawCell9689, rawCell9690, rawCell9691, rawCell9692, rawCell9693, rawCell9694, rawCell9695, rawCell9696, rawCell9697, rawCell9698, rawCell9699, rawCell9700, rawCell9701, rawCell9702, rawCell9703, rawCell9704, rawCell9705, rawCell9706, rawCell9707, rawCell9708, rawCell9709, rawCell9710, rawCell9711, rawCell9712, rawCell9713, rawCell9714, rawCell9715, rawCell9716, rawCell9717, rawCell9718, rawCell9719, rawCell9720, rawCell9721, rawCell9722, rawCell9723, rawCell9724, rawCell9725, rawCell9726, rawCell9727]
noncomputable def group151 : Short.Bucket s stream stride := ⟨cells151,by decide +kernel,directPush (x:=rawCell9664) (by decide +kernel) q8044 (directPush (x:=rawCell9665) (by decide +kernel) q8045 (directPush (x:=rawCell9666) (by decide +kernel) q8046 (directPush (x:=rawCell9667) (by decide +kernel) q8047 (directPush (x:=rawCell9668) (by decide +kernel) q8048 (directPush (x:=rawCell9669) (by decide +kernel) q8049 (directPush (x:=rawCell9670) (by decide +kernel) q8050 (directPush (x:=rawCell9671) (by decide +kernel) q8051 (directPush (x:=rawCell9672) (by decide +kernel) q8052 (directPush (x:=rawCell9673) (by decide +kernel) q8053 (directPush (x:=rawCell9674) (by decide +kernel) q8054 (directPush (x:=rawCell9675) (by decide +kernel) q8055 (directPush (x:=rawCell9676) (by decide +kernel) q8056 (directPush (x:=rawCell9677) (by decide +kernel) q8057 (directPush (x:=rawCell9678) (by decide +kernel) q8058 (directPush (x:=rawCell9679) (by decide +kernel) q8059 (directPush (x:=rawCell9680) (by decide +kernel) q8060 (directPush (x:=rawCell9681) (by decide +kernel) q8061 (directPush (x:=rawCell9682) (by decide +kernel) q8062 (directPush (x:=rawCell9683) (by decide +kernel) q8063 (directPush (x:=rawCell9684) (by decide +kernel) q8064 (directPush (x:=rawCell9685) (by decide +kernel) q8065 (directPush (x:=rawCell9686) (by decide +kernel) q8066 (directPush (x:=rawCell9687) (by decide +kernel) q8067 (directPush (x:=rawCell9688) (by decide +kernel) q8068 (directPush (x:=rawCell9689) (by decide +kernel) q8069 (directPush (x:=rawCell9690) (by decide +kernel) q8070 (directPush (x:=rawCell9691) (by decide +kernel) q8071 (directPush (x:=rawCell9692) (by decide +kernel) q8072 (directPush (x:=rawCell9693) (by decide +kernel) q8073 (directPush (x:=rawCell9694) (by decide +kernel) q8074 (directPush (x:=rawCell9695) (by decide +kernel) q8075 (directPush (x:=rawCell9696) (by decide +kernel) q8076 (directPush (x:=rawCell9697) (by decide +kernel) q8077 (directPush (x:=rawCell9698) (by decide +kernel) q8078 (directPush (x:=rawCell9699) (by decide +kernel) q8079 (directPush (x:=rawCell9700) (by decide +kernel) q8080 (directPush (x:=rawCell9701) (by decide +kernel) q8081 (directPush (x:=rawCell9702) (by decide +kernel) q8082 (directPush (x:=rawCell9703) (by decide +kernel) q8083 (directPush (x:=rawCell9704) (by decide +kernel) q8084 (directPush (x:=rawCell9705) (by decide +kernel) q8085 (directPush (x:=rawCell9706) (by decide +kernel) q8086 (directPush (x:=rawCell9707) (by decide +kernel) q8087 (directPush (x:=rawCell9708) (by decide +kernel) q8088 (directPush (x:=rawCell9709) (by decide +kernel) q8089 (directPush (x:=rawCell9710) (by decide +kernel) q8090 (directPush (x:=rawCell9711) (by decide +kernel) q8091 (directPush (x:=rawCell9712) (by decide +kernel) q8092 (directPush (x:=rawCell9713) (by decide +kernel) q8093 (directPush (x:=rawCell9714) (by decide +kernel) q8094 (directPush (x:=rawCell9715) (by decide +kernel) q8095 (directPush (x:=rawCell9716) (by decide +kernel) q8096 (directPush (x:=rawCell9717) (by decide +kernel) q8097 (directPush (x:=rawCell9718) (by decide +kernel) q8098 (directPush (x:=rawCell9719) (by decide +kernel) q8099 (directPush (x:=rawCell9720) (by decide +kernel) q8100 (directPush (x:=rawCell9721) (by decide +kernel) q8101 (directPush (x:=rawCell9722) (by decide +kernel) q8102 (directPush (x:=rawCell9723) (by decide +kernel) q8103 (directPush (x:=rawCell9724) (by decide +kernel) q8104 (directPush (x:=rawCell9725) (by decide +kernel) q8105 (directPush (x:=rawCell9726) (by decide +kernel) q8106 (directPush (x:=rawCell9727) (by decide +kernel) q8107 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8108 : Good s t8108 := shift hs t8108 70368811287553 0xa150074e50003001bf70057d7000e00180e00583a0019001dc600585e0013005bd90031a5001a005530003202001a005bd8003204001500590f003333001a0058d10032ea0001005f500033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8109 : Good s t8109 := shift hs t8109 70368811287584 0x8780074e500030017e90057d7000e001add00583a001900180e00585e00130058ea0031a5001a0058fe003202001a0055300032040015005d44003333001a00590f0032ea00010058d10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8110 : Good s t8110 := shift hs t8110 70368811287552 0x5e50074e500080009ff0057d70005000a9e0057fa001c00087800583a0009000a1500585e00120018e600323f0015002922003192000a002588003290000f0025420031f400180017e9003202000d001bf7003204001a0027dd0032a90007001c7300321e0005001ffb0032480002001add003333001600180e0032ea000d001dc60033b6000d005b390016ab00180058ea0012d80017005bd900130d000f0058fe0017b800090055300013d10013005bd80017f60013005fc50017f4001b005c490013bb0013005f8c0018260014005d4400235e000500590f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8111 : Good s t8111 := shift hs t8111 70368811287552 0xb4600587b00100009ff0057d7000a000a9e0057fa001800087800583a0017000a1500585e000a00128e00349f00070018e600323f00120022d60031ac001d0026c50031a8000300292200319200120023910031cd00090027060031ba0012001b860031a60018001f2c0031a5000d0017980031db0019001abc0031f90002002588003290001e0025420031f4000f0017e90032020016001bf700320400100027dd0032a90003001c7300321e000d001ffb0032480018001add003333000800180e0032ea000d001dc60033b6001d005b390016ab000600550300127c00030057cb0012fc00060058ea0012d80012005bd900130d00170058e1001a5b000900552d0015e2001b005b96001a8900020055300013d10002005bd80017f6000b005fc50017f40001005c490013bb0003005f8c001826000b005d4400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8112 : Good s t8112 := shift hs t8112 70368811288576 0xa9e0074e500030025420057d7000e001c7300583a0019001ffb00585e001300608b0031a5001a005d73003202001a005d790032040015005fc5003333001a005c490032ea0001005f8c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8113 : Good s t8113 := shift hs t8113 70368811287552 0x5e50074e500020009fb0057e4001c0009ff0057d70004000a9e0057fa001b00087800583a0016000a1500585e000d00128e00349f00150018e600323f000a0022d60031ac000a0029220031920015001b860031a600180017980031db0005001abc0031f9000200258800329000130025420031f400090017e90032020018001bf700320400110027dd0032a90014001c7300321e0002001ffb003248000c001add003333000600180e0032ea000b001dc60033b6000b005b390016ab000700608b0016fc00180058e1001a5b001b00552d0015e20013005b96001a890014005d7300139a0018005d7900139700110058fe0017b8000e0055300013d1000b005bd80017f6000b005fc50017f4001c005c490013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8114 : Good s t8114 := Bundle.recover ready fiveMask_ok wiredM79R28S4 0 (by decide) t8114 q4703 (by decide +kernel) (by decide +kernel)
lemma q8115 : Good s t8115 := Bundle.recover ready fiveMask_ok wiredM79R28S4 5 (by decide) t8115 q4704 (by decide +kernel) (by decide +kernel)
lemma q8116 : Good s t8116 := Bundle.recover ready fiveMask_ok wiredM79R28S4 10 (by decide) t8116 q4705 (by decide +kernel) (by decide +kernel)
lemma q8117 : Good s t8117 := Bundle.recover ready fiveMask_ok wiredM79R28S4 15 (by decide) t8117 q4706 (by decide +kernel) (by decide +kernel)
lemma q8118 : Good s t8118 := shift hs t8118 70368811319297 0xa030074e50003001f070057d7000e0017d600583a0019001dc500585e00130057cb0031a5001a0058eb003202001a005f5d00320400150058fd003333001a0058d00032ea0001005f3a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8119 : Good s t8119 := shift hs t8119 70368811319328 0x86b0074e50003001b2b0057d7000e001af500583a00190017d600585e00130055030031a5001a005ce1003202001a0058eb0032040015005cf3003333001a0058fd0032ea00010058d00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8120 : Good s t8120 := shift hs t8120 70368811319296 0x5de0074e50008000abd0057d700050009ff0057fa001c00086b00583a0009000a0300585e001200144400323f00150026c5003192000a0027ef003290000f0025880031f40018001b2b003202000d001f07003204001a0025420032a900070017e900321e0005001bf70032480002001af500333300160017d60032ea000d001dc50033b6000d005eb90016ab00180055030012d800170057cb00130d000f005ce10017b800090058eb0013d10013005f5d0017f600130058fe0017f4001b0055300013bb0013005bd80018260014005cf300235e00050058fd001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8121 : Good s t8121 := shift hs t8121 70368811319296 0xb4100587b0010000abd0057d7000a0009ff0057fa001800086b00583a0017000a0300585e000a000e6300349f000700144400323f00120026ac0031ac001d002a9b0031a800030026c50031920012001f010031cd00090022bf0031ba0012001f590031a60018001b860031a5000d0017600031db0019001a800031f900020027ef003290001e0025880031f4000f001b2b0032020016001f0700320400100025420032a900030017e900321e000d001bf70032480018001af500333300080017d60032ea000d001dc50033b6001d005eb90016ab0006005b9d00127c0003005b4d0012fc00060055030012d800120057cb00130d001700589b001a5b00090054f40015e2001b005b24001a8900020058eb0013d10002005f5d0017f6000b0058fe0017f400010055300013bb0003005bd8001826000b005cf300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8122 : Good s t8122 := shift hs t8122 70368811320320 0x9ff0074e500030025880057d7000e0017e900583a0019001bf700585e0013005d6c0031a5001a005d9f003202001a005d8e00320400150058fe003333001a0055300032ea0001005bd80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8123 : Good s t8123 := shift hs t8123 70368811319296 0x5de0074e500020009f80057e4001c000abd0057d700040009ff0057fa001b00086b00583a0016000a0300585e000d000e6300349f001500144400323f000a0026ac0031ac000a0026c50031920015001f590031a600180017600031db0005001a800031f900020027ef00329000130025880031f40009001b2b0032020018001f0700320400110025420032a900140017e900321e0002001bf7003248000c001af500333300060017d60032ea000b001dc50033b6000b005eb90016ab0007005d6c0016fc001800589b001a5b001b0054f40015e20013005b24001a890014005d9f00139a0018005d8e0013970011005ce10017b8000e0058eb0013d1000b005f5d0017f6000b0058fe0017f4001c0055300013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8124 : Good s t8124 := Bundle.recover ready fiveMask_ok wiredM79R28S4 20 (by decide) t8124 q4713 (by decide +kernel) (by decide +kernel)
lemma q8125 : Good s t8125 := shift hs t8125 70368811352064 0xabd0074e500030027ef0057d7000e001b2b00583a0019001f0700585e0013005d5a0031a5001a006094003202001a0060b20032040015005ce1003333001a0058eb0032ea0001005f5d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8126 : Good s t8126 := Bundle.recover ready fiveMask_ok wiredM79R28S4 25 (by decide) t8126 q4716 (by decide +kernel) (by decide +kernel)
lemma q8127 : Good s t8127 := Bundle.recover ready fiveMask_ok wiredM79R28S4 30 (by decide) t8127 q4717 (by decide +kernel) (by decide +kernel)
lemma q8128 : Good s t8128 := Bundle.recover ready fiveMask_ok wiredM79R28S4 35 (by decide) t8128 q4718 (by decide +kernel) (by decide +kernel)
lemma q8129 : Good s t8129 := Bundle.recover ready fiveMask_ok wiredM79R28S4 40 (by decide) t8129 q4719 (by decide +kernel) (by decide +kernel)
lemma q8130 : Good s t8130 := shift hs t8130 70368812335105 0xa010074e50003001a800057d7000e0017d300583a0019001d9400585e0013005b5c0031a5001a0054f4003202001a005b24003204001500590a003333001a0058df0032ea0001005efa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8131 : Good s t8131 := shift hs t8131 70368812335136 0x8720074e500030017600057d7000e001a8300583a00190017d300585e00130058ac0031a5001a00589b003202001a0054f40032040015005cad003333001a00590a0032ea00010058df0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8132 : Good s t8132 := shift hs t8132 70368812335104 0x6090074e500080009f80057d700050009fb0057fa001c00087200583a0009000a0100585e00120018df00323f00150022d6003192000a001f59003290000f001b860031f40018001760003202000d001a80003204001a001f2c0032a9000700179800321e0005001abc0032480002001a8300333300160017d30032ea000d001d940033b6000d005eac0016ab00180058ac0012d80017005b5c00130d000f00589b0017b800090054f40013d10013005b240017f600130058e10017f4001b00552d0013bb0013005b960018260014005cad00235e000500590a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8133 : Good s t8133 := shift hs t8133 70368812335104 0xb3e00587b00100009f80057d7000a0009fb0057fa001800087200583a0017000a0100585e000a00126000349f00070018df00323f00120029040031ac001d0026ac0031a800030022d6003192001200238f0031cd00090026cc0031ba0012001de10031a60018001e900031a5000d001b6a0031db0019001f810031f90002001f59003290001e001b860031f4000f0017600032020016001a800032040010001f2c0032a9000300179800321e000d001abc0032480018001a8300333300080017d30032ea000d001d940033b6001d005eac0016ab000600588000127c0003005af10012fc00060058ac0012d80012005b5c00130d0017005f0c001a5b0009005ba90015e2001b005ed3001a8900020054f40013d10002005b240017f6000b0058e10017f4000100552d0013bb0003005b96001826000b005cad00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8134 : Good s t8134 := shift hs t8134 70368812336128 0x9fb0074e50003001b860057d7000e00179800583a0019001abc00585e0013005f3b0031a5001a005503003202001a0057cb00320400150058e1003333001a00552d0032ea0001005b960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8135 : Good s t8135 := shift hs t8135 70368812335104 0x6090074e50002000ac90057e4001c0009f80057d700040009fb0057fa001b00087200583a0016000a0100585e000d00126000349f00150018df00323f000a0029040031ac000a0022d60031920015001de10031a60018001b6a0031db0005001f810031f90002001f590032900013001b860031f400090017600032020018001a800032040011001f2c0032a9001400179800321e0002001abc003248000c001a8300333300060017d30032ea000b001d940033b6000b005eac0016ab0007005f3b0016fc0018005f0c001a5b001b005ba90015e20013005ed3001a89001400550300139a00180057cb001397001100589b0017b8000e0054f40013d1000b005b240017f6000b0058e10017f4001c00552d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8136 : Good s t8136 := Bundle.recover ready fiveMask_ok wiredM79R28S4 45 (by decide) t8136 q4727 (by decide +kernel) (by decide +kernel)
lemma q8137 : Good s t8137 := Bundle.recover ready fiveMask_ok wiredM79R28S4 50 (by decide) t8137 q4728 (by decide +kernel) (by decide +kernel)
lemma q8138 : Good s t8138 := shift hs t8138 70368812367872 0x9f80074e50003001f590057d7000e00176000583a0019001a8000585e0013005b390031a5001a005b9d003202001a005b4d003204001500589b003333001a0054f40032ea0001005b240033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8139 : Good s t8139 := Bundle.recover ready fiveMask_ok wiredM79R28S4 55 (by decide) t8139 q4730 (by decide +kernel) (by decide +kernel)
lemma q8140 : Good s t8140 := Bundle.recover ready fiveMask_ok wiredM79R28S5 0 (by decide) t8140 q4731 (by decide +kernel) (by decide +kernel)
lemma q8141 : Good s t8141 := Bundle.recover ready fiveMask_ok wiredM79R28S5 5 (by decide) t8141 q4732 (by decide +kernel) (by decide +kernel)
lemma q8142 : Good s t8142 := Bundle.recover ready fiveMask_ok wiredM79R28S5 10 (by decide) t8142 q4733 (by decide +kernel) (by decide +kernel)
lemma q8143 : Good s t8143 := Bundle.recover ready fiveMask_ok wiredM79R28S5 15 (by decide) t8143 q4734 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
