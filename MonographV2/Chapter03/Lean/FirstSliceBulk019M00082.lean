module
public import FirstSliceBulk019M00081
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell10055 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 6994)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8432 : ℕ := Short.expand stream stride rawCell10055
noncomputable def rawCell10056 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3586)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8433 : ℕ := Short.expand stream stride rawCell10056
noncomputable def rawCell10057 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5604)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8434 : ℕ := Short.expand stream stride rawCell10057
noncomputable def rawCell10058 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5605)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8435 : ℕ := Short.expand stream stride rawCell10058
noncomputable def rawCell10059 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cb001a0c14e7d49731012ccaa2ad16dd5a2bdaab2a62e933850cf38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8436 : ℕ := Short.expand stream stride rawCell10059
noncomputable def rawCell10060 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3588)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8437 : ℕ := Short.expand stream stride rawCell10060
noncomputable def rawCell10061 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3589)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8438 : ℕ := Short.expand stream stride rawCell10061
noncomputable def rawCell10062 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3590)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8439 : ℕ := Short.expand stream stride rawCell10062
noncomputable def rawCell10063 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5606)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8440 : ℕ := Short.expand stream stride rawCell10063
noncomputable def rawCell10064 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5607)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8441 : ℕ := Short.expand stream stride rawCell10064
noncomputable def rawCell10065 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3591)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8442 : ℕ := Short.expand stream stride rawCell10065
noncomputable def rawCell10066 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8443 : ℕ := Short.expand stream stride rawCell10066
noncomputable def rawCell10067 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5609)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8444 : ℕ := Short.expand stream stride rawCell10067
noncomputable def rawCell10068 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8445 : ℕ := Short.expand stream stride rawCell10068
noncomputable def rawCell10069 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c6c01c444ae8429721fc54e86c5d2900baa0216b4022ea76050972d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8446 : ℕ := Short.expand stream stride rawCell10069
noncomputable def rawCell10070 : ℕ := by
  run_tac
    let w := short (thin 10 0x1aa001b59cae0982b30852ce6d45d46c0ba52016a57d56a80450cec0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8447 : ℕ := Short.expand stream stride rawCell10070
noncomputable def rawCell10071 : ℕ := by
  run_tac
    let w := short (thin 28 0x32e010e12015cb40e35400971b024c172d4188a507614f870970d672b62225d18b94767894b0af288260ab4214ad0fe29a5835626d45bd0d8af8d8152a402ce80859c7d0bb5661673f62d0afaa2d008a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8448 : ℕ := Short.expand stream stride rawCell10071
noncomputable def rawCell10072 : ℕ := by
  run_tac
    let w := short (thin 40 0x863020e12029cb40c35401771b0143e729d82e5928115d0932860c454a9fa5487f9520bf2b0560534bacac9821420ec2bd0e12bdace5b4444b0317286cf12b615e5c04c14884295a1fc574b06a34b50a39d514d36a2ca86c5b9c6549042ab65ef509480515010ab8fa142acc28e7ec5595f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8449 : ℕ := Short.expand stream stride rawCell10072
noncomputable def rawCell10073 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cb401c384ae6789730af2cd9baad2260ba5c416b1f42e959850cfd8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8450 : ℕ := Short.expand stream stride rawCell10073
noncomputable def rawCell10074 : ℕ := by
  run_tac
    let w := short (thin 35 0x65c00a3240e38480472d036d50059c6c068f9cb560b954a04528188aa85f9582eb28a6085083b0a9c384a96b39711112c4c5caa33c4a285795813051a10a5587f14b2c1a8ecdd560e32ad8215532f7aa88982e171058c6c0ae5201574042ae3e85e2b30a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8451 : ℕ := Short.expand stream stride rawCell10074
noncomputable def rawCell10075 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3598)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8452 : ℕ := Short.expand stream stride rawCell10075
noncomputable def rawCell10076 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8453 : ℕ := Short.expand stream stride rawCell10076
noncomputable def rawCell10077 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3599)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8454 : ℕ := Short.expand stream stride rawCell10077
noncomputable def rawCell10078 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5611)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8455 : ℕ := Short.expand stream stride rawCell10078
noncomputable def rawCell10079 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c240187614e6b39731112ce6b05d4bd8ba9fc16b1b02e948050d010a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8456 : ℕ := Short.expand stream stride rawCell10079
noncomputable def rawCell10080 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3600)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8457 : ℕ := Short.expand stream stride rawCell10080
noncomputable def rawCell10081 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8458 : ℕ := Short.expand stream stride rawCell10081
noncomputable def rawCell10082 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3603)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8459 : ℕ := Short.expand stream stride rawCell10082
noncomputable def rawCell10083 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5612)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8460 : ℕ := Short.expand stream stride rawCell10083
noncomputable def rawCell10084 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5613)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8461 : ℕ := Short.expand stream stride rawCell10084
noncomputable def rawCell10085 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5614)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8462 : ℕ := Short.expand stream stride rawCell10085
noncomputable def rawCell10086 : ℕ := by
  run_tac
    let w := short (thin 10 0x23240185f94e2eb2b260854dd1aad4b50ba9d516a71956810aa097bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8463 : ℕ := Short.expand stream stride rawCell10086
noncomputable def rawCell10087 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3607)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8464 : ℕ := Short.expand stream stride rawCell10087
noncomputable def rawCell10088 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3608)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8465 : ℕ := Short.expand stream stride rawCell10088
noncomputable def rawCell10089 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3609)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8466 : ℕ := Short.expand stream stride rawCell10089
noncomputable def rawCell10090 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3724)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8467 : ℕ := Short.expand stream stride rawCell10090
noncomputable def rawCell10091 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3610)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8468 : ℕ := Short.expand stream stride rawCell10091
noncomputable def rawCell10092 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3611)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8469 : ℕ := Short.expand stream stride rawCell10092
noncomputable def rawCell10093 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3612)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8470 : ℕ := Short.expand stream stride rawCell10093
noncomputable def rawCell10094 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3613)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8471 : ℕ := Short.expand stream stride rawCell10094
noncomputable def rawCell10095 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5615)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8472 : ℕ := Short.expand stream stride rawCell10095
noncomputable def rawCell10096 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5617)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8473 : ℕ := Short.expand stream stride rawCell10096
noncomputable def rawCell10097 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5619)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8474 : ℕ := Short.expand stream stride rawCell10097
noncomputable def rawCell10098 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3614)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8475 : ℕ := Short.expand stream stride rawCell10098
noncomputable def rawCell10099 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a0c01b61caea2397348f2cc63c5d2d98ba5b616b3fa2ea78c50cf98a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8476 : ℕ := Short.expand stream stride rawCell10099
noncomputable def rawCell10100 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cf801cc0cae27d2b34472cd5ec5d4f40ba5b316a61556a7f450cf18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8477 : ℕ := Short.expand stream stride rawCell10100
noncomputable def rawCell10101 : ℕ := by
  run_tac
    let w := short (thin 28 0x28e010cba01591c0e39f009683024e232d5fc0a54fecaf6e69713032b5b0e5d0091479a194ae0f2889f4ab511cada4795aad82e15ec5b8c78af9e8152b662cd6d859d0f8bb5e7166bcc2d0c2aa2cfe8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8478 : ℕ := Short.expand stream stride rawCell10101
noncomputable def rawCell10102 : ℕ := by
  run_tac
    let w := short (thin 40 0x94f020cba02991c0c39f0176830144c729dc46593c315d2aa286fe0549794a498a1526b7970d492b66a25cb77ca29fd97cdcd2be6065b361cb00122873432b5c1e5c13e948a2395b48f2f55b0532cd0a317614caf62c863c5bcca0a95ce176b4e2896cc512db0aba1f142bce28d79855985541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8479 : ℕ := Short.expand stream stride rawCell10102
noncomputable def rawCell10103 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e6801c4bcae7079720fa54e69c5d0cb0ba9a616abce2e97985091cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8480 : ℕ := Short.expand stream stride rawCell10103
noncomputable def rawCell10104 : ℕ := by
  run_tac
    let w := short (thin 10 0x191c01b734ae9a1972e0f2cd7585d2de0ba19616b43e2e979c50af30a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8481 : ℕ := Short.expand stream stride rawCell10104
noncomputable def rawCell10105 : ℕ := by
  run_tac
    let w := short (thin 28 0x3bd0110280163c40e32380979a02530b2d4d65054da94f9962b0dcd2b625e5d0ef20701228a31250a6865b383cad07d29b2742e17585bcd38af5bc15232c2ce6985998cd5ba5e16657355287c52af38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8482 : ℕ := Short.expand stream stride rawCell10105
noncomputable def rawCell10106 : ℕ := by
  run_tac
    let w := short (thin 40 0x9e002102802a3c40c32381779a01477529e616592df15d0624066b2849fc0a482e2127ea970070535a925cc134a29b52bd32c53db9a5b44bcb01de406024534624ac4d0ca870795a0fa5764e8530a40a350514cbac2ca69c5babd8a918f177286288658514d30ab319a834bc28cae6a5d0f8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8483 : ℕ := Short.expand stream stride rawCell10106
noncomputable def rawCell10107 : ℕ := by
  run_tac
    let w := short (thin 10 0x23c401ccb14e0122b231254d1e6ad08055a10caaa63356a9785095cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8484 : ℕ := Short.expand stream stride rawCell10107
noncomputable def rawCell10108 : ℕ := by
  run_tac
    let w := short (thin 35 0x77a009e280e40a0048f1036c8e059e68069dd4b5985954b7c528d650abf54b86a494b04d28a6d4a9ccb1496e697112f2c47790a009142189299343299c1e5583e94b93a14e8f35615ec5d8c78b3943168201560432a8ade0ae19615734c2acc66ae52f0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8485 : ℕ := Short.expand stream stride rawCell10108
noncomputable def rawCell10109 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5630)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8486 : ℕ := Short.expand stream stride rawCell10109
noncomputable def rawCell10110 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5631)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8487 : ℕ := Short.expand stream stride rawCell10110
noncomputable def rawCell10111 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5632)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8488 : ℕ := Short.expand stream stride rawCell10111
noncomputable def rawCell10112 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5633)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8489 : ℕ := Short.expand stream stride rawCell10112
noncomputable def rawCell10113 : ℕ := by
  run_tac
    let w := short (thin 10 0x1df40182c94e6c397213654d4145d2c90ba24daaab662e96d85091e541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8490 : ℕ := Short.expand stream stride rawCell10113
noncomputable def rawCell10114 : ℕ := by
  run_tac
    let w := short (thin 10 0x197401cfecae981972d872cc5205d4fa0ba59216b3d02e96cc50adb0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8491 : ℕ := Short.expand stream stride rawCell10114
noncomputable def rawCell10115 : ℕ := by
  run_tac
    let w := short (thin 28 0x3b60111a20160500e32e80977d024a012d4189050faa0f9b52b13fb2b4164ad4cb1476e694b12f28a6065b361cad09b29a4175605205ba828af9f4152b242cc936a9ade0bb19616734c2d27a052ad98a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8492 : ℕ := Short.expand stream stride rawCell10115
noncomputable def rawCell10116 : ℕ := by
  run_tac
    let w := short (thin 40 0x9e20211a202a0500c32e81777d0142a929d4025956415d3544060c4848aa8a4aec1520a92b0fd52b5ade5cc1a4a21f543d36a53e7f65b02c950996286dcd2b625e5c4c0ca86c395a13657482ea34c00a393e14c2902c94145bacd0a917617715028964851126d4b5bc14232c28e69855cf40a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8493 : ℕ := Short.expand stream stride rawCell10116
noncomputable def rawCell10117 : ℕ := by
  run_tac
    let w := short (thin 10 0x205001cda94e6e697312f2cc406ad086d5a11faaab782e865850cd30a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8494 : ℕ := Short.expand stream stride rawCell10117
noncomputable def rawCell10118 : ℕ := by
  run_tac
    let w := short (thin 35 0x76c009d8c0e468804814036cba059df4068aa4b55009555905281890a8549586b794b0692887d509cda9499fd9700b2546658aa3734a2897959303299b0e5584d94b20ba8e2035616685d8bb0b38a816821b56047ea8cfa0ae59215649b52d6f05e0cb0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8495 : ℕ := Short.expand stream stride rawCell10118
noncomputable def rawCell10119 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5640)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8496 : ℕ := Short.expand stream stride rawCell10119
noncomputable def rawCell10120 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5641)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8497 : ℕ := Short.expand stream stride rawCell10120
noncomputable def rawCell10121 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5642)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8498 : ℕ := Short.expand stream stride rawCell10121
noncomputable def rawCell10122 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5643)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8499 : ℕ := Short.expand stream stride rawCell10122
noncomputable def rawCell10123 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5644)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8500 : ℕ := Short.expand stream stride rawCell10123
noncomputable def rawCell10124 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5645)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8501 : ℕ := Short.expand stream stride rawCell10124
noncomputable def rawCell10125 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5646)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8502 : ℕ := Short.expand stream stride rawCell10125
noncomputable def rawCell10126 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5647)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8503 : ℕ := Short.expand stream stride rawCell10126
noncomputable def rawCell10127 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5648)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8504 : ℕ := Short.expand stream stride rawCell10127
noncomputable def rawCell10128 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5649)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8505 : ℕ := Short.expand stream stride rawCell10128
noncomputable def rawCell10129 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5650)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8506 : ℕ := Short.expand stream stride rawCell10129
noncomputable def rawCell10130 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5651)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8507 : ℕ := Short.expand stream stride rawCell10130
noncomputable def rawCell10131 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5652)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8508 : ℕ := Short.expand stream stride rawCell10131
noncomputable def rawCell10132 : ℕ := by
  run_tac
    let w := short (thin 10 0x1df001c1a4ae6ef97201654e3305d0bb0ba8a816ab9c2e969c508f9541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8509 : ℕ := Short.expand stream stride rawCell10132
noncomputable def rawCell10133 : ℕ := by
  run_tac
    let w := short (thin 10 0x199001b5bcae9a8972ddf2cd6bc5d2cd0ba17616b3282e973850ad38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8510 : ℕ := Short.expand stream stride rawCell10133
noncomputable def rawCell10134 : ℕ := by
  run_tac
    let w := short (thin 28 0x3b3010ec6015e280e33200977c0251312d56f8a505494f7ea970d6f2b60d25d01c1476a494b04d28a6a25b377cad00b29a38b5616bc5bc660af59a1522ec2ce2a059abd8bb18f1672862d265052ae70a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8511 : ℕ := Short.expand stream stride rawCell10134
noncomputable def rawCell10135 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e2801bf54ae6a497304d2ccafead0a40ba50516aaf62e863c50ca18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8512 : ℕ := Short.expand stream stride rawCell10135
noncomputable def rawCell10136 : ℕ := by
  run_tac
    let w := short (thin 35 0x76600a18c0e3b180478a036cc8059df0069d2cb58989545ba8296f8aa849958a7e94a1fe5082a4a9bf54a96b79710692c40e0aa3524a2826959351299bbe5580594b1c5a8e57f560836adcc40b31f3aa82902e141458acd0ae1761571502ad5ec5e0c78a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8513 : ℕ := Short.expand stream stride rawCell10136
noncomputable def rawCell10137 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5658)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8514 : ℕ := Short.expand stream stride rawCell10137
noncomputable def rawCell10138 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5659)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8515 : ℕ := Short.expand stream stride rawCell10138
noncomputable def rawCell10139 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5660)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8516 : ℕ := Short.expand stream stride rawCell10139
noncomputable def rawCell10140 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5661)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8517 : ℕ := Short.expand stream stride rawCell10140
noncomputable def rawCell10141 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d8c0185494e6b79730692ce4e85d4c00ba93e16ab342e85d850c540a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8518 : ℕ := Short.expand stream stride rawCell10141
noncomputable def rawCell10142 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5663)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8519 : ℕ := Short.expand stream stride rawCell10142
noncomputable def rawCell10143 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5664)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8520 : ℕ := Short.expand stream stride rawCell10143
noncomputable def rawCell10144 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5665)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8521 : ℕ := Short.expand stream stride rawCell10144
noncomputable def rawCell10145 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5666)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8522 : ℕ := Short.expand stream stride rawCell10145
noncomputable def rawCell10146 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5667)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8523 : ℕ := Short.expand stream stride rawCell10146
noncomputable def rawCell10147 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5668)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8524 : ℕ := Short.expand stream stride rawCell10147
noncomputable def rawCell10148 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5669)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8525 : ℕ := Short.expand stream stride rawCell10148
noncomputable def rawCell10149 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5670)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8526 : ℕ := Short.expand stream stride rawCell10149
noncomputable def rawCell10150 : ℕ := by
  run_tac
    let w := short (thin 10 0x218c0184994ea7e9721fe54ca92ad2b60ba8d916a41b56a620508f9d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8527 : ℕ := Short.expand stream stride rawCell10150
noncomputable def rawCell10151 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5672)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8528 : ℕ := Short.expand stream stride rawCell10151
noncomputable def rawCell10152 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5673)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8529 : ℕ := Short.expand stream stride rawCell10152
noncomputable def rawCell10153 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5674)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8530 : ℕ := Short.expand stream stride rawCell10153
noncomputable def rawCell10154 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5675)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8531 : ℕ := Short.expand stream stride rawCell10154
noncomputable def rawCell10155 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5676)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8532 : ℕ := Short.expand stream stride rawCell10155
noncomputable def rawCell10156 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8533 : ℕ := Short.expand stream stride rawCell10156
noncomputable def rawCell10157 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8534 : ℕ := Short.expand stream stride rawCell10157
noncomputable def rawCell10158 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5679)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8535 : ℕ := Short.expand stream stride rawCell10158
noncomputable def rawCell10159 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5680)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8536 : ℕ := Short.expand stream stride rawCell10159
noncomputable def rawCell10160 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5681)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8537 : ℕ := Short.expand stream stride rawCell10160
noncomputable def rawCell10161 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5682)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8538 : ℕ := Short.expand stream stride rawCell10161
noncomputable def rawCell10162 : ℕ := by
  run_tac
    let w := short (thin 10 0x279401aec14e3142b31e854ce0ead0b4d5a523aaaa4156953ea0c43d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8539 : ℕ := Short.expand stream stride rawCell10162
noncomputable def rawCell10163 : ℕ := by
  run_tac
    let w := short (thin 10 0x253c0195514e5e52b262854cde2ad28e55a169aab11b569482a0aa7d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8540 : ℕ := Short.expand stream stride rawCell10163
noncomputable def rawCell10164 : ℕ := by
  run_tac
    let w := short (thin 28 0x5a80113c40167800e4a78099e502446c856b11051aa20f062430554535760ad1aca077f028a0b8809794ab18a14d8f429b361560de2ab9c1d4f51ca922d354d48ea9b3c55b3beaa6cbf552236a2a90541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8541 : ℕ := Short.expand stream stride rawCell10164
noncomputable def rawCell10165 : ℕ := by
  run_tac
    let w := short (thin 40 0x1019613c402a7800c4a78179e5014ae051c8d9090106bdaa140758884805f548066b2ac82b0b7c535e18ac81420235443c0c483caa8ab2ec150359406fe05341710c2f294831429b1e85766c2a31b0543367a8c6f1548e0eabb05d493bfab6c5f5085a6a1291d4b678a8277d50d97ea5c46d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8542 : ℕ := Short.expand stream stride rawCell10165
noncomputable def rawCell10166 : ℕ := by
  run_tac
    let w := short (thin 10 0x27800183120e7f02b20b884d8d6ad1d3d5a391aaacf1568efaa0b2fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8543 : ℕ := Short.expand stream stride rawCell10166
noncomputable def rawCell10167 : ℕ := by
  run_tac
    let w := short (thin 35 0xb5000a7480e4f10049e003729e05a79406ab8155236414041aaab110ad6415878628a050808d51098312092aa2b0bb0544d650a3f814205c418bca518c50a5c7a14b9b0a8ec6b56182ead9dfd5362faa874f560e46a8a8e54e169a96a4752d9e2ae1df541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8544 : ℕ := Short.expand stream stride rawCell10167
noncomputable def rawCell10168 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5689)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8545 : ℕ := Short.expand stream stride rawCell10168
noncomputable def rawCell10169 : ℕ := by
  run_tac
    let w := short (thin 10 0x2550019c114e3b42b2ea454ca52ad03055a704aaa817568fe6a0d23d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8546 : ℕ := Short.expand stream stride rawCell10169
noncomputable def rawCell10170 : ℕ := by
  run_tac
    let w := short (thin 10 0x214c0184a94e3de2b276854da9c5d018d5a060aaa87156902ea09fcd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8547 : ℕ := Short.expand stream stride rawCell10170
noncomputable def rawCell10171 : ℕ := by
  run_tac
    let w := short (thin 10 0x24a0019bc14e6d42b27bc54c092ad1e855a031aaafb15690e2a0a05d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8548 : ℕ := Short.expand stream stride rawCell10171
noncomputable def rawCell10172 : ℕ := by
  run_tac
    let w := short (thin 28 0x3d501104e0160c40e49400985302442a555c80a51c814f0732b06f0534254ad2221473ba28a18a509b50ab1ef14d3b429a027560092abb538af3d0a9206354c182a99fa55b071aa612b551f62a2a1c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8549 : ℕ := Short.expand stream stride rawCell10172
noncomputable def rawCell10173 : ℕ := by
  run_tac
    let w := short (thin 40 0x8d702104e02a0c40c494017853014c4729c854a938f95d203286e405493f0a490c15203d2b0094534d88ac8471423902bc0e653cde0ab04a950444286774534314ac36a1483de29a76857404ea3013d436a314c049549a9c5b9d9549018ab601f5080c6a103054b3f4a820e350c256a5bec541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8550 : ℕ := Short.expand stream stride rawCell10173
noncomputable def rawCell10174 : ℕ := by
  run_tac
    let w := short (thin 10 0x21b00182394e0c52b27a454cb16ad3a48ba2e8aaa0e3568256a0b87d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8551 : ℕ := Short.expand stream stride rawCell10174
noncomputable def rawCell10175 : ℕ := by
  run_tac
    let w := short (thin 10 0x20c40183994e3ba2b218a54c146ad030d5a74916a7e95681c6a084ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8552 : ℕ := Short.expand stream stride rawCell10175
noncomputable def rawCell10176 : ℕ := by
  run_tac
    let w := short (thin 28 0x4a20111ba0167100e41880986c024b5055482905124a0f2354300e653411cad303a0744428a930508ee8ab06294d3d229a535560146ab962d4f061a92e922ccba2a9bacd5b3a0aa6e33550fd2a2838d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8553 : ℕ := Short.expand stream stride rawCell10176
noncomputable def rawCell10177 : ℕ := by
  run_tac
    let w := short (thin 40 0x9800211ba02a7100c41881786c01521d29d6a0a920295d97e286414849c80a4cc495201f2b06b0534128ac82494224943c46a83c1ccab023950607406888535260ac1dd1480c529a7a4574a6aa33510a399214c0a3548b16ab8125496a7176529509d245117454b759a8274150dc66a59fa541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8554 : ℕ := Short.expand stream stride rawCell10177
noncomputable def rawCell10178 : ℕ := by
  run_tac
    let w := short (thin 10 0x27100191aa0e4442b293054e20ead29855a519aaaeb3568e82a0b8cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8555 : ℕ := Short.expand stream stride rawCell10178
noncomputable def rawCell10179 : ℕ := by
  run_tac
    let w := short (thin 35 0x94400a1340e46e8049c403706205a1b006c874b55a829480a5288290a80f95804a28a0925089250991aa090732b008e54581d0a222142498298774518314a59e914b29aa8f107560092adb538b3294aa8a61561466a8830d4e7491565d152dd66ae1d0541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8556 : ℕ := Short.expand stream stride rawCell10179
noncomputable def rawCell10180 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8557 : ℕ := Short.expand stream stride rawCell10180
noncomputable def rawCell10181 : ℕ := by
  run_tac
    let w := short (thin 10 0x2150019b594e0952b270454e6485d02655a6bbaaa063568182a0b82541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8558 : ℕ := Short.expand stream stride rawCell10181
noncomputable def rawCell10182 : ℕ := by
  run_tac
    let w := short (thin 10 0x209c019c814e3782b212a54da885d1f9d5a04caaa7a15680c6a0830541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8559 : ℕ := Short.expand stream stride rawCell10182
noncomputable def rawCell10183 : ℕ := by
  run_tac
    let w := short (thin 28 0x4a601133a0163740e41380985402542f2d65f8a529020f249430720534dacad11aa0707328a08e508de0ab04a94d38229ad61561a885bcc90af3f3a9209954daeea9830d5b7491665d1550f42a2818d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8560 : ℕ := Short.expand stream stride rawCell10183
noncomputable def rawCell10184 : ℕ := by
  run_tac
    let w := short (thin 40 0x97e02133a02a3740c41381785401481329e85e5949595d1cf4072fc54880ca4a1a9523d02b003e5340f4ac82714252043c49283ce40ab1b59502354060e653411cac1bc14809529a704575ac2a3166d432b0a8cd442ca6485b813d496a317655b508132a135dd4b061a82e9228cba2a59e8541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8561 : ℕ := Short.expand stream stride rawCell10184
noncomputable def rawCell10185 : ℕ := by
  run_tac
    let w := short (thin 10 0x237401924a0e0732b208e54d27ead281d5a524aaa0c3569d2450974541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8562 : ℕ := Short.expand stream stride rawCell10185
noncomputable def rawCell10186 : ℕ := by
  run_tac
    let w := short (thin 35 0x94c00a1000e4ce8048dd03704e05a15006a04cb5a1795525652a5f8aa9e815803d28a09c50948109924a093902b06d65448d50a0399420472986f0518254a59c114b6b0a8e93f56009eadb518b32adaa8a07561492a89f9d4e04ca96d7752c186ae3a48a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8563 : ℕ := Short.expand stream stride rawCell10186
noncomputable def rawCell10187 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5708)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8564 : ℕ := Short.expand stream stride rawCell10187
noncomputable def rawCell10188 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5709)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8565 : ℕ := Short.expand stream stride rawCell10188
noncomputable def rawCell10189 : ℕ := by
  run_tac
    let w := short (thin 10 0x267401a9020e3902b26d654d2b2ad434d5a86caaa7e7568132a0b5dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8566 : ℕ := Short.expand stream stride rawCell10189
noncomputable def rawCell10190 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5711)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8567 : ℕ := Short.expand stream stride rawCell10190
noncomputable def rawCell10191 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5712)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8568 : ℕ := Short.expand stream stride rawCell10191
noncomputable def rawCell10192 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5713)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8569 : ℕ := Short.expand stream stride rawCell10192
noncomputable def rawCell10193 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5714)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8570 : ℕ := Short.expand stream stride rawCell10193
noncomputable def rawCell10194 : ℕ := by
  run_tac
    let w := short (thin 10 0x20ac0181e94e3622b211c54c082ad013d5a6a316a765568062a0807d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8571 : ℕ := Short.expand stream stride rawCell10194
noncomputable def rawCell10195 : ℕ := by
  run_tac
    let w := short (thin 28 0x4a30110800161340e415809858024722555014a51e814f01f2b007a534138ad1ac14704a28a092508d88ab04714d37929ac8f560082ab945d4f027a92d462ccab6a981255b6a7166529550ecaa280c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8572 : ℕ := Short.expand stream stride rawCell10195
noncomputable def rawCell10196 : ℕ := by
  run_tac
    let w := short (thin 40 0x99502108002a1340c415817858014f4f29ce44a90ec21d92b28680a549c7ca4ccb95238d2b0644534fc8aca1e1423d02bc03e53c0f4ab027150358286094534124ac1b114808e29a6f257591ea3009d432dea8c041548a2eabb5ad492e6ab6cfd509a8c51156d4b024a82d4e28ca52a59d9541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8573 : ℕ := Short.expand stream stride rawCell10196
noncomputable def rawCell10197 : ℕ := by
  run_tac
    let w := short (thin 10 0x21340180f94e04a2b209254dc56ad3510ba99216a049569a9c5094a541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8574 : ℕ := Short.expand stream stride rawCell10197
noncomputable def rawCell10198 : ℕ := by
  run_tac
    let w := short (thin 35 0x94600a4f00e42000484d03705605a16006bd3cb53912943b0829014aa9c69583f228a878508f40a980f94903d2b009c544d60aa0251420492986c4518238a59bc94b647a8ee2b561ad6ad97355367eaa8d442e264858813d4e6a315655b52c092ae3538a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8575 : ℕ := Short.expand stream stride rawCell10198
private noncomputable def wireM82R28S0 : ℕ × ℕ := ⟨(t3281 + ((t4782 + ((t4783 + ((t3283 + ((t3284 + ((t3285 + ((t4784 + ((t4785 + ((t3286 + ((t4786 + ((t4787 + ((t4788 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8433 + ((t8434 + ((t8435 + ((t8437 + ((t8438 + ((t8439 + ((t8440 + ((t8441 + ((t8442 + ((t8443 + ((t8444 + ((t8445 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM82R28S0 : Bundle.Follows s 35184372088832 wireM82R28S0.1 wireM82R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM82R28S1 : ℕ × ℕ := ⟨(t3293 + ((t3415 + ((t3294 + ((t4789 + ((t3295 + ((t3296 + ((t3298 + ((t4790 + ((t4791 + ((t4792 + ((t3302 + ((t3303 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8452 + ((t8453 + ((t8454 + ((t8455 + ((t8457 + ((t8458 + ((t8459 + ((t8460 + ((t8461 + ((t8462 + ((t8464 + ((t8465 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM82R28S1 : Bundle.Follows s 35184372088832 wireM82R28S1.1 wireM82R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM82R28S2 : ℕ × ℕ := ⟨(t3304 + ((t3417 + ((t3305 + ((t3306 + ((t3307 + ((t3308 + ((v822 + ((v823 + ((t4795 + ((t3309 + ((t4806 + ((t4807 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8466 + ((t8467 + ((t8468 + ((t8469 + ((t8470 + ((t8471 + ((t8472 + ((t8473 + ((t8474 + ((t8475 + ((t8486 + ((t8487 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM82R28S2 : Bundle.Follows s 35184372088832 wireM82R28S2.1 wireM82R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM82R28S3 : ℕ × ℕ := ⟨(t4808 + ((t4809 + ((t4816 + ((t4817 + ((t4818 + ((t4819 + ((t4820 + ((t4821 + ((t4822 + ((t4823 + ((t4824 + ((t4825 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8488 + ((t8489 + ((t8496 + ((t8497 + ((t8498 + ((t8499 + ((t8500 + ((t8501 + ((t8502 + ((t8503 + ((t8504 + ((t8505 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM82R28S3 : Bundle.Follows s 35184372088832 wireM82R28S3.1 wireM82R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM82R28S4 : ℕ × ℕ := ⟨(t4826 + ((t4827 + ((t4828 + ((t4834 + ((t4835 + ((t4836 + ((t4837 + ((t4839 + ((t4840 + ((t4841 + ((t4842 + ((t4843 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8506 + ((t8507 + ((t8508 + ((t8514 + ((t8515 + ((t8516 + ((t8517 + ((t8519 + ((t8520 + ((t8521 + ((t8522 + ((t8523 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM82R28S4 : Bundle.Follows s 35184372088832 wireM82R28S4.1 wireM82R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM82R28S5 : ℕ × ℕ := ⟨(t4844 + ((t4845 + ((t4846 + ((t4848 + ((t4849 + ((t4850 + ((t4851 + ((t4852 + ((t4853 + ((t4854 + ((t4855 + ((t4856 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8524 + ((t8525 + ((t8526 + ((t8528 + ((t8529 + ((t8530 + ((t8531 + ((t8532 + ((t8533 + ((t8534 + ((t8535 + ((t8536 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM82R28S5 : Bundle.Follows s 35184372088832 wireM82R28S5.1 wireM82R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM82R28S6 : ℕ × ℕ := ⟨(t4857 + ((t4858 + ((t4865 + ((t4877 + ((t4884 + ((t4885 + ((t4887 + ((t4888 + ((t4889 + ((t4890 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8537 + ((t8538 + ((t8545 + ((t8557 + ((t8564 + ((t8565 + ((t8567 + ((t8568 + ((t8569 + ((t8570 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM82R28S6 : Bundle.Follows s 35184372088832 wireM82R28S6.1 wireM82R28S6.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

lemma q8432 : Good s t8432 := Quick.move hs ready readyGate18 t8432 q5763 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8433 : Good s t8433 := Bundle.recover ready fiveMask_ok wiredM82R28S0 0 (by decide) t8433 q3281 (by decide +kernel) (by decide +kernel)
lemma q8434 : Good s t8434 := Bundle.recover ready fiveMask_ok wiredM82R28S0 5 (by decide) t8434 q4782 (by decide +kernel) (by decide +kernel)
lemma q8435 : Good s t8435 := Bundle.recover ready fiveMask_ok wiredM82R28S0 10 (by decide) t8435 q4783 (by decide +kernel) (by decide +kernel)
lemma q8436 : Good s t8436 := shift hs t8436 70369819033600 0x72c0074e500030019af0057d7000e0012a000583a001900134c00585e00130059030031a5001a005936003202001a00591800320400150054e2003333001a00505d0032ea00010055760033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8437 : Good s t8437 := Bundle.recover ready fiveMask_ok wiredM82R28S0 15 (by decide) t8437 q3283 (by decide +kernel) (by decide +kernel)
lemma q8438 : Good s t8438 := Bundle.recover ready fiveMask_ok wiredM82R28S0 20 (by decide) t8438 q3284 (by decide +kernel) (by decide +kernel)
lemma q8439 : Good s t8439 := Bundle.recover ready fiveMask_ok wiredM82R28S0 25 (by decide) t8439 q3285 (by decide +kernel) (by decide +kernel)
lemma q8440 : Good s t8440 := Bundle.recover ready fiveMask_ok wiredM82R28S0 30 (by decide) t8440 q4784 (by decide +kernel) (by decide +kernel)
lemma q8441 : Good s t8441 := Bundle.recover ready fiveMask_ok wiredM82R28S0 35 (by decide) t8441 q4785 (by decide +kernel) (by decide +kernel)
lemma q8442 : Good s t8442 := Bundle.recover ready fiveMask_ok wiredM82R28S0 40 (by decide) t8442 q3286 (by decide +kernel) (by decide +kernel)
lemma q8443 : Good s t8443 := Bundle.recover ready fiveMask_ok wiredM82R28S0 45 (by decide) t8443 q4786 (by decide +kernel) (by decide +kernel)
lemma q8444 : Good s t8444 := Bundle.recover ready fiveMask_ok wiredM82R28S0 50 (by decide) t8444 q4787 (by decide +kernel) (by decide +kernel)
lemma q8445 : Good s t8445 := Bundle.recover ready fiveMask_ok wiredM82R28S0 55 (by decide) t8445 q4788 (by decide +kernel) (by decide +kernel)
lemma q8446 : Good s t8446 := shift hs t8446 70369820016641 0x71b0074e500030013540057d7000e00130e00583a001900169500585e00130055aa0031a5001a0050af003202001a0055910032040015005590003333001a0055670032ea00010059400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8447 : Good s t8447 := shift hs t8447 70369820016672 0x6a80074e5000300117f0057d7000e00162f00583a001900130e00585e00130055440031a5001a005467003202001a0050af0032040015005919003333001a0055900032ea00010055670033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8448 : Good s t8448 := shift hs t8448 70369820016640 0x32e0074e500080007090057d7000500072d0057fa001c0006a800583a000900071b00585e00120010d700323f00150015f9003192000a001683003290000f00133c0031f4001800117f003202000d001354003204001a0018ae0032a9000700114400321e0005001323003248000200162f003333001600130e0032ea000d0016950033b6000d00591c0016ab00180055440012d800170055aa00130d000f0054670017b800090050af0013d100130055910017f600130054890017f4001b0050f50013bb001300558a001826001400591900235e0005005590001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8449 : Good s t8449 := shift hs t8449 70369820016640 0x86300587b00100007090057d7000a00072d0057fa00180006a800583a001700071b00585e000a000cbf00349f00070010d700323f0012001a990031ac001d00162a0031a800030015f9003192001200154a0031cd00090016960031ba00120016560031a600180018470031a5000d0018820031db001900189b0031f90002001683003290001e00133c0031f4000f00117f003202001600135400320400100018ae0032a9000300114400321e000d001323003248001800162f003333000800130e0032ea000d0016950033b6001d00591c0016ab00060054f900127c00030055640012fc00060055440012d800120055aa00130d00170059e7001a5b000900569d0015e2001b005952001a8900020050af0013d100020055910017f6000b0054890017f400010050f50013bb000300558a001826000b00591900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8450 : Good s t8450 := shift hs t8450 70369820017664 0x72d0074e5000300133c0057d7000e00114400583a001900132300585e0013005cc90031a5001a004fdb003202001a0051530032040015005489003333001a0050f50032ea000100558a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8451 : Good s t8451 := shift hs t8451 70369820016640 0x32e0074e500020008c90057e4001c0007090057d7000400072d0057fa001b0006a800583a001600071b00585e000d000cbf00349f00150010d700323f000a001a990031ac000a0015f900319200150016560031a600180018820031db000500189b0031f90002001683003290001300133c0031f4000900117f003202001800135400320400110018ae0032a9001400114400321e0002001323003248000c00162f003333000600130e0032ea000b0016950033b6000b00591c0016ab0007005cc90016fc00180059e7001a5b001b00569d0015e20013005952001a890014004fdb00139a001800515300139700110054670017b8000e0050af0013d1000b0055910017f6000b0054890017f4001c0050f50013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8452 : Good s t8452 := Bundle.recover ready fiveMask_ok wiredM82R28S1 0 (by decide) t8452 q3293 (by decide +kernel) (by decide +kernel)
lemma q8453 : Good s t8453 := Bundle.recover ready fiveMask_ok wiredM82R28S1 5 (by decide) t8453 q3415 (by decide +kernel) (by decide +kernel)
lemma q8454 : Good s t8454 := Bundle.recover ready fiveMask_ok wiredM82R28S1 10 (by decide) t8454 q3294 (by decide +kernel) (by decide +kernel)
lemma q8455 : Good s t8455 := Bundle.recover ready fiveMask_ok wiredM82R28S1 15 (by decide) t8455 q4789 (by decide +kernel) (by decide +kernel)
lemma q8456 : Good s t8456 := shift hs t8456 70369820049408 0x7090074e500030016830057d7000e00117f00583a001900135400585e001300553b0031a5001a00550a003202001a00558b0032040015005467003333001a0050af0032ea00010055910033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8457 : Good s t8457 := Bundle.recover ready fiveMask_ok wiredM82R28S1 20 (by decide) t8457 q3295 (by decide +kernel) (by decide +kernel)
lemma q8458 : Good s t8458 := Bundle.recover ready fiveMask_ok wiredM82R28S1 25 (by decide) t8458 q3296 (by decide +kernel) (by decide +kernel)
lemma q8459 : Good s t8459 := Bundle.recover ready fiveMask_ok wiredM82R28S1 30 (by decide) t8459 q3298 (by decide +kernel) (by decide +kernel)
lemma q8460 : Good s t8460 := Bundle.recover ready fiveMask_ok wiredM82R28S1 35 (by decide) t8460 q4790 (by decide +kernel) (by decide +kernel)
lemma q8461 : Good s t8461 := Bundle.recover ready fiveMask_ok wiredM82R28S1 40 (by decide) t8461 q4791 (by decide +kernel) (by decide +kernel)
lemma q8462 : Good s t8462 := Bundle.recover ready fiveMask_ok wiredM82R28S1 45 (by decide) t8462 q4792 (by decide +kernel) (by decide +kernel)
lemma q8463 : Good s t8463 := shift hs t8463 70369821065216 0x8c90074e500030016560057d7000e00188200583a001900189b00585e0013005da10031a5001a0054f9003202001a00556400320400150059e7003333001a00569d0032ea00010059520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8464 : Good s t8464 := Bundle.recover ready fiveMask_ok wiredM82R28S1 50 (by decide) t8464 q3302 (by decide +kernel) (by decide +kernel)
lemma q8465 : Good s t8465 := Bundle.recover ready fiveMask_ok wiredM82R28S1 55 (by decide) t8465 q3303 (by decide +kernel) (by decide +kernel)
lemma q8466 : Good s t8466 := Bundle.recover ready fiveMask_ok wiredM82R28S2 0 (by decide) t8466 q3304 (by decide +kernel) (by decide +kernel)
lemma q8467 : Good s t8467 := Bundle.recover ready fiveMask_ok wiredM82R28S2 5 (by decide) t8467 q3417 (by decide +kernel) (by decide +kernel)
lemma q8468 : Good s t8468 := Bundle.recover ready fiveMask_ok wiredM82R28S2 10 (by decide) t8468 q3305 (by decide +kernel) (by decide +kernel)
lemma q8469 : Good s t8469 := Bundle.recover ready fiveMask_ok wiredM82R28S2 15 (by decide) t8469 q3306 (by decide +kernel) (by decide +kernel)
lemma q8470 : Good s t8470 := Bundle.recover ready fiveMask_ok wiredM82R28S2 20 (by decide) t8470 q3307 (by decide +kernel) (by decide +kernel)
lemma q8471 : Good s t8471 := Bundle.recover ready fiveMask_ok wiredM82R28S2 25 (by decide) t8471 q3308 (by decide +kernel) (by decide +kernel)
lemma q8472 : Good s t8472 := Bundle.recover ready fiveMask_ok wiredM82R28S2 30 (by decide) t8472 p822 (by decide +kernel) (by decide +kernel)
lemma q8473 : Good s t8473 := Bundle.recover ready fiveMask_ok wiredM82R28S2 35 (by decide) t8473 p823 (by decide +kernel) (by decide +kernel)
lemma q8474 : Good s t8474 := Bundle.recover ready fiveMask_ok wiredM82R28S2 40 (by decide) t8474 q4795 (by decide +kernel) (by decide +kernel)
lemma q8475 : Good s t8475 := Bundle.recover ready fiveMask_ok wiredM82R28S2 45 (by decide) t8475 q3309 (by decide +kernel) (by decide +kernel)
lemma q8476 : Good s t8476 := shift hs t8476 70369851473953 0x6830074e5000300118f0057d7000e0014ef00583a001900151300585e0013004d1e0031a5001a005142003202001a005145003204001500558c003333001a0055720032ea00010055820033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8477 : Good s t8477 := shift hs t8477 70369851473984 0x73e0074e5000300144d0057d7000e00181400583a00190014ef00585e001300510a0031a5001a005577003202001a0051420032040015005965003333001a00558c0032ea00010055720033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8478 : Good s t8478 := shift hs t8478 70369851473952 0x28e0074e5000800065d0057d700050006470057fa001c00073e00583a000900068300585e00120011dd00323f0015001d87003192000a0014c9003290000f0011b20031f4001800144d003202000d00118f003204001a0015a90032a9000700146d00321e00050011d3003248000200181400333300160014ef0032ea000d0015130033b6000d0050fb0016ab001800510a0012d80017004d1e00130d000f0055770017b800090051420013d100130051450017f600130055ae0017f4001b0051760013bb0013005175001826001400596500235e000500558c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8479 : Good s t8479 := shift hs t8479 70369851473952 0x94f00587b001000065d0057d7000a0006470057fa001800073e00583a001700068300585e000a000d2f00349f00070011dd00323f0012001d1d0031ac001d0018410031a80003001d870031920012001b7c0031cd00090018ab0031ba00120011830031a600180011700031a5000d0014740031db00190011bb0031f900020014c9003290001e0011b20031f4000f00144d003202001600118f00320400100015a90032a9000300146d00321e000d0011d3003248001800181400333300080014ef0032ea000d0015130033b6001d0050fb0016ab000600512900127c0003004d050012fc000600510a0012d80012004d1e00130d0017005523001a5b000900515d0015e2001b005136001a8900020051420013d100020051450017f6000b0055ae0017f400010051760013bb0003005175001826000b00596500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8480 : Good s t8480 := shift hs t8480 70369851474945 0x79a0074e500030013630057d7000e0011d300583a001900161400585e00130055360031a5001a004d25003202001a0055350032040015005176003333001a0051750032ea00010058940033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8481 : Good s t8481 := shift hs t8481 70369851474976 0x6470074e500030011b20057d7000e00146d00583a00190011d300585e00130051650031a5001a00514b003202001a004d2500320400150055ae003333001a0051760032ea00010051750033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8482 : Good s t8482 := shift hs t8482 70369851474944 0x3bd0074e500080008140057d700050008f10057fa001c00064700583a000900079a00585e001200145100323f00150023bb003192000a001f4c003290000f001f2d0031f400180011b2003202000d001363003204001a0022400032a900070015a900321e0005001720003248000200146d00333300160011d30032ea000d0016140033b6000d0054c90016ab00180051650012d8001700553600130d000f00514b0017b80009004d250013d100130055350017f600130059740017f4001b0055ed0013bb001300591400182600140055ae00235e0005005176001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8483 : Good s t8483 := shift hs t8483 70369851474944 0x9e000587b00100008140057d7000a0008f10057fa001800064700583a001700079a00585e000a000e8600349f000700145100323f0012001b550031ac001d0020c40031a800030023bb0031920012001d870031cd00090020be0031ba00120012b60031a600180015cf0031a5000d0011700031db00190012f20031f90002001f4c003290001e001f2d0031f4000f0011b2003202001600136300320400100022400032a900030015a900321e000d001720003248001800146d00333300080011d30032ea000d0016140033b6001d0054c90016ab0006004cd700127c00030050940012fc00060051650012d8001200553600130d001700510a001a5b0009004d1e0015e2001b0054d2001a890002004d250013d100020055350017f6000b0059740017f400010055ed0013bb0003005914001826000b0055ae00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8484 : Good s t8484 := shift hs t8484 70369851475968 0x8f10074e50003001f2d0057d7000e0015a900583a001900172000585e0013005ad40031a5001a00575b003202001a0057670032040015005974003333001a0055ed0032ea00010059140033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8485 : Good s t8485 := shift hs t8485 70369851474944 0x3bd0074e5000200078a0057e4001c0008140057d700040008f10057fa001b00064700583a001600079a00585e000d000e8600349f001500145100323f000a001b550031ac000a0023bb00319200150012b60031a600180011700031db00050012f20031f90002001f4c0032900013001f2d0031f400090011b2003202001800136300320400110022400032a900140015a900321e0002001720003248000c00146d00333300060011d30032ea000b0016140033b6000b0054c90016ab0007005ad40016fc001800510a001a5b001b004d1e0015e200130054d2001a89001400575b00139a0018005767001397001100514b0017b8000e004d250013d1000b0055350017f6000b0059740017f4001c0055ed0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8486 : Good s t8486 := Bundle.recover ready fiveMask_ok wiredM82R28S2 50 (by decide) t8486 q4806 (by decide +kernel) (by decide +kernel)
lemma q8487 : Good s t8487 := Bundle.recover ready fiveMask_ok wiredM82R28S2 55 (by decide) t8487 q4807 (by decide +kernel) (by decide +kernel)
lemma q8488 : Good s t8488 := Bundle.recover ready fiveMask_ok wiredM82R28S3 0 (by decide) t8488 q4808 (by decide +kernel) (by decide +kernel)
noncomputable def cells157 : List ℕ := [rawCell10048, rawCell10049, rawCell10050, rawCell10051, rawCell10052, rawCell10053, rawCell10054, rawCell10055, rawCell10056, rawCell10057, rawCell10058, rawCell10059, rawCell10060, rawCell10061, rawCell10062, rawCell10063, rawCell10064, rawCell10065, rawCell10066, rawCell10067, rawCell10068, rawCell10069, rawCell10070, rawCell10071, rawCell10072, rawCell10073, rawCell10074, rawCell10075, rawCell10076, rawCell10077, rawCell10078, rawCell10079, rawCell10080, rawCell10081, rawCell10082, rawCell10083, rawCell10084, rawCell10085, rawCell10086, rawCell10087, rawCell10088, rawCell10089, rawCell10090, rawCell10091, rawCell10092, rawCell10093, rawCell10094, rawCell10095, rawCell10096, rawCell10097, rawCell10098, rawCell10099, rawCell10100, rawCell10101, rawCell10102, rawCell10103, rawCell10104, rawCell10105, rawCell10106, rawCell10107, rawCell10108, rawCell10109, rawCell10110, rawCell10111]
noncomputable def group157 : Short.Bucket s stream stride := ⟨cells157,by decide +kernel,directPush (x:=rawCell10048) (by decide +kernel) q8425 (directPush (x:=rawCell10049) (by decide +kernel) q8426 (directPush (x:=rawCell10050) (by decide +kernel) q8427 (directPush (x:=rawCell10051) (by decide +kernel) q8428 (directPush (x:=rawCell10052) (by decide +kernel) q8429 (directPush (x:=rawCell10053) (by decide +kernel) q8430 (directPush (x:=rawCell10054) (by decide +kernel) q8431 (directPush (x:=rawCell10055) (by decide +kernel) q8432 (directPush (x:=rawCell10056) (by decide +kernel) q8433 (directPush (x:=rawCell10057) (by decide +kernel) q8434 (directPush (x:=rawCell10058) (by decide +kernel) q8435 (directPush (x:=rawCell10059) (by decide +kernel) q8436 (directPush (x:=rawCell10060) (by decide +kernel) q8437 (directPush (x:=rawCell10061) (by decide +kernel) q8438 (directPush (x:=rawCell10062) (by decide +kernel) q8439 (directPush (x:=rawCell10063) (by decide +kernel) q8440 (directPush (x:=rawCell10064) (by decide +kernel) q8441 (directPush (x:=rawCell10065) (by decide +kernel) q8442 (directPush (x:=rawCell10066) (by decide +kernel) q8443 (directPush (x:=rawCell10067) (by decide +kernel) q8444 (directPush (x:=rawCell10068) (by decide +kernel) q8445 (directPush (x:=rawCell10069) (by decide +kernel) q8446 (directPush (x:=rawCell10070) (by decide +kernel) q8447 (directPush (x:=rawCell10071) (by decide +kernel) q8448 (directPush (x:=rawCell10072) (by decide +kernel) q8449 (directPush (x:=rawCell10073) (by decide +kernel) q8450 (directPush (x:=rawCell10074) (by decide +kernel) q8451 (directPush (x:=rawCell10075) (by decide +kernel) q8452 (directPush (x:=rawCell10076) (by decide +kernel) q8453 (directPush (x:=rawCell10077) (by decide +kernel) q8454 (directPush (x:=rawCell10078) (by decide +kernel) q8455 (directPush (x:=rawCell10079) (by decide +kernel) q8456 (directPush (x:=rawCell10080) (by decide +kernel) q8457 (directPush (x:=rawCell10081) (by decide +kernel) q8458 (directPush (x:=rawCell10082) (by decide +kernel) q8459 (directPush (x:=rawCell10083) (by decide +kernel) q8460 (directPush (x:=rawCell10084) (by decide +kernel) q8461 (directPush (x:=rawCell10085) (by decide +kernel) q8462 (directPush (x:=rawCell10086) (by decide +kernel) q8463 (directPush (x:=rawCell10087) (by decide +kernel) q8464 (directPush (x:=rawCell10088) (by decide +kernel) q8465 (directPush (x:=rawCell10089) (by decide +kernel) q8466 (directPush (x:=rawCell10090) (by decide +kernel) q8467 (directPush (x:=rawCell10091) (by decide +kernel) q8468 (directPush (x:=rawCell10092) (by decide +kernel) q8469 (directPush (x:=rawCell10093) (by decide +kernel) q8470 (directPush (x:=rawCell10094) (by decide +kernel) q8471 (directPush (x:=rawCell10095) (by decide +kernel) q8472 (directPush (x:=rawCell10096) (by decide +kernel) q8473 (directPush (x:=rawCell10097) (by decide +kernel) q8474 (directPush (x:=rawCell10098) (by decide +kernel) q8475 (directPush (x:=rawCell10099) (by decide +kernel) q8476 (directPush (x:=rawCell10100) (by decide +kernel) q8477 (directPush (x:=rawCell10101) (by decide +kernel) q8478 (directPush (x:=rawCell10102) (by decide +kernel) q8479 (directPush (x:=rawCell10103) (by decide +kernel) q8480 (directPush (x:=rawCell10104) (by decide +kernel) q8481 (directPush (x:=rawCell10105) (by decide +kernel) q8482 (directPush (x:=rawCell10106) (by decide +kernel) q8483 (directPush (x:=rawCell10107) (by decide +kernel) q8484 (directPush (x:=rawCell10108) (by decide +kernel) q8485 (directPush (x:=rawCell10109) (by decide +kernel) q8486 (directPush (x:=rawCell10110) (by decide +kernel) q8487 (directPush (x:=rawCell10111) (by decide +kernel) q8488 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8489 : Good s t8489 := Bundle.recover ready fiveMask_ok wiredM82R28S3 5 (by decide) t8489 q4809 (by decide +kernel) (by decide +kernel)
lemma q8490 : Good s t8490 := shift hs t8490 70369851506689 0x77d0074e500030015f00057d7000e00118f00583a001900163200585e00130050940031a5001a005121003202001a0058a80032040015005142003333001a0051450032ea00010058970033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8491 : Good s t8491 := shift hs t8491 70369851506720 0x65d0074e500030014c90057d7000e00144d00583a001900118f00585e0013004cd70031a5001a005583003202001a0051210032040015005577003333001a0051420032ea00010051450033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8492 : Good s t8492 := shift hs t8492 70369851506688 0x3b60074e500080008d10057d700050008140057fa001c00065d00583a000900077d00585e0012000fcc00323f00150020c4003192000a002257003290000f001f4c0031f400180014c9003202000d0015f0003204001a001f2d0032a900070011b200321e0005001363003248000200144d003333001600118f0032ea000d0016320033b6000d0058660016ab0018004cd70012d8001700509400130d000f0055830017b800090051210013d100130058a80017f6001300514b0017f4001b004d250013bb0013005535001826001400557700235e0005005142001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8493 : Good s t8493 := shift hs t8493 70369851506688 0x9e200587b00100008d10057d7000a0008140057fa001800065d00583a001700077d00585e000a000c2000349f0007000fcc00323f001200205f0031ac001d0023b60031a800030020c400319200120018410031cd0009001b6f0031ba00120016400031a600180012b60031a5000d0011830031db00190013000031f90002002257003290001e001f4c0031f4000f0014c900320200160015f00032040010001f2d0032a900030011b200321e000d001363003248001800144d003333000800118f0032ea000d0016320033b6001d0058660016ab000600550f00127c00030054cd0012fc0006004cd70012d8001200509400130d0017005129001a5b0009004d050015e2001b005437001a8900020051210013d100020058a80017f6000b00514b0017f40001004d250013bb0003005535001826000b00557700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8494 : Good s t8494 := shift hs t8494 70369851507712 0x8140074e50003001f4c0057d7000e0011b200583a001900136300585e001300575c0031a5001a005768003202001a00577a003204001500514b003333001a004d250032ea00010055350033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8495 : Good s t8495 := shift hs t8495 70369851506688 0x3b60074e500020007630057e4001c0008d10057d700040008140057fa001b00065d00583a001600077d00585e000d000c2000349f0015000fcc00323f000a00205f0031ac000a0020c400319200150016400031a600180011830031db00050013000031f900020022570032900013001f4c0031f400090014c900320200180015f00032040011001f2d0032a900140011b200321e0002001363003248000c00144d003333000600118f0032ea000b0016320033b6000b0058660016ab000700575c0016fc0018005129001a5b001b004d050015e20013005437001a89001400576800139a001800577a00139700110055830017b8000e0051210013d1000b0058a80017f6000b00514b0017f4001c004d250013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8496 : Good s t8496 := Bundle.recover ready fiveMask_ok wiredM82R28S3 10 (by decide) t8496 q4816 (by decide +kernel) (by decide +kernel)
lemma q8497 : Good s t8497 := Bundle.recover ready fiveMask_ok wiredM82R28S3 15 (by decide) t8497 q4817 (by decide +kernel) (by decide +kernel)
lemma q8498 : Good s t8498 := Bundle.recover ready fiveMask_ok wiredM82R28S3 20 (by decide) t8498 q4818 (by decide +kernel) (by decide +kernel)
lemma q8499 : Good s t8499 := Bundle.recover ready fiveMask_ok wiredM82R28S3 25 (by decide) t8499 q4819 (by decide +kernel) (by decide +kernel)
lemma q8500 : Good s t8500 := Bundle.recover ready fiveMask_ok wiredM82R28S3 30 (by decide) t8500 q4820 (by decide +kernel) (by decide +kernel)
lemma q8501 : Good s t8501 := Bundle.recover ready fiveMask_ok wiredM82R28S3 35 (by decide) t8501 q4821 (by decide +kernel) (by decide +kernel)
lemma q8502 : Good s t8502 := Bundle.recover ready fiveMask_ok wiredM82R28S3 40 (by decide) t8502 q4822 (by decide +kernel) (by decide +kernel)
lemma q8503 : Good s t8503 := Bundle.recover ready fiveMask_ok wiredM82R28S3 45 (by decide) t8503 q4823 (by decide +kernel) (by decide +kernel)
lemma q8504 : Good s t8504 := Bundle.recover ready fiveMask_ok wiredM82R28S3 50 (by decide) t8504 q4824 (by decide +kernel) (by decide +kernel)
lemma q8505 : Good s t8505 := Bundle.recover ready fiveMask_ok wiredM82R28S3 55 (by decide) t8505 q4825 (by decide +kernel) (by decide +kernel)
lemma q8506 : Good s t8506 := Bundle.recover ready fiveMask_ok wiredM82R28S4 0 (by decide) t8506 q4826 (by decide +kernel) (by decide +kernel)
lemma q8507 : Good s t8507 := Bundle.recover ready fiveMask_ok wiredM82R28S4 5 (by decide) t8507 q4827 (by decide +kernel) (by decide +kernel)
lemma q8508 : Good s t8508 := Bundle.recover ready fiveMask_ok wiredM82R28S4 10 (by decide) t8508 q4828 (by decide +kernel) (by decide +kernel)
lemma q8509 : Good s t8509 := shift hs t8509 70369852522497 0x77c0074e500030013000057d7000e0011bb00583a00190015a200585e001300545b0031a5001a004d05003202001a005437003204001500515d003333001a0051360032ea000100584d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8510 : Good s t8510 := shift hs t8510 70369852522528 0x6640074e500030011830057d7000e00147400583a00190011bb00585e001300513e0031a5001a005129003202001a004d050032040015005523003333001a00515d0032ea00010051360033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8511 : Good s t8511 := shift hs t8511 70369852522496 0x3b30074e500080007630057d7000500078a0057fa001c00066400583a000900077c00585e001200136400323f0015001b55003192000a001640003290000f0012b60031f40018001183003202000d001300003204001a0015cf0032a9000700117000321e00050012f2003248000200147400333300160011bb0032ea000d0015a20033b6000d0058200016ab001800513e0012d8001700545b00130d000f0051290017b80009004d050013d100130054370017f6001300510a0017f4001b004d1e0013bb00130054d2001826001400552300235e000500515d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8512 : Good s t8512 := shift hs t8512 70369852523520 0x78a0074e500030012b60057d7000e00117000583a00190012f200585e001300591a0031a5001a004cd7003202001a005094003204001500510a003333001a004d1e0032ea00010054d20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8513 : Good s t8513 := shift hs t8513 70369852522496 0x3b30074e500020008630057e4001c0007630057d7000400078a0057fa001b00066400583a001600077c00585e000d000e7100349f001500136400323f000a00233f0031ac000a001b55003192001500162a0031a6001800154a0031db00050016960031f9000200164000329000130012b60031f40009001183003202001800130000320400110015cf0032a9001400117000321e00020012f2003248000c00147400333300060011bb0032ea000b0015a20033b6000b0058200016ab000700591a0016fc0018005868001a5b001b0055170015e2001300584e001a890014004cd700139a001800509400139700110051290017b8000e004d050013d1000b0054370017f6000b00510a0017f4001c004d1e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8514 : Good s t8514 := Bundle.recover ready fiveMask_ok wiredM82R28S4 15 (by decide) t8514 q4834 (by decide +kernel) (by decide +kernel)
lemma q8515 : Good s t8515 := Bundle.recover ready fiveMask_ok wiredM82R28S4 20 (by decide) t8515 q4835 (by decide +kernel) (by decide +kernel)
lemma q8516 : Good s t8516 := Bundle.recover ready fiveMask_ok wiredM82R28S4 25 (by decide) t8516 q4836 (by decide +kernel) (by decide +kernel)
lemma q8517 : Good s t8517 := Bundle.recover ready fiveMask_ok wiredM82R28S4 30 (by decide) t8517 q4837 (by decide +kernel) (by decide +kernel)
lemma q8518 : Good s t8518 := shift hs t8518 70369852555264 0x7630074e500030016400057d7000e00118300583a001900130000585e00130054c90031a5001a00550f003202001a0054cd0032040015005129003333001a004d050032ea00010054370033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8519 : Good s t8519 := Bundle.recover ready fiveMask_ok wiredM82R28S4 35 (by decide) t8519 q4839 (by decide +kernel) (by decide +kernel)
lemma q8520 : Good s t8520 := Bundle.recover ready fiveMask_ok wiredM82R28S4 40 (by decide) t8520 q4840 (by decide +kernel) (by decide +kernel)
lemma q8521 : Good s t8521 := Bundle.recover ready fiveMask_ok wiredM82R28S4 45 (by decide) t8521 q4841 (by decide +kernel) (by decide +kernel)
lemma q8522 : Good s t8522 := Bundle.recover ready fiveMask_ok wiredM82R28S4 50 (by decide) t8522 q4842 (by decide +kernel) (by decide +kernel)
lemma q8523 : Good s t8523 := Bundle.recover ready fiveMask_ok wiredM82R28S4 55 (by decide) t8523 q4843 (by decide +kernel) (by decide +kernel)
lemma q8524 : Good s t8524 := Bundle.recover ready fiveMask_ok wiredM82R28S5 0 (by decide) t8524 q4844 (by decide +kernel) (by decide +kernel)
lemma q8525 : Good s t8525 := Bundle.recover ready fiveMask_ok wiredM82R28S5 5 (by decide) t8525 q4845 (by decide +kernel) (by decide +kernel)
lemma q8526 : Good s t8526 := Bundle.recover ready fiveMask_ok wiredM82R28S5 10 (by decide) t8526 q4846 (by decide +kernel) (by decide +kernel)
lemma q8527 : Good s t8527 := shift hs t8527 70369853571072 0x8630074e5000300162a0057d7000e00154a00583a001900169600585e00130058ff0031a5001a0050fb003202001a0054680032040015005868003333001a0055170032ea000100584e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8528 : Good s t8528 := Bundle.recover ready fiveMask_ok wiredM82R28S5 15 (by decide) t8528 q4848 (by decide +kernel) (by decide +kernel)
lemma q8529 : Good s t8529 := Bundle.recover ready fiveMask_ok wiredM82R28S5 20 (by decide) t8529 q4849 (by decide +kernel) (by decide +kernel)
lemma q8530 : Good s t8530 := Bundle.recover ready fiveMask_ok wiredM82R28S5 25 (by decide) t8530 q4850 (by decide +kernel) (by decide +kernel)
lemma q8531 : Good s t8531 := Bundle.recover ready fiveMask_ok wiredM82R28S5 30 (by decide) t8531 q4851 (by decide +kernel) (by decide +kernel)
lemma q8532 : Good s t8532 := Bundle.recover ready fiveMask_ok wiredM82R28S5 35 (by decide) t8532 q4852 (by decide +kernel) (by decide +kernel)
lemma q8533 : Good s t8533 := Bundle.recover ready fiveMask_ok wiredM82R28S5 40 (by decide) t8533 q4853 (by decide +kernel) (by decide +kernel)
lemma q8534 : Good s t8534 := Bundle.recover ready fiveMask_ok wiredM82R28S5 45 (by decide) t8534 q4854 (by decide +kernel) (by decide +kernel)
lemma q8535 : Good s t8535 := Bundle.recover ready fiveMask_ok wiredM82R28S5 50 (by decide) t8535 q4855 (by decide +kernel) (by decide +kernel)
lemma q8536 : Good s t8536 := Bundle.recover ready fiveMask_ok wiredM82R28S5 55 (by decide) t8536 q4856 (by decide +kernel) (by decide +kernel)
lemma q8537 : Good s t8537 := Bundle.recover ready fiveMask_ok wiredM82R28S6 0 (by decide) t8537 q4857 (by decide +kernel) (by decide +kernel)
lemma q8538 : Good s t8538 := Bundle.recover ready fiveMask_ok wiredM82R28S6 5 (by decide) t8538 q4858 (by decide +kernel) (by decide +kernel)
lemma q8539 : Good s t8539 := shift hs t8539 70369885028353 0x9e50074e50003001b6f0057d7000e0018ab00583a0019001e8b00585e00130059de0031a5001a0057c4003202001a005b7e0032040015005b7b003333001a005baa0032ea0001005ee20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8540 : Good s t8540 := shift hs t8540 70369885028384 0x94f0074e500030018410057d7000e001b7c00583a00190018ab00585e00130059d30031a5001a005b77003202001a0057c40032040015005ee8003333001a005b7b0032ea0001005baa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8541 : Good s t8541 := shift hs t8541 70369885028352 0x5a80074e500080009e20057d700050009e00057fa001c00094f00583a00090009e500585e001200229800323f0015002b26003192000a0023b6003290000f0020c40031f40018001841003202000d001b6f003204001a0023bb0032a90007001d8700321e00050020be0032480002001b7c00333300160018ab0032ea000d001e8b0033b6000d00600b0016ab00180059d30012d800170059de00130d000f005b770017b800090057c40013d10013005b7e0017f60013005cd30017f4001b005a190013bb0013005cba0018260014005ee800235e0005005b7b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8542 : Good s t8542 := shift hs t8542 70369885028352 0xbcd00587b00100009e20057d7000a0009e00057fa001800094f00583a00170009e500585e000a001b0700349f000700229800323f0012002b4e0031ac001d002b030031a80003002b260031920012002b450031cd0009002b3a0031ba001200205f0031a60018001b550031a5000d001d1d0031db001900208a0031f900020023b6003290001e0020c40031f4000f0018410032020016001b6f00320400100023bb0032a90003001d8700321e000d0020be0032480018001b7c00333300080018ab0032ea000d001e8b0033b6001d00600b0016ab00060059bb00127c00030059c20012fc00060059d30012d800120059de00130d0017005c66001a5b0009005a1a0015e2001b005c8a001a8900020057c40013d10002005b7e0017f6000b005cd30017f40001005a190013bb0003005cba001826000b005ee800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8543 : Good s t8543 := shift hs t8543 70369885029376 0x9e00074e500030020c40057d7000e001d8700583a00190020be00585e0013005c900031a5001a005a02003202001a0059ec0032040015005cd3003333001a005a190032ea0001005cba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8544 : Good s t8544 := shift hs t8544 70369885028352 0x5a80074e500020009d20057e4001c0009e20057d700040009e00057fa001b00094f00583a00160009e500585e000d001b0700349f001500229800323f000a002b4e0031ac000a002b26003192001500205f0031a60018001d1d0031db000500208a0031f900020023b600329000130020c40031f400090018410032020018001b6f00320400110023bb0032a90014001d8700321e00020020be003248000c001b7c00333300060018ab0032ea000b001e8b0033b6000b00600b0016ab0007005c900016fc0018005c66001a5b001b005a1a0015e20013005c8a001a890014005a0200139a00180059ec0013970011005b770017b8000e0057c40013d1000b005b7e0017f6000b005cd30017f4001c005a190013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8545 : Good s t8545 := Bundle.recover ready fiveMask_ok wiredM82R28S6 10 (by decide) t8545 q4865 (by decide +kernel) (by decide +kernel)
lemma q8546 : Good s t8546 := shift hs t8546 70370891661314 0x9540074e500030019190057d7000e00194b00583a0019001ce900585e00130058ef0031a5001a0056bb003202001a005d5f0032040015005a66003333001a005a540032ea00010060a20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8547 : Good s t8547 := shift hs t8547 70370891661345 0x8530074e5000300162c0057d7000e00197500583a001900194b00585e00130052360031a5001a00568c003202001a0056bb0032040015005a93003333001a005a660032ea0001005a540033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8548 : Good s t8548 := shift hs t8548 70370891661376 0x9280074e5000300190f0057d7000e001c6b00583a001900197500585e001300567f0031a5001a005a2b003202001a00568c0032040015005e33003333001a005a930032ea0001005a660033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8549 : Good s t8549 := shift hs t8549 70370891661344 0x3d50074e500080008270057d700050008310057fa001c00092800583a000900085300585e00120017ac00323f0015001cb7003192000a001927003290000f00160a0031f4001800190f003202000d00162c003204001a0019db0032a9000700195100321e000500165c0032480002001c6b00333300160019750032ea000d00194b0033b6000d00566e0016ab001800567f0012d8001700523600130d000f005a2b0017b8000900568c0013d100130056bb0017f60013005a4f0017f4001b0056cc0013bb00130056f00018260014005e3300235e0005005a93001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8550 : Good s t8550 := shift hs t8550 70370891661344 0x8d700587b00100008270057d7000a0008310057fa001800092800583a001700085300585e000a0010ef00349f00070017ac00323f0012001cb60031ac001d00179a0031a80003001cb70031920012001a930031cd00090017af0031ba00120015d40031a600180015e10031a5000d0018f90031db00190016250031f90002001927003290001e00160a0031f4000f00190f003202001600162c00320400100019db0032a9000300195100321e000d00165c0032480018001c6b00333300080019750032ea000d00194b0033b6001d00566e0016ab000600568200127c00030052320012fc000600567f0012d8001200523600130d0017005a0d001a5b00090056730015e2001b00566a001a89000200568c0013d100020056bb0017f6000b005a4f0017f400010056cc0013bb00030056f0001826000b005e3300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8551 : Good s t8551 := shift hs t8551 70370891662337 0x86c0074e500030015de0057d7000e00165c00583a001900196900585e00130059200031a5001a0052d8003202001a00594300320400150056cc003333001a0056f00032ea0001005d6a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8552 : Good s t8552 := shift hs t8552 70370891662368 0x8310074e5000300160a0057d7000e00195100583a001900165c00585e00130056ac0031a5001a0056bc003202001a0052d80032040015005a4f003333001a0056cc0032ea00010056f00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells158 : List ℕ := [rawCell10112, rawCell10113, rawCell10114, rawCell10115, rawCell10116, rawCell10117, rawCell10118, rawCell10119, rawCell10120, rawCell10121, rawCell10122, rawCell10123, rawCell10124, rawCell10125, rawCell10126, rawCell10127, rawCell10128, rawCell10129, rawCell10130, rawCell10131, rawCell10132, rawCell10133, rawCell10134, rawCell10135, rawCell10136, rawCell10137, rawCell10138, rawCell10139, rawCell10140, rawCell10141, rawCell10142, rawCell10143, rawCell10144, rawCell10145, rawCell10146, rawCell10147, rawCell10148, rawCell10149, rawCell10150, rawCell10151, rawCell10152, rawCell10153, rawCell10154, rawCell10155, rawCell10156, rawCell10157, rawCell10158, rawCell10159, rawCell10160, rawCell10161, rawCell10162, rawCell10163, rawCell10164, rawCell10165, rawCell10166, rawCell10167, rawCell10168, rawCell10169, rawCell10170, rawCell10171, rawCell10172, rawCell10173, rawCell10174, rawCell10175]
noncomputable def group158 : Short.Bucket s stream stride := ⟨cells158,by decide +kernel,directPush (x:=rawCell10112) (by decide +kernel) q8489 (directPush (x:=rawCell10113) (by decide +kernel) q8490 (directPush (x:=rawCell10114) (by decide +kernel) q8491 (directPush (x:=rawCell10115) (by decide +kernel) q8492 (directPush (x:=rawCell10116) (by decide +kernel) q8493 (directPush (x:=rawCell10117) (by decide +kernel) q8494 (directPush (x:=rawCell10118) (by decide +kernel) q8495 (directPush (x:=rawCell10119) (by decide +kernel) q8496 (directPush (x:=rawCell10120) (by decide +kernel) q8497 (directPush (x:=rawCell10121) (by decide +kernel) q8498 (directPush (x:=rawCell10122) (by decide +kernel) q8499 (directPush (x:=rawCell10123) (by decide +kernel) q8500 (directPush (x:=rawCell10124) (by decide +kernel) q8501 (directPush (x:=rawCell10125) (by decide +kernel) q8502 (directPush (x:=rawCell10126) (by decide +kernel) q8503 (directPush (x:=rawCell10127) (by decide +kernel) q8504 (directPush (x:=rawCell10128) (by decide +kernel) q8505 (directPush (x:=rawCell10129) (by decide +kernel) q8506 (directPush (x:=rawCell10130) (by decide +kernel) q8507 (directPush (x:=rawCell10131) (by decide +kernel) q8508 (directPush (x:=rawCell10132) (by decide +kernel) q8509 (directPush (x:=rawCell10133) (by decide +kernel) q8510 (directPush (x:=rawCell10134) (by decide +kernel) q8511 (directPush (x:=rawCell10135) (by decide +kernel) q8512 (directPush (x:=rawCell10136) (by decide +kernel) q8513 (directPush (x:=rawCell10137) (by decide +kernel) q8514 (directPush (x:=rawCell10138) (by decide +kernel) q8515 (directPush (x:=rawCell10139) (by decide +kernel) q8516 (directPush (x:=rawCell10140) (by decide +kernel) q8517 (directPush (x:=rawCell10141) (by decide +kernel) q8518 (directPush (x:=rawCell10142) (by decide +kernel) q8519 (directPush (x:=rawCell10143) (by decide +kernel) q8520 (directPush (x:=rawCell10144) (by decide +kernel) q8521 (directPush (x:=rawCell10145) (by decide +kernel) q8522 (directPush (x:=rawCell10146) (by decide +kernel) q8523 (directPush (x:=rawCell10147) (by decide +kernel) q8524 (directPush (x:=rawCell10148) (by decide +kernel) q8525 (directPush (x:=rawCell10149) (by decide +kernel) q8526 (directPush (x:=rawCell10150) (by decide +kernel) q8527 (directPush (x:=rawCell10151) (by decide +kernel) q8528 (directPush (x:=rawCell10152) (by decide +kernel) q8529 (directPush (x:=rawCell10153) (by decide +kernel) q8530 (directPush (x:=rawCell10154) (by decide +kernel) q8531 (directPush (x:=rawCell10155) (by decide +kernel) q8532 (directPush (x:=rawCell10156) (by decide +kernel) q8533 (directPush (x:=rawCell10157) (by decide +kernel) q8534 (directPush (x:=rawCell10158) (by decide +kernel) q8535 (directPush (x:=rawCell10159) (by decide +kernel) q8536 (directPush (x:=rawCell10160) (by decide +kernel) q8537 (directPush (x:=rawCell10161) (by decide +kernel) q8538 (directPush (x:=rawCell10162) (by decide +kernel) q8539 (directPush (x:=rawCell10163) (by decide +kernel) q8540 (directPush (x:=rawCell10164) (by decide +kernel) q8541 (directPush (x:=rawCell10165) (by decide +kernel) q8542 (directPush (x:=rawCell10166) (by decide +kernel) q8543 (directPush (x:=rawCell10167) (by decide +kernel) q8544 (directPush (x:=rawCell10168) (by decide +kernel) q8545 (directPush (x:=rawCell10169) (by decide +kernel) q8546 (directPush (x:=rawCell10170) (by decide +kernel) q8547 (directPush (x:=rawCell10171) (by decide +kernel) q8548 (directPush (x:=rawCell10172) (by decide +kernel) q8549 (directPush (x:=rawCell10173) (by decide +kernel) q8550 (directPush (x:=rawCell10174) (by decide +kernel) q8551 (directPush (x:=rawCell10175) (by decide +kernel) q8552 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8553 : Good s t8553 := shift hs t8553 70370891662336 0x4a20074e500080008dd0057d700050009c40057fa001c00083100583a000900086c00585e0012001b3f00323f001500226c003192000a0022ab003290000f0022970031f4001800160a003202000d0015de003204001a0026690032a900070019db00321e0005001a2f0032480002001951003333001600165c0032ea000d0019690033b6000d0058f50016ab00180056ac0012d8001700592000130d000f0056bc0017b800090052d80013d100130059430017f60013005db40017f4001b0059fb0013bb0013005d740018260014005a4f00235e00050056cc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8554 : Good s t8554 := shift hs t8554 70370891662336 0x98000587b00100008dd0057d7000a0009c40057fa001800083100583a001700086c00585e000a0013da00349f0007001b3f00323f001200199c0031ac001d001f150031a8000300226c0031920012001cb70031cd0009001f200031ba00120015b60031a600180018ef0031a5000d0015e10031db00190015e00031f900020022ab003290001e0022970031f4000f00160a00320200160015de00320400100026690032a900030019db00321e000d001a2f0032480018001951003333000800165c0032ea000d0019690033b6001d0058f50016ab000600523100127c00030055210012fc00060056ac0012d8001200592000130d001700567f001a5b00090052360015e2001b0058ef001a8900020052d80013d100020059430017f6000b005db40017f400010059fb0013bb0003005d74001826000b005a4f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8555 : Good s t8555 := shift hs t8555 70370891663360 0x9c40074e500030022970057d7000e0019db00583a0019001a2f00585e0013005ede0031a5001a005b8b003202001a005b740032040015005db4003333001a0059fb0032ea0001005d740033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8556 : Good s t8556 := shift hs t8556 70370891662336 0x4a20074e5000200084d0057e4001c0008dd0057d700040009c40057fa001b00083100583a001600086c00585e000d0013da00349f0015001b3f00323f000a00199c0031ac000a00226c00319200150015b60031a600180015e10031db00050015e00031f900020022ab00329000130022970031f4000900160a00320200180015de00320400110026690032a900140019db00321e0002001a2f003248000c001951003333000600165c0032ea000b0019690033b6000b0058f50016ab0007005ede0016fc001800567f001a5b001b0052360015e200130058ef001a890014005b8b00139a0018005b7400139700110056bc0017b8000e0052d80013d1000b0059430017f6000b005db40017f4001c0059fb0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8557 : Good s t8557 := Bundle.recover ready fiveMask_ok wiredM82R28S6 15 (by decide) t8557 q4877 (by decide +kernel) (by decide +kernel)
lemma q8558 : Good s t8558 := shift hs t8558 70370891694081 0x8540074e500030019020057d7000e00162c00583a001900191900585e00130055210031a5001a0056a7003202001a005d16003204001500568c003333001a0056bb0032ea0001005d5f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8559 : Good s t8559 := shift hs t8559 70370891694112 0x8270074e500030019270057d7000e00190f00583a001900162c00585e00130052310031a5001a005a4e003202001a0056a70032040015005a2b003333001a00568c0032ea00010056bb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8560 : Good s t8560 := shift hs t8560 70370891694080 0x4a60074e5000800099d0057d700050008dd0057fa001c00082700583a000900085400585e00120014e300323f0015001f15003192000a002582003290000f0022ab0031f40018001927003202000d001902003204001a0022970032a9000700160a00321e00050015de003248000200190f003333001600162c0032ea000d0019190033b6000d005d0b0016ab00180052310012d8001700552100130d000f005a4e0017b800090056a70013d10013005d160017f600130056bc0017f4001b0052d80013bb00130059430018260014005a2b00235e000500568c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8561 : Good s t8561 := shift hs t8561 70370891694080 0x97e00587b001000099d0057d7000a0008dd0057fa001800082700583a001700085400585e000a000ed500349f00070014e300323f0012001ec20031ac001d0022310031a80003001f15003192001200179a0031cd00090019cc0031ba00120019670031a600180015b60031a5000d0015d40031db00190015e50031f90002002582003290001e0022ab0031f4000f001927003202001600190200320400100022970032a9000300160a00321e000d0015de003248001800190f003333000800162c0032ea000d0019190033b6001d005d0b0016ab000600592800127c000300590b0012fc00060052310012d8001200552100130d0017005682001a5b00090052320015e2001b005908001a8900020056a70013d10002005d160017f6000b0056bc0017f400010052d80013bb0003005943001826000b005a2b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8562 : Good s t8562 := shift hs t8562 70370891695104 0x8dd0074e500030022ab0057d7000e00160a00583a00190015de00585e0013005afa0031a5001a005b5e003202001a005b7f00320400150056bc003333001a0052d80032ea00010059430033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8563 : Good s t8563 := shift hs t8563 70370891694080 0x4a60074e500020008400057e4001c00099d0057d700040008dd0057fa001b00082700583a001600085400585e000d000ed500349f00150014e300323f000a001ec20031ac000a001f1500319200150019670031a600180015d40031db00050015e50031f9000200258200329000130022ab0031f40009001927003202001800190200320400110022970032a9001400160a00321e00020015de003248000c00190f003333000600162c0032ea000b0019190033b6000b005d0b0016ab0007005afa0016fc0018005682001a5b001b0052320015e20013005908001a890014005b5e00139a0018005b7f0013970011005a4e0017b8000e0056a70013d1000b005d160017f6000b0056bc0017f4001c0052d80013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8564 : Good s t8564 := Bundle.recover ready fiveMask_ok wiredM82R28S6 20 (by decide) t8564 q4884 (by decide +kernel) (by decide +kernel)
lemma q8565 : Good s t8565 := Bundle.recover ready fiveMask_ok wiredM82R28S6 25 (by decide) t8565 q4885 (by decide +kernel) (by decide +kernel)
lemma q8566 : Good s t8566 := shift hs t8566 70370891726848 0x99d0074e500030025820057d7000e00192700583a001900190200585e0013005b070031a5001a005ec4003202001a005ec70032040015005a4e003333001a0056a70032ea0001005d160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8567 : Good s t8567 := Bundle.recover ready fiveMask_ok wiredM82R28S6 30 (by decide) t8567 q4887 (by decide +kernel) (by decide +kernel)
lemma q8568 : Good s t8568 := Bundle.recover ready fiveMask_ok wiredM82R28S6 35 (by decide) t8568 q4888 (by decide +kernel) (by decide +kernel)
lemma q8569 : Good s t8569 := Bundle.recover ready fiveMask_ok wiredM82R28S6 40 (by decide) t8569 q4889 (by decide +kernel) (by decide +kernel)
lemma q8570 : Good s t8570 := Bundle.recover ready fiveMask_ok wiredM82R28S6 45 (by decide) t8570 q4890 (by decide +kernel) (by decide +kernel)
lemma q8571 : Good s t8571 := shift hs t8571 70370892709920 0x82b0074e500030015d40057d7000e0018f900583a001900162500585e001300567b0031a5001a005682003202001a0052320032040015005a0d003333001a0056730032ea000100566a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8572 : Good s t8572 := shift hs t8572 70370892709888 0x4a30074e500080008400057d7000500084d0057fa001c00082b00583a000900085800585e001200192800323f001500199c003192000a001967003290000f0015b60031f400180015d4003202000d0015e5003204001a0018ef0032a900070015e100321e00050015e000324800020018f900333300160016250032ea000d0019100033b6000d005ca20016ab001800567b0012d800170058e600130d000f0056820017b800090052320013d100130059080017f6001300567f0017f4001b0052360013bb00130058ef0018260014005a0d00235e0005005673001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8573 : Good s t8573 := shift hs t8573 70370892709888 0x99500587b00100008400057d7000a00084d0057fa001800082b00583a001700085800585e000a00127300349f000700192800323f001200223a0031ac001d001ec20031a8000300199c0031920012001cb60031cd0009001f2e0031ba00120019240031a600180018b90031a5000d0019890031db00190019d30031f90002001967003290001e0015b60031f4000f0015d400320200160015e500320400100018ef0032a900030015e100321e000d0015e000324800180018f900333300080016250032ea000d0019100033b6001d005ca20016ab000600566e00127c00030059390012fc000600567b0012d800120058e600130d0017005d10001a5b00090059410015e2001b005cd9001a8900020052320013d100020059080017f6000b00567f0017f400010052360013bb00030058ef001826000b005a0d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8574 : Good s t8574 := shift hs t8574 70370892710912 0x84d0074e500030015b60057d7000e0015e100583a00190015e000585e0013005d700031a5001a005231003202001a005521003204001500567f003333001a0052360032ea00010058ef0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8575 : Good s t8575 := shift hs t8575 70370892709888 0x4a30074e5000200093c0057e4001c0008400057d7000400084d0057fa001b00082b00583a001600085800585e000d00127300349f001500192800323f000a00223a0031ac000a00199c00319200150019240031a600180019890031db00050019d30031f9000200196700329000130015b60031f400090015d400320200180015e500320400110018ef0032a900140015e100321e00020015e0003248000c0018f900333300060016250032ea000b0019100033b6000b005ca20016ab0007005d700016fc0018005d10001a5b001b0059410015e20013005cd9001a89001400523100139a001800552100139700110056820017b8000e0052320013d1000b0059080017f6000b00567f0017f4001c0052360013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
