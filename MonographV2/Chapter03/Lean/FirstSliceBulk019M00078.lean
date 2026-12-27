module
public import FirstSliceBulk019M00077
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell9476 : ℕ := by
  run_tac
    let w := short (thin 28 0x6400100632969fc0e482009a23024018556664a5371a0f45143158c534a450d23ca076b328b38e509e00ab21e94da4829a5eb861bd2abb9554f35ac1354154cdf709d4fd5b763aa60398508fb02cc3541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7856 : ℕ := Short.expand stream stride rawCell9476
noncomputable def rawCell9477 : ℕ := by
  run_tac
    let w := short (thin 40 0xa460200632aa9fc0c482017a230149d929c030a937015d1a44073325490a0a4aef952262431276534f74acb351426e343c8a283eb18ab148a10479406d6653671cac3c014843d29b490574bd703535d43a6aa8cde9549caaabca35495bfab727750aa82a11bee0ba9fa82ec750c0730591f601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7857 : ℕ := Short.expand stream stride rawCell9477
noncomputable def rawCell9478 : ℕ := by
  run_tac
    let w := short (thin 10 0x29fc01a28a0e6b32b338e54c2230d057e1a0efc2b53f569d8ea080e601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7858 : ℕ := Short.expand stream stride rawCell9478
noncomputable def rawCell9479 : ℕ := by
  run_tac
    let w := short (thin 35 0xc8000a7c40e018ca4a7f03720805a88c06a764b500c294dc052a664aa9312183dd28acd4509b8d09a28a09ac62b05228451e50a3599429c7298f005190f4a5d2414b2f5c0e11186251aadadfd5393baa815f8603bf089ad60eaa0a966fb82ea7eae3b1d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7859 : ℕ := Short.expand stream stride rawCell9479
noncomputable def rawCell9480 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3314)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7860 : ℕ := Short.expand stream stride rawCell9480
noncomputable def rawCell9481 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3315)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7861 : ℕ := Short.expand stream stride rawCell9481
noncomputable def rawCell9482 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5489)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7862 : ℕ := Short.expand stream stride rawCell9482
noncomputable def rawCell9483 : ℕ := by
  run_tac
    let w := short (thin 10 0xc651b71a0eac62b252284c2b70d22ce1a424c2a6b586aa82a09bee01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7863 : ℕ := Short.expand stream stride rawCell9483
noncomputable def rawCell9484 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3317)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7864 : ℕ := Short.expand stream stride rawCell9484
noncomputable def rawCell9485 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3318)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7865 : ℕ := Short.expand stream stride rawCell9485
noncomputable def rawCell9486 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3709)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7866 : ℕ := Short.expand stream stride rawCell9486
noncomputable def rawCell9487 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5490)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7867 : ℕ := Short.expand stream stride rawCell9487
noncomputable def rawCell9488 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3319)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7868 : ℕ := Short.expand stream stride rawCell9488
noncomputable def rawCell9489 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5491)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7869 : ℕ := Short.expand stream stride rawCell9489
noncomputable def rawCell9490 : ℕ := by
  run_tac
    let w := short (thin 10 0x279c01a3314e4ee2b317e54e142ad258d5a866aab17d56a2daa08cf601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7870 : ℕ := Short.expand stream stride rawCell9490
noncomputable def rawCell9491 : ℕ := by
  run_tac
    let w := short (thin 10 0x202001c94cae4ac2b29dc54d102ad234d5a4b1aab10356a2faa0c5b541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7871 : ℕ := Short.expand stream stride rawCell9491
noncomputable def rawCell9492 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ff001c734ae4a42b295854d1faad22355a469aab10556a206a0c5f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7872 : ℕ := Short.expand stream stride rawCell9492
noncomputable def rawCell9493 : ℕ := by
  run_tac
    let w := short (thin 10 0x23e4018bf94e85f2b294854e14aad433d5a446aaa32186a20aa0c40d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7873 : ℕ := Short.expand stream stride rawCell9493
noncomputable def rawCell9494 : ℕ := by
  run_tac
    let w := short (thin 28 0x370010da6015b200e47c8097fc024cdd2d603a5509394f8339702fe53639a5d0e894718128b1bb28a17cab25214d4ac29b02756214aaba3f54f867a9288d54d1a6a9c1c55b439aa692355064302c41541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7874 : ℕ := Short.expand stream stride rawCell9494
noncomputable def rawCell9495 : ℕ := by
  run_tac
    let w := short (thin 40 0x6df020da6029b200c47c8177fc0143e329d9ba5911d95d80394701d2c8230a4c3bcb21082b02805360b4aca3d1421272bd0672bc5fcab4734b01d12863025363765c42f9484a429a95857604ea341f54342ea8d0a55491faab8bee09898ab711950911aa1234d4b838a8287350d246a58c8601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7875 : ℕ := Short.expand stream stride rawCell9495
noncomputable def rawCell9496 : ℕ := by
  run_tac
    let w := short (thin 10 0x23300182214e90a97290654e166ad01155a41daaa9235691e2a0c45d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7876 : ℕ := Short.expand stream stride rawCell9496
noncomputable def rawCell9497 : ℕ := by
  run_tac
    let w := short (thin 10 0x16e001abccae8dd9732152cd21aad00ad5a022aaa873569246a0a3c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7877 : ℕ := Short.expand stream stride rawCell9497
noncomputable def rawCell9498 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b2001c19cae1812b31bb2ce13aad21d55a015aab0715690e6a0a48d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7878 : ℕ := Short.expand stream stride rawCell9498
noncomputable def rawCell9499 : ℕ := by
  run_tac
    let w := short (thin 28 0x281010b16015cdc0e3640095b80248072d61d25553ccafa879710672b55e65d1f79471d128a17c508604ab46ecad90a95a7b556213aaba4354f43aa9202b54c08aa9cc0d5b5a7aa692b5520e2a2a1cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7879 : ℕ := Short.expand stream stride rawCell9499
noncomputable def rawCell9500 : ℕ := by
  run_tac
    let w := short (thin 40 0x5d5020b16029cdc0c3640175b80141e729d00e59486cbd5669470e92ca03a54af74b285d9702da534500acc684a2a7997d50f2be0ce5b2bccb03ef2863a25342f8ac0c09488dd95b2152f4f6aa31e954301ca8d09d54921aabc2954947eab6881508056a101154b981a82b4f50d256a5c1c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7880 : ℕ := Short.expand stream stride rawCell9500
noncomputable def rawCell9501 : ℕ := by
  run_tac
    let w := short (thin 10 0x23580194d94e0be2b28e054e6f2ad0b755a565aaab4f569256a0c3d541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7881 : ℕ := Short.expand stream stride rawCell9501
noncomputable def rawCell9502 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cdc01d43cae1d12b217c54e6fead2b9d5a16eaab30356969ea0a4ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7882 : ℕ := Short.expand stream stride rawCell9502
noncomputable def rawCell9503 : ℕ := by
  run_tac
    let w := short (thin 28 0x4b30111f40168980e39b8098d60248d72d5594a54c414f94e2b150f2b4a6cad1572073ef28ad80508744ab05f14d47029b3475626feabcde54f573a922dd54d596a9cf2d5b6bfaa73bf552606a2ad3d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7883 : ℕ := Short.expand stream stride rawCell9503
noncomputable def rawCell9504 : ℕ := by
  run_tac
    let w := short (thin 40 0x8d90211f402a8980c39b8178d601424729d1ae592b015d23e286aca54a1d2548ae95267e2b034e8345b4aca3a9429882bd29c53ea1e5b14d9502ae4067de535b00ac0e89480be29a8e057668ea3283543527a8d37f54a6f2abc27549486ab70b35085baa12b2d4b9e5a82d7f50e77ea5cc0d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7884 : ℕ := Short.expand stream stride rawCell9504
noncomputable def rawCell9505 : ℕ := by
  run_tac
    let w := short (thin 10 0x289801ca714e3ef2b2d8054cce30d395d5a75caab3cb569afea0cefd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7885 : ℕ := Short.expand stream stride rawCell9505
noncomputable def rawCell9506 : ℕ := by
  run_tac
    let w := short (thin 35 0x96600a77c0e47d004a26036e6e05a35806891cb546b954ac0529594aab3f15816d28a8ea50a620a9ca7149a87970536544ab90a1f79426c02983a25182f8a5a3814b9a3a8e67186213aada43553859aa8e57561d72a8ab9d4e16ea96acb52e796ae35fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7886 : ℕ := Short.expand stream stride rawCell9506
noncomputable def rawCell9507 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 6984)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7887 : ℕ := Short.expand stream stride rawCell9507
noncomputable def rawCell9508 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3338)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7888 : ℕ := Short.expand stream stride rawCell9508
noncomputable def rawCell9509 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5492)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7889 : ℕ := Short.expand stream stride rawCell9509
noncomputable def rawCell9510 : ℕ := by
  run_tac
    let w := short (thin 10 0x22ec019fb14e9299728cc54cf32ad224d5a831aaa8d35692c6a0c33541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7890 : ℕ := Short.expand stream stride rawCell9510
noncomputable def rawCell9511 : ℕ := by
  run_tac
    let w := short (thin 10 0x16b801c514ae8e69732532cc072ad21055a449aaa88d5691a6a0a58d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7891 : ℕ := Short.expand stream stride rawCell9511
noncomputable def rawCell9512 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b4c0189394e17f2b31cd2ccf4aad42155a420aab0cf56911aa0a34d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7892 : ℕ := Short.expand stream stride rawCell9512
noncomputable def rawCell9513 : ℕ := by
  run_tac
    let w := short (thin 28 0x27a010dce01562c0e3698095ae0247bd2d559a551ee94fa7997024e53628a5d543ca783394aaf32885fcab4734ad92995b02b560f4aab80e54f842a9284154d126a9a1d55b015aa604555219ea2a23541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7893 : ℕ := Short.expand stream stride rawCell9513
noncomputable def rawCell9514 : ℕ := by
  run_tac
    let w := short (thin 40 0x5bb020dce02962c0c3698175ae0141f929cf7a5941fcbd9fb946acd2ca00e54ab3cb21922b10bb2b4420acc5f4a23dd2bd4f32bc49cab4514b0a879470672b55e65c0bf9488e695b2532f6056a3421d43423a8c7a5548072abc1f54942eab6869509082a1224d4b43aa8202b50c08aa5c33d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7894 : ℕ := Short.expand stream stride rawCell9514
noncomputable def rawCell9515 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ee40195694e57997208854d49ead0b2d5a547aaa02b56808aa0a0ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7895 : ℕ := Short.expand stream stride rawCell9515
noncomputable def rawCell9516 : ℕ := by
  run_tac
    let w := short (thin 10 0x162c01d3ccae833972af32cd41aad2a6d5a165aaa875568056a0811541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7896 : ℕ := Short.expand stream stride rawCell9516
noncomputable def rawCell9517 : ℕ := by
  run_tac
    let w := short (thin 28 0x38a0111c40163e80e2c58097b90244732d48f8a549d94f9882b14f32b4ab4ad4a7147a8794a53650a0ce5b2bccad04429b13356141aaba93d4f54da922cb54d51ea9ab9d5b16eaa6acb5510eaa280ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7897 : ℕ := Short.expand stream stride rawCell9517
noncomputable def rawCell9518 : ℕ := by
  run_tac
    let w := short (thin 40 0x7ef0211c402a3e80c2c58177b901413529c8e65903d15d26d28647c54959a54c5d4b25d52b0cfc5361765c81d94293b2bd31053e9e65b15695094e28750f2b4a6cac419ca857995a088576266a328c543508a8ca0d54949eab9e954901cab6799508596a12a3d4b573a822dd50d596a5a1d541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7898 : ℕ := Short.expand stream stride rawCell9518
noncomputable def rawCell9519 : ℕ := by
  run_tac
    let w := short (thin 10 0x23e801cc414ea8797253654e8f2ad39255a6feaaaae75685baa0ab2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7899 : ℕ := Short.expand stream stride rawCell9519
noncomputable def rawCell9520 : ℕ := by
  run_tac
    let w := short (thin 35 0x71400a24c0e4710048fa036b16059ee40684d4b52399540f45288f8aaaea95885d94a07650a4eca9cc4149a7997055a546538aa543ca229b2990672995e65582214b899a8f479560f4aad80e5533ccaa8e49561bfaa8aa6d4e165a96a8f52d5ceae0b7541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7900 : ℕ := Short.expand stream stride rawCell9520
noncomputable def rawCell9521 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 6984)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7901 : ℕ := Short.expand stream stride rawCell9521
noncomputable def rawCell9522 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3351)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7902 : ℕ := Short.expand stream stride rawCell9522
noncomputable def rawCell9523 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3352)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7903 : ℕ := Short.expand stream stride rawCell9523
noncomputable def rawCell9524 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5494)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7904 : ℕ := Short.expand stream stride rawCell9524
noncomputable def rawCell9525 : ℕ := by
  run_tac
    let w := short (thin 10 0x22a401b3514e8a29727ec54d422ad2dfd5a93baaa841569126a0c18d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7905 : ℕ := Short.expand stream stride rawCell9525
noncomputable def rawCell9526 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b9c019ee94e1272b31452cd462ad4a355a5bfaab085569082a0a24d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7906 : ℕ := Short.expand stream stride rawCell9526
noncomputable def rawCell9527 : ℕ := by
  run_tac
    let w := short (thin 28 0x4860113e20163880e3738098a9024af12d49b4a513120f93b2b07ba5359a8ad4c4147a7994a55a50849cab4514ad3f629a315861462aba8454f946a92b7f54e4eea9aa6d5b165aa6a8f55210aa2a10541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7907 : ℕ := Short.expand stream stride rawCell9527
noncomputable def rawCell9528 : ℕ := by
  run_tac
    let w := short (thin 40 0x8c30213e202a3880c3738178a901427f29d5e2591e295d6e02864da54a7ee548829529fb2b0baa534648ac9fd94226243d27653cf74ab3351509882874f32b4ab4ac0939488a295a7ec57462b0349d54393fa8ca31549422abc21d49423ab702f5096fea149dd4b54da822cb50d51ea5c21541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7908 : ℕ := Short.expand stream stride rawCell9528
noncomputable def rawCell9529 : ℕ := by
  run_tac
    let w := short (thin 10 0x238801c9d94ea7997255a54e8d6ad37a55a72aaaaa9b568596a0aa3d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7909 : ℕ := Short.expand stream stride rawCell9529
noncomputable def rawCell9530 : ℕ := by
  run_tac
    let w := short (thin 35 0x90c00a68c0e4f88048e2036dce05a2a40689fcb557895478a5289b4aacfd95819228a7f650898909c9d9493dd2b0cd4546620aa53cca22ad29824e51a28a559fb14b18ac0f46b56210eada11d53817aa8de9561caaa8ca354e5bfa9727752d536ae0b2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7910 : ℕ := Short.expand stream stride rawCell9530
noncomputable def rawCell9531 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3360)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7911 : ℕ := Short.expand stream stride rawCell9531
noncomputable def rawCell9532 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3361)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7912 : ℕ := Short.expand stream stride rawCell9532
noncomputable def rawCell9533 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3362)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7913 : ℕ := Short.expand stream stride rawCell9533
noncomputable def rawCell9534 : ℕ := by
  run_tac
    let w := short (thin 10 0x27c40193120e3dd2b2cd454e872ad535d5aa6aaab28d5696fea0c9dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7914 : ℕ := Short.expand stream stride rawCell9534
noncomputable def rawCell9535 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3364)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7915 : ℕ := Short.expand stream stride rawCell9535
noncomputable def rawCell9536 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3365)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7916 : ℕ := Short.expand stream stride rawCell9536
noncomputable def rawCell9537 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3366)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7917 : ℕ := Short.expand stream stride rawCell9537
noncomputable def rawCell9538 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7918 : ℕ := Short.expand stream stride rawCell9538
noncomputable def rawCell9539 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5495)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7919 : ℕ := Short.expand stream stride rawCell9539
noncomputable def rawCell9540 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3368)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7920 : ℕ := Short.expand stream stride rawCell9540
noncomputable def rawCell9541 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3369)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7921 : ℕ := Short.expand stream stride rawCell9541
noncomputable def rawCell9542 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5496)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7922 : ℕ := Short.expand stream stride rawCell9542
noncomputable def rawCell9543 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5497)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7923 : ℕ := Short.expand stream stride rawCell9543
noncomputable def rawCell9544 : ℕ := by
  run_tac
    let w := short (thin 10 0x27b401a0d94e4802b312a54e152ad21a55a827aab11956a21aa08cee01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7924 : ℕ := Short.expand stream stride rawCell9544
noncomputable def rawCell9545 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f8401c5f4ae47a2b290054d122ad21755a434aab13156a232a0c43541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7925 : ℕ := Short.expand stream stride rawCell9545
noncomputable def rawCell9546 : ℕ := by
  run_tac
    let w := short (thin 10 0x23940188414e82d2b28f454e082ad41f55a42eaaa2fb86a262a0c46541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7926 : ℕ := Short.expand stream stride rawCell9546
noncomputable def rawCell9547 : ℕ := by
  run_tac
    let w := short (thin 28 0x385010dd0015bc40e4728097e1024e792d6436550c914f85d9702105362fa5d0b694714028b1a128a0b4ab23d14d48029b18f562082aba2454f83ea9285d54d0d2a9c2955b47eaa68815505f702c4c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7927 : ℕ := Short.expand stream stride rawCell9547
noncomputable def rawCell9548 : ℕ := by
  run_tac
    let w := short (thin 40 0x6fc020dd0029bc40c4728177e101451f29dcf25920b95d83f94721b2c88eca4d28cb22252b052c5364f4acad31421922bd0bb2bc420ab45f4b016d2862805363425c41694847a29a90057631ea3409d4342ba8d041549122ab8b8609870ab70ff5090baa121a54b852a828fd50d102a58bee01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7928 : ℕ := Short.expand stream stride rawCell9548
noncomputable def rawCell9549 : ℕ := by
  run_tac
    let w := short (thin 10 0x23340181d94e8d097276254e366ad00e55a3ccaaa8fd569102a0c28541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7929 : ℕ := Short.expand stream stride rawCell9549
noncomputable def rawCell9550 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bc401c2ecae1402b31a12ce32ead1e955a01caab0a55691faa0a20541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7930 : ℕ := Short.expand stream stride rawCell9550
noncomputable def rawCell9551 : ℕ := by
  run_tac
    let w := short (thin 28 0x45d01112601677c0e3788098cd02478b2d5580a52ea94f67e2b10bb2b40ecad0d3a0716d28a8ea508500ab4684ad3b129b0c356232eabc6cd4f3d2a9203954cf32a9c2755b486aa70b355214aa2a3f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7931 : ℕ := Short.expand stream stride rawCell9551
noncomputable def rawCell9552 : ℕ := by
  run_tac
    let w := short (thin 40 0x8e602112602a77c0c3788178cd01420529cf165928c95d07a286ac054a4365486c1524092b0286834a58aca979425d52bccfc53e1765b01d9501a74062da5351d4ac0a01488d095a762576186a31ed5433f7a8d19754a366abc10549448ab70a9508072a11e654b84ea8290d50e166a5c29541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7932 : ℕ := Short.expand stream stride rawCell9552
noncomputable def rawCell9553 : ℕ := by
  run_tac
    let w := short (thin 10 0x277c01b3f14e16d2b28ea54cde70d28355a527aab09d56921aa0c2cd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7933 : ℕ := Short.expand stream stride rawCell9553
noncomputable def rawCell9554 : ℕ := by
  run_tac
    let w := short (thin 35 0x8ba00a87c0e4498049df036de205a334068814b53c5954a32529580aaa0495829628aa5e509754a9b3f14985d97007654469d0a0b694247529828051a342559d894b861a8e6f3862082ada24553854aa8a0d56149ea89e954e01ca9679952e13aae243541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7934 : ℕ := Short.expand stream stride rawCell9554
noncomputable def rawCell9555 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 6984)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7935 : ℕ := Short.expand stream stride rawCell9555
noncomputable def rawCell9556 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3379)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7936 : ℕ := Short.expand stream stride rawCell9556
noncomputable def rawCell9557 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3380)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7937 : ℕ := Short.expand stream stride rawCell9557
noncomputable def rawCell9558 : ℕ := by
  run_tac
    let w := short (thin 10 0x227c019fd94e8be97283654cfdead211d5a817aaa85d5690d2a0c13d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7938 : ℕ := Short.expand stream stride rawCell9558
noncomputable def rawCell9559 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ba0018c914e1082b317d2ccf6aad421d5a423aab07d5690baa0a1a541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7939 : ℕ := Short.expand stream stride rawCell9559
noncomputable def rawCell9560 : ℕ := by
  run_tac
    let w := short (thin 28 0x44701134601624c0e37400989f02475f2d41e8a54fd94f5d52b0324534fecad33f14785d94a076508420ab45f4ad41b29a277860f6aab9fbd4f843a9284754e05ea99e955b01caa67995520faa2a17541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7940 : ℕ := Short.expand stream stride rawCell9560
noncomputable def rawCell9561 : ℕ := by
  run_tac
    let w := short (thin 40 0x8da02134602a24c0c37401789f0141c329cebe591d215d3c52860f454a0fe548749527ba2b0812534894aca741429fb2bcbaa53c648ab1fd95067e2870bb2b40ecac0841488be95a8365744ef0340ad4380ea8c7b5548fdeabc09d4942bab70ab50908ea140bd4b3d2a8203950cf32a5c1f541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7941 : ℕ := Short.expand stream stride rawCell9561
noncomputable def rawCell9562 : ℕ := by
  run_tac
    let w := short (thin 10 0x224c01aea94e85d97207654e68ead28c55a508aaa7a5568072a09e6541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7942 : ℕ := Short.expand stream stride rawCell9562
noncomputable def rawCell9563 : ℕ := by
  run_tac
    let w := short (thin 35 0x88e00a6f80e4d1804893036dd005a27c06870cb53af9547485281e8aabdd15822528a9d050a7eca9aea9491922b07f65459f8aa42eca203b29821051a2fa55a0d94b13bc0f34756204eada15d53855aa8a31561422a8c21d4e423a9702f52cf4aae00e541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7943 : ℕ := Short.expand stream stride rawCell9563
noncomputable def rawCell9564 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 6994)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7944 : ℕ := Short.expand stream stride rawCell9564
noncomputable def rawCell9565 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3388)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7945 : ℕ := Short.expand stream stride rawCell9565
noncomputable def rawCell9566 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3389)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7946 : ℕ := Short.expand stream stride rawCell9566
noncomputable def rawCell9567 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3390)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7947 : ℕ := Short.expand stream stride rawCell9567
noncomputable def rawCell9568 : ℕ := by
  run_tac
    let w := short (thin 10 0x268c01cfd94e1922b27f654e266ad49d55a93faab08756908ea0c0bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7948 : ℕ := Short.expand stream stride rawCell9568
noncomputable def rawCell9569 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3392)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7949 : ℕ := Short.expand stream stride rawCell9569
noncomputable def rawCell9570 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3393)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7950 : ℕ := Short.expand stream stride rawCell9570
noncomputable def rawCell9571 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3394)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7951 : ℕ := Short.expand stream stride rawCell9571
noncomputable def rawCell9572 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3395)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7952 : ℕ := Short.expand stream stride rawCell9572
noncomputable def rawCell9573 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3396)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7953 : ℕ := Short.expand stream stride rawCell9573
noncomputable def rawCell9574 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3397)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7954 : ℕ := Short.expand stream stride rawCell9574
noncomputable def rawCell9575 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3398)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7955 : ℕ := Short.expand stream stride rawCell9575
noncomputable def rawCell9576 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3399)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7956 : ℕ := Short.expand stream stride rawCell9576
noncomputable def rawCell9577 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3400)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7957 : ℕ := Short.expand stream stride rawCell9577
noncomputable def rawCell9578 : ℕ := by
  run_tac
    let w := short (thin 10 0x28a401a7414e5a62b31da54e63aad215d5a855aab0e156a1fea08c3601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7958 : ℕ := Short.expand stream stride rawCell9578
noncomputable def rawCell9579 : ℕ := by
  run_tac
    let w := short (thin 10 0x25b00191294e93d2b2b4c54e506ad409d5a42baaa2e186a1c2a0c3fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7959 : ℕ := Short.expand stream stride rawCell9579
noncomputable def rawCell9580 : ℕ := by
  run_tac
    let w := short (thin 28 0x5b601137c01687c0e4b6009a290253df2d5464a53dd14f4092b044a5353a0ad0a1a0729628aa5e50a4f4ab2d314d8ed29a79b862506abcc754f813a9285754e156a9c1055b448aa70a95505c302c38541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7960 : ℕ := Short.expand stream stride rawCell9580
noncomputable def rawCell9581 : ℕ := by
  run_tac
    let w := short (thin 40 0xa2a02137c02a87c0c4b6017a29014b1729e7be59329a1d3a4286a3254905ca4ac71529542b059083597d0cb06a027ba2bc81253c894ab27415014340652c5354bcac49e9485a629b1da574f3703463d438dca8d28354a63aab918e09993ab648b8090aea142ad4b820a8289150e152a58b8601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7961 : ℕ := Short.expand stream stride rawCell9581
noncomputable def rawCell9582 : ℕ := by
  run_tac
    let w := short (thin 10 0x287c01a0494e2962b2a5e54ccdb0d1ed55a3f7aab041569122a0c2a541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7962 : ℕ := Short.expand stream stride rawCell9582
noncomputable def rawCell9583 : ℕ := by
  run_tac
    let w := short (thin 35 0xb6c0082325e4df004a1f0372d805a8a406ac5cb59ef954ca6829464aacaa15865f40ac1a809ee8a9a049492252b09d054450d0a14b14252f29927a519698a5c7694b3cdc0e66d8608c70dcc9d53245c287b5560fdea8c09d4e42ba970ab52e082ae224541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7963 : ℕ := Short.expand stream stride rawCell9583
noncomputable def rawCell9584 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3407)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7964 : ℕ := Short.expand stream stride rawCell9584
noncomputable def rawCell9585 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3408)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7965 : ℕ := Short.expand stream stride rawCell9585
noncomputable def rawCell9586 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3409)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7966 : ℕ := Short.expand stream stride rawCell9586
noncomputable def rawCell9587 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3410)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7967 : ℕ := Short.expand stream stride rawCell9587
noncomputable def rawCell9588 : ℕ := by
  run_tac
    let w := short (thin 10 0x26f801bdd14e2252b29d054e186ad40ad5a80eaab0275690aea0c2ad41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7968 : ℕ := Short.expand stream stride rawCell9588
noncomputable def rawCell9589 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3411)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7969 : ℕ := Short.expand stream stride rawCell9589
noncomputable def rawCell9590 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3412)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7970 : ℕ := Short.expand stream stride rawCell9590
noncomputable def rawCell9591 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3413)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7971 : ℕ := Short.expand stream stride rawCell9591
noncomputable def rawCell9592 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3414)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7972 : ℕ := Short.expand stream stride rawCell9592
noncomputable def rawCell9593 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7973 : ℕ := Short.expand stream stride rawCell9593
noncomputable def rawCell9594 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3416)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7974 : ℕ := Short.expand stream stride rawCell9594
noncomputable def rawCell9595 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3417)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7975 : ℕ := Short.expand stream stride rawCell9595
noncomputable def rawCell9596 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3418)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7976 : ℕ := Short.expand stream stride rawCell9596
noncomputable def rawCell9597 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3419)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7977 : ℕ := Short.expand stream stride rawCell9597
noncomputable def rawCell9598 : ℕ := by
  run_tac
    let w := short (thin 10 0x23251caa14e65f432c1a84e04f0d463d5a8dcaaa46386a64ea0922e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7978 : ℕ := Short.expand stream stride rawCell9598
noncomputable def rawCell9599 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3421)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7979 : ℕ := Short.expand stream stride rawCell9599
noncomputable def rawCell9600 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3422)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7980 : ℕ := Short.expand stream stride rawCell9600
noncomputable def rawCell9601 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3423)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7981 : ℕ := Short.expand stream stride rawCell9601
noncomputable def rawCell9602 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3715)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7982 : ℕ := Short.expand stream stride rawCell9602
noncomputable def rawCell9603 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3424)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7983 : ℕ := Short.expand stream stride rawCell9603
noncomputable def rawCell9604 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3425)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7984 : ℕ := Short.expand stream stride rawCell9604
noncomputable def rawCell9605 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3426)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7985 : ℕ := Short.expand stream stride rawCell9605
noncomputable def rawCell9606 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3427)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7986 : ℕ := Short.expand stream stride rawCell9606
noncomputable def rawCell9607 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3428)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7987 : ℕ := Short.expand stream stride rawCell9607
noncomputable def rawCell9608 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3429)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7988 : ℕ := Short.expand stream stride rawCell9608
noncomputable def rawCell9609 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3430)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7989 : ℕ := Short.expand stream stride rawCell9609
noncomputable def rawCell9610 : ℕ := by
  run_tac
    let w := short (thin 10 0x26f001a4e14e1bb2b2fca54c4aaad04bd5a53faaa96556946ea0c83d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7990 : ℕ := Short.expand stream stride rawCell9610
noncomputable def rawCell9611 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e7c01c764ae1412b237654d9a45d000d5a097aaa9075692caa0a8dd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7991 : ℕ := Short.expand stream stride rawCell9611
noncomputable def rawCell9612 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c8401c3fcae1502b228254d7205d023d5a001aaa95156920ea0a59541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7992 : ℕ := Short.expand stream stride rawCell9612
noncomputable def rawCell9613 : ℕ := by
  run_tac
    let w := short (thin 10 0x210c0186714e4a12b22a054ea285d20455a047aab0795692a2a0a41d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7993 : ℕ := Short.expand stream stride rawCell9613
noncomputable def rawCell9614 : ℕ := by
  run_tac
    let w := short (thin 28 0x318010e1c015c500e4218097210252d72d5518a505794f84c97019c5361fe5d20994710c28b0ad289284ab0a814d14129b5262e2a285bae40af408a9208f54c006a9a0c55b052aa60475520f2a2a54541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7994 : ℕ := Short.expand stream stride rawCell9614
noncomputable def rawCell9615 : ℕ := by
  run_tac
    let w := short (thin 40 0x958020e1c029c500c4218177210146e129e5ae5927615d55e286a8c54a330a4ac495280397101d2b4230acc3bca20af2bd0992bc338ab43fcb041328621853615a5c25094815029a282576a4c5353b0a35ac14d5142c97205b9f7549a9117751028811ea1000d4b418a820a550c08ea5c1e541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7995 : ℕ := Short.expand stream stride rawCell9615
noncomputable def rawCell9616 : ℕ := by
  run_tac
    let w := short (thin 10 0x23cc0189f14e8f49728ae54c4eead3608ba160aaa047568282a0aa3541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7996 : ℕ := Short.expand stream stride rawCell9616
noncomputable def rawCell9617 : ℕ := by
  run_tac
    let w := short (thin 10 0x195001af34ae8569731e92cdb085d3050ba6c116a0a556808ea0850541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7997 : ℕ := Short.expand stream stride rawCell9617
noncomputable def rawCell9618 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c5001c264ae10c2b30ad2cc0faad00fd5a60a16a83156814aa0811d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7998 : ℕ := Short.expand stream stride rawCell9618
noncomputable def rawCell9619 : ℕ := by
  run_tac
    let w := short (thin 28 0x262010bc4015f240e38a009654024cc92d5b70a506b94f0b42b10992b579a5d37e94741328a268508430ab42b4ad8f495ac0a2e00faabb610af01fa92c142cdb0459bbad5b38baa623b551062a2829541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t7999 : ℕ := Short.expand stream stride rawCell9619
private noncomputable def wireM78R28S0 : ℕ × ℕ := ⟨(t3009 + ((t3010 + ((t4667 + ((t3012 + ((t3013 + ((t3403 + ((t4668 + ((t3014 + ((t4669 + ((t3033 + ((t4670 + ((t3046 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7860 + ((t7861 + ((t7862 + ((t7864 + ((t7865 + ((t7866 + ((t7867 + ((t7868 + ((t7869 + ((t7888 + ((t7889 + ((t7902 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM78R28S0 : Bundle.Follows s 35184372088832 wireM78R28S0.1 wireM78R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM78R28S1 : ℕ × ℕ := ⟨(t3047 + ((t4672 + ((t3055 + ((t3056 + ((t3057 + ((t3059 + ((t3060 + ((t3061 + ((t3062 + ((t4673 + ((t3063 + ((t3064 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7903 + ((t7904 + ((t7911 + ((t7912 + ((t7913 + ((t7915 + ((t7916 + ((t7917 + ((t7918 + ((t7919 + ((t7920 + ((t7921 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM78R28S1 : Bundle.Follows s 35184372088832 wireM78R28S1.1 wireM78R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM78R28S2 : ℕ × ℕ := ⟨(t4674 + ((t4675 + ((t3074 + ((t3075 + ((t3083 + ((t3084 + ((t3085 + ((t3087 + ((t3088 + ((t3089 + ((t3090 + ((t3091 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7922 + ((t7923 + ((t7936 + ((t7937 + ((t7945 + ((t7946 + ((t7947 + ((t7949 + ((t7950 + ((t7951 + ((t7952 + ((t7953 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM78R28S2 : Bundle.Follows s 35184372088832 wireM78R28S2.1 wireM78R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM78R28S3 : ℕ × ℕ := ⟨(t3092 + ((t3093 + ((t3094 + ((t3095 + ((t3102 + ((t3103 + ((t3104 + ((t3105 + ((t3106 + ((t3107 + ((t3108 + ((t3109 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7954 + ((t7955 + ((t7956 + ((t7957 + ((t7964 + ((t7965 + ((t7966 + ((t7967 + ((t7969 + ((t7970 + ((t7971 + ((t7972 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM78R28S3 : Bundle.Follows s 35184372088832 wireM78R28S3.1 wireM78R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM78R28S4 : ℕ × ℕ := ⟨(t3110 + ((t3111 + ((t3112 + ((t3113 + ((t3114 + ((t3116 + ((t3117 + ((t3118 + ((t3409 + ((t3119 + ((t3120 + ((t3121 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7973 + ((t7974 + ((t7975 + ((t7976 + ((t7977 + ((t7979 + ((t7980 + ((t7981 + ((t7982 + ((t7983 + ((t7984 + ((t7985 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM78R28S4 : Bundle.Follows s 35184372088832 wireM78R28S4.1 wireM78R28S4.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM78R28S5 : ℕ × ℕ := ⟨(t3122 + ((t3123 + ((t3124 + ((t3125 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t7986 + ((t7987 + ((t7988 + ((t7989 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM78R28S5 : Bundle.Follows s 35184372088832 wireM78R28S5.1 wireM78R28S5.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM78R12S0 : ℕ × ℕ := ⟨(t5753 + ((t5763 + (0 <<< 5)) <<< 5)), (t7935 + ((t7944 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM78R12S0 : Bundle.Follows s 1048576 wireM78R12S0.1 wireM78R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

lemma q7856 : Good s t7856 := shift hs t7856 70368744275968 0x6400074e50008000afd0057d70005000a7f0057fa001c00090400583a0009000a2300585e00120015a300323f0015001f30003192000a002745003290000f0024b30031f4001800205d003202000d0022f3003204001a0024db0032a90007001c4a00321e0005001f5e0032480002001d1700333300160019d40032ea000d001fdf0033b6000d00641b0016ab0018005d4f0012d80017005d8500130d000f0064800017b800090060fb0013d100130064a30017f600130060fa0017f4001b005dbe0013bb0013006142001826001400636400235e0005005fe1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7857 : Good s t7857 := shift hs t7857 70368744275968 0xa4600587b0010000afd0057d7000a000a7f0057fa001800090400583a0017000a2300585e000a000fb800349f00070015a300323f0012001c770031ac001d0022060031a80003001f3000319200120019bf0031cd0009001b760031ba00120022c40031a60018001ed20031a5000d0019740031db0019001c010031f90002002745003290001e0024b30031f4000f00205d00320200160022f300320400100024db0032a90003001c4a00321e000d001f5e0032480018001d1700333300080019d40032ea000d001fdf0033b6001d00641b0016ab00060060c600127c00030060c50012fc0006005d4f0012d80012005d8500130d0017005fa1001a5b0009005c1a0015e2001b005f96001a8900020060fb0013d100020064a30017f6000b0060fa0017f40001005dbe0013bb0003006142001826000b00636400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7858 : Good s t7858 := shift hs t7858 70368744276992 0xa7f0074e500030024b30057d7000e001c4a00583a0019001f5e00585e00130061ae0031a5001a0061d5003202001a00621500320400150060fa003333001a005dbe0032ea00010061420033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7859 : Good s t7859 := shift hs t7859 70368744275968 0x6400074e500020009f10057e4001c000afd0057d70004000a7f0057fa001b00090400583a0016000a2300585e000d000fb800349f00150015a300323f000a001c770031ac000a001f3000319200150022c40031a600180019740031db0005001c010031f9000200274500329000130024b30031f4000900205d00320200180022f300320400110024db0032a90014001c4a00321e0002001f5e003248000c001d1700333300060019d40032ea000b001fdf0033b6000b00641b0016ab00070061ae0016fc0018005fa1001a5b001b005c1a0015e20013005f96001a8900140061d500139a001800621500139700110064800017b8000e0060fb0013d1000b0064a30017f6000b0060fa0017f4001c005dbe0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7860 : Good s t7860 := Bundle.recover ready fiveMask_ok wiredM78R28S0 0 (by decide) t7860 q3009 (by decide +kernel) (by decide +kernel)
lemma q7861 : Good s t7861 := Bundle.recover ready fiveMask_ok wiredM78R28S0 5 (by decide) t7861 q3010 (by decide +kernel) (by decide +kernel)
lemma q7862 : Good s t7862 := Bundle.recover ready fiveMask_ok wiredM78R28S0 10 (by decide) t7862 q4667 (by decide +kernel) (by decide +kernel)
lemma q7863 : Good s t7863 := shift hs t7863 70368744308736 0xafd0074e500030027450057d7000e00205d00583a00190022f300585e00130061d30031a5001a00657f003202001a00654a0032040015006480003333001a0060fb0032ea00010064a30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7864 : Good s t7864 := Bundle.recover ready fiveMask_ok wiredM78R28S0 15 (by decide) t7864 q3012 (by decide +kernel) (by decide +kernel)
lemma q7865 : Good s t7865 := Bundle.recover ready fiveMask_ok wiredM78R28S0 20 (by decide) t7865 q3013 (by decide +kernel) (by decide +kernel)
lemma q7866 : Good s t7866 := Bundle.recover ready fiveMask_ok wiredM78R28S0 25 (by decide) t7866 q3403 (by decide +kernel) (by decide +kernel)
lemma q7867 : Good s t7867 := Bundle.recover ready fiveMask_ok wiredM78R28S0 30 (by decide) t7867 q4668 (by decide +kernel) (by decide +kernel)
lemma q7868 : Good s t7868 := Bundle.recover ready fiveMask_ok wiredM78R28S0 35 (by decide) t7868 q3014 (by decide +kernel) (by decide +kernel)
lemma q7869 : Good s t7869 := Bundle.recover ready fiveMask_ok wiredM78R28S0 40 (by decide) t7869 q4669 (by decide +kernel) (by decide +kernel)
lemma q7870 : Good s t7870 := shift hs t7870 70368745226243 0x9e70074e500030019fd0057d7000e001a8500583a0019001e5600585e0013005eab0031a5001a005b0c003202001a005ec10032040015005f19003333001a005f110032ea00010062c40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7871 : Good s t7871 := shift hs t7871 70368745226274 0x8080074e500030013f50057d7000e001a4300583a0019001a8500585e0013005a9b0031a5001a005ac4003202001a005b0c0032040015005edc003333001a005f190032ea0001005f110033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7872 : Good s t7872 := shift hs t7872 70368745226305 0x7fc0074e500030013b20057d7000e001a3b00583a0019001a4300585e0013005ad90031a5001a005aa1003202001a005ac40032040015005edd003333001a005edc0032ea0001005f190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7873 : Good s t7873 := shift hs t7873 70368745226336 0x8f90074e500030017160057d7000e001df600583a0019001a3b00585e0013005ead0031a5001a005ec2003202001a005aa100320400150062b6003333001a005edd0032ea0001005edc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7874 : Good s t7874 := shift hs t7874 70368745226304 0x3700074e500080006d30057d700050006c80057fa001c0008f900583a00090007fc00585e001200113a00323f00150012da003192000a0016be003290000f0012ff0031f40018001716003202000d0013b2003204001a0017680032a9000700171800321e00050013a90032480002001df60033330016001a3b0032ea000d001a430033b6000d005e6e0016ab0018005ead0012d80017005ad900130d000f005ec20017b80009005aa10013d10013005ac40017f60013005e930017f4001b005a940013bb0013005aec00182600140062b600235e0005005edd001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7875 : Good s t7875 := shift hs t7875 70368745226304 0x6df00587b00100006d30057d7000a0006c80057fa00180008f900583a00170007fc00585e000a000cbd00349f000700113a00323f00120017d20031ac001d0012cf0031a800030012da00319200120016230031cd00090013430031ba001200169f0031a600180016d70031a5000d001dc40031db0019001a110031f900020016be003290001e0012ff0031f4000f00171600320200160013b200320400100017680032a9000300171800321e000d0013a90032480018001df60033330008001a3b0032ea000d001a430033b6001d005e6e0016ab0006005e9900127c0003005a890012fc0006005ead0012d80012005ad900130d00170062a3001a5b0009005ef30015e2001b005ee7001a890002005aa10013d10002005ac40017f6000b005e930017f40001005a940013bb0003005aec001826000b0062b600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7876 : Good s t7876 := shift hs t7876 70368745227266 0x8cc0074e500030015db0057d7000e0013d600583a0019001a1a00585e0013005eb40031a5001a00567d003202001a005a780032040015005aec003333001a005ad30032ea0001005ee60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7877 : Good s t7877 := shift hs t7877 70368745227297 0x5b80074e500030010450057d7000e0013a900583a00190013d600585e0013005ae10031a5001a005670003202001a00567d0032040015005a94003333001a005aec0032ea0001005ad30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7878 : Good s t7878 := shift hs t7878 70368745227328 0x6c80074e500030012ff0057d7000e00171800583a00190013a900585e0013005ea90031a5001a005a95003202001a0056700032040015005e93003333001a005a940032ea0001005aec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7879 : Good s t7879 := shift hs t7879 70368745227296 0x2810074e5000800058b0057d700050007370057fa001c0006c800583a00090005b800585e0012000ecf00323f0015001340003192000a001545003290000f0015530031f400180012ff003202000d001045003204001a0019860032a9000700176800321e0005001655003248000200171800333300160013a90032ea000d0013d60033b6000d005a350016ab0018005ea90012d80017005ae100130d000f005a950017b800090056700013d1001300567d0017f60013005fdc0017f4001b005c020013bb0013005af00018260014005e9300235e0005005a94001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7880 : Good s t7880 := shift hs t7880 70368745227296 0x5d500587b001000058b0057d7000a0007370057fa00180006c800583a00170005b800585e000a000bbf00349f0007000ecf00323f00120013d90031ac001d0010320031a8000300134000319200120012da0031cd00090010ba0031ba00120013290031a600180017040031a5000d0016d70031db001900139c0031f90002001545003290001e0015530031f4000f0012ff003202001600104500320400100019860032a9000300176800321e000d001655003248001800171800333300080013a90032ea000d0013d60033b6001d005a350016ab0006005a2d00127c00030056770012fc0006005ea90012d80012005ae100130d0017005ead001a5b0009005ad90015e2001b005a9b001a8900020056700013d1000200567d0017f6000b005fdc0017f40001005c020013bb0003005af0001826000b005e9300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7881 : Good s t7881 := shift hs t7881 70368745228289 0x8d60074e500030018320057d7000e00165500583a0019001a0700585e00130060170031a5001a0057c9003202001a005bc00032040015005c02003333001a005af00032ea0001005ed50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7882 : Good s t7882 := shift hs t7882 70368745228320 0x7370074e500030015530057d7000e00176800583a001900165500585e001300601a0031a5001a005bce003202001a0057c90032040015005fdc003333001a005c020032ea0001005af00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7883 : Good s t7883 := shift hs t7883 70368745228288 0x4b30074e500080008fa0057d70005000a260057fa001c00073700583a00090008d600585e0012000f3700323f0015001afc003192000a001f1f003290000f001ee50031f40018001553003202000d001832003204001a0023100032a9000700198600321e0005001c57003248000200176800333300160016550032ea000d001a070033b6000d005ffe0016ab001800601a0012d8001700601700130d000f005bce0017b800090057c90013d10013005bc00017f600130060400017f4001b005d1a0013bb001300603a0018260014005fdc00235e0005005c02001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7884 : Good s t7884 := shift hs t7884 70368745228288 0x8d900587b00100008fa0057d7000a000a260057fa001800073700583a00170008d600585e000a000bef00349f0007000f3700323f0012001af70031ac001d0017d50031a80003001afc00319200120013400031cd00090016f40031ba0012001c150031a600180022090031a5000d0017040031db0019001a0c0031f90002001f1f003290001e001ee50031f4000f001553003202001600183200320400100023100032a9000300198600321e000d001c57003248001800176800333300080016550032ea000d001a070033b6001d005ffe0016ab0006005b6100127c0003005b820012fc000600601a0012d8001200601700130d0017005ea9001a5b0009005ae10015e2001b005eb4001a8900020057c90013d10002005bc00017f6000b0060400017f40001005d1a0013bb000300603a001826000b005fdc00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7885 : Good s t7885 := shift hs t7885 70368745229312 0xa260074e50003001ee50057d7000e00198600583a0019001c5700585e001300645e0031a5001a005d86003202001a005db70032040015006040003333001a005d1a0032ea000100603a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7886 : Good s t7886 := shift hs t7886 70368745228288 0x4b30074e500020009df0057e4001c0008fa0057d70004000a260057fa001b00073700583a00160008d600585e000d000bef00349f0015000f3700323f000a001af70031ac000a001afc0031920015001c150031a600180017040031db0005001a0c0031f90002001f1f0032900013001ee50031f40009001553003202001800183200320400110023100032a9001400198600321e0002001c57003248000c00176800333300060016550032ea000b001a070033b6000b005ffe0016ab000700645e0016fc0018005ea9001a5b001b005ae10015e20013005eb4001a890014005d8600139a0018005db70013970011005bce0017b8000e0057c90013d1000b005bc00017f6000b0060400017f4001c005d1a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7887 : Good s t7887 := Quick.move hs ready readyGate6 t7887 q5753 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7888 : Good s t7888 := Bundle.recover ready fiveMask_ok wiredM78R28S0 45 (by decide) t7888 q3033 (by decide +kernel) (by decide +kernel)
lemma q7889 : Good s t7889 := Bundle.recover ready fiveMask_ok wiredM78R28S0 50 (by decide) t7889 q4670 (by decide +kernel) (by decide +kernel)
lemma q7890 : Good s t7890 := shift hs t7890 70368745259010 0x8bb0074e5000300198d0057d7000e0013f500583a00190019fd00585e0013005a270031a5001a005aa4003202001a005e8c0032040015005ac4003333001a005b0c0032ea0001005ec10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7891 : Good s t7891 := shift hs t7891 70368745259041 0x5ae0074e5000300136e0057d7000e0013b200583a00190013f500585e00130056770031a5001a005a7b003202001a005aa40032040015005aa1003333001a005ac40032ea0001005b0c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7892 : Good s t7892 := shift hs t7892 70368745259072 0x6d30074e500030016be0057d7000e00171600583a00190013b200585e0013005a2d0031a5001a005e9d003202001a005a7b0032040015005ec2003333001a005aa10032ea0001005ac40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7893 : Good s t7893 := shift hs t7893 70368745259040 0x27a0074e500080006e70057d7000500058b0057fa001c0006d300583a00090005ae00585e0012000eaa00323f0015001032003192000a001974003290000f0015450031f400180016be003202000d00136e003204001a0015530032a900070012ff00321e0005001045003248000200171600333300160013b20032ea000d0013f50033b6000d005e700016ab0018005a2d0012d8001700567700130d000f005e9d0017b80009005a7b0013d10013005aa40017f60013005a950017f4001b0056700013bb001300567d0018260014005ec200235e0005005aa1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7894 : Good s t7894 := shift hs t7894 70368745259040 0x5bb00587b00100006e70057d7000a00058b0057fa00180006d300583a00170005ae00585e000a000bc800349f0007000eaa00323f001200130b0031ac001d0014c70031a8000300103200319200120012cf0031cd00090010330031ba00120017290031a600180013290031a5000d00169f0031db001900138a0031f90002001974003290001e0015450031f4000f0016be003202001600136e00320400100015530032a900030012ff00321e000d001045003248001800171600333300080013b20032ea000d0013f50033b6001d005e700016ab0006005e9e00127c0003005a7e0012fc0006005a2d0012d8001200567700130d0017005e99001a5b0009005a890015e2001b005a8f001a890002005a7b0013d10002005aa40017f6000b005a950017f400010056700013bb000300567d001826000b005ec200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7895 : Good s t7895 := shift hs t7895 70368745260033 0x7b90074e500030018440057d7000e00104500583a00190015db00585e0013005b820031a5001a0057c0003202001a005ba20032040015005670003333001a00567d0032ea0001005a780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7896 : Good s t7896 := shift hs t7896 70368745260064 0x58b0074e500030015450057d7000e0012ff00583a001900104500585e0013005b610031a5001a005ba8003202001a0057c00032040015005a95003333001a0056700032ea000100567d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7897 : Good s t7897 := shift hs t7897 70368745260032 0x38a0074e500080008e20057d700050008fa0057fa001c00058b00583a00090007b900585e0012000d0500323f00150017d5003192000a001ed2003290000f001f1f0031f40018001545003202000d001844003204001a001ee50032a9000700155300321e000500183200324800020012ff00333300160010450032ea000d0015db0033b6000d005ef40016ab0018005b610012d80017005b8200130d000f005ba80017b800090057c00013d10013005ba20017f60013005bce0017f4001b0057c90013bb0013005bc00018260014005a9500235e0005005670001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7898 : Good s t7898 := shift hs t7898 70368745260032 0x7ef00587b00100008e20057d7000a0008fa0057fa001800058b00583a00170007b900585e000a000b6600349f0007000d0500323f00120016110031ac001d0018040031a800030017d500319200120010320031cd00090013860031ba0012001b6c0031a60018001c150031a5000d0013290031db00190015d20031f90002001ed2003290001e001f1f0031f4000f00154500320200160018440032040010001ee50032a9000300155300321e000d00183200324800180012ff00333300080010450032ea000d0015db0033b6001d005ef40016ab0006005b7300127c0003005b630012fc0006005b610012d80012005b8200130d0017005a2d001a5b00090056770015e2001b005a27001a8900020057c00013d10002005ba20017f6000b005bce0017f400010057c90013bb0003005bc0001826000b005a9500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7899 : Good s t7899 := shift hs t7899 70368745261056 0x8fa0074e50003001f1f0057d7000e00155300583a001900183200585e00130060970031a5001a005d7f003202001a005d590032040015005bce003333001a0057c90032ea0001005bc00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7900 : Good s t7900 := shift hs t7900 70368745260032 0x38a0074e500020008930057e4001c0008e20057d700040008fa0057fa001b00058b00583a00160007b900585e000d000b6600349f0015000d0500323f000a0016110031ac000a0017d50031920015001b6c0031a600180013290031db00050015d20031f90002001ed20032900013001f1f0031f4000900154500320200180018440032040011001ee50032a9001400155300321e0002001832003248000c0012ff00333300060010450032ea000b0015db0033b6000b005ef40016ab00070060970016fc0018005a2d001a5b001b0056770015e20013005a27001a890014005d7f00139a0018005d590013970011005ba80017b8000e0057c00013d1000b005ba20017f6000b005bce0017f4001c0057c90013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7901 : Good s t7901 := Quick.move hs ready readyGate9 t7901 q5753 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7902 : Good s t7902 := Bundle.recover ready fiveMask_ok wiredM78R28S0 55 (by decide) t7902 q3046 (by decide +kernel) (by decide +kernel)
lemma q7903 : Good s t7903 := Bundle.recover ready fiveMask_ok wiredM78R28S1 0 (by decide) t7903 q3047 (by decide +kernel) (by decide +kernel)
lemma q7904 : Good s t7904 := Bundle.recover ready fiveMask_ok wiredM78R28S1 5 (by decide) t7904 q4672 (by decide +kernel) (by decide +kernel)
lemma q7905 : Good s t7905 := shift hs t7905 70368745291777 0x8a90074e50003001c010057d7000e00136e00583a001900198d00585e0013005b630031a5001a005c1a003202001a005f960032040015005a7b003333001a005aa40032ea0001005e8c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7906 : Good s t7906 := shift hs t7906 70368745291808 0x6e70074e500030019740057d7000e0016be00583a001900136e00585e0013005b730031a5001a005fa1003202001a005c1a0032040015005e9d003333001a005a7b0032ea0001005aa40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7907 : Good s t7907 := shift hs t7907 70368745291776 0x4860074e500080009f10057d700050008e20057fa001c0006e700583a00090008a900585e001200104400323f0015001804003192000a0022c4003290000f001ed20031f40018001974003202000d001c01003204001a001f1f0032a9000700154500321e000500184400324800020016be003333001600136e0032ea000d00198d0033b6000d0062b00016ab0018005b730012d80017005b6300130d000f005fa10017b80009005c1a0013d10013005f960017f60013005ba80017f4001b0057c00013bb0013005ba20018260014005e9d00235e0005005a7b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7908 : Good s t7908 := shift hs t7908 70368745291776 0x8c300587b00100009f10057d7000a0008e20057fa00180006e700583a00170008a900585e000a000c0b00349f000700104400323f001200195c0031ac001d001c770031a8000300180400319200120014c70031cd000900169c0031ba0012001f920031a60018001b6c0031a5000d0017290031db00190019920031f900020022c4003290001e001ed20031f4000f0019740032020016001c010032040010001f1f0032a9000300154500321e000d00184400324800180016be003333000800136e0032ea000d00198d0033b6001d0062b00016ab0006005f9500127c0003005f9a0012fc0006005b730012d80012005b6300130d0017005e9e001a5b0009005a7e0015e2001b005e72001a890002005c1a0013d10002005f960017f6000b005ba80017f400010057c00013bb0003005ba2001826000b005e9d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7909 : Good s t7909 := shift hs t7909 70368745292800 0x8e20074e50003001ed20057d7000e00154500583a001900184400585e00130060900031a5001a005d4f003202001a005d850032040015005ba8003333001a0057c00032ea0001005ba20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7910 : Good s t7910 := shift hs t7910 70368745291776 0x4860074e500020009a30057e4001c0009f10057d700040008e20057fa001b0006e700583a00160008a900585e000d000c0b00349f001500104400323f000a00195c0031ac000a0018040031920015001f920031a600180017290031db00050019920031f900020022c40032900013001ed20031f400090019740032020018001c010032040011001f1f0032a9001400154500321e0002001844003248000c0016be003333000600136e0032ea000b00198d0033b6000b0062b00016ab00070060900016fc0018005e9e001a5b001b005a7e0015e20013005e72001a890014005d4f00139a0018005d850013970011005fa10017b8000e005c1a0013d1000b005f960017f6000b005ba80017f4001c0057c00013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7911 : Good s t7911 := Bundle.recover ready fiveMask_ok wiredM78R28S1 10 (by decide) t7911 q3055 (by decide +kernel) (by decide +kernel)
lemma q7912 : Good s t7912 := Bundle.recover ready fiveMask_ok wiredM78R28S1 15 (by decide) t7912 q3056 (by decide +kernel) (by decide +kernel)
lemma q7913 : Good s t7913 := Bundle.recover ready fiveMask_ok wiredM78R28S1 20 (by decide) t7913 q3057 (by decide +kernel) (by decide +kernel)
lemma q7914 : Good s t7914 := shift hs t7914 70368745324544 0x9f10074e500030022c40057d7000e00197400583a0019001c0100585e00130060770031a5001a0060c6003202001a0060c50032040015005fa1003333001a005c1a0032ea0001005f960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7915 : Good s t7915 := Bundle.recover ready fiveMask_ok wiredM78R28S1 25 (by decide) t7915 q3059 (by decide +kernel) (by decide +kernel)
noncomputable def cells148 : List ℕ := [rawCell9472, rawCell9473, rawCell9474, rawCell9475, rawCell9476, rawCell9477, rawCell9478, rawCell9479, rawCell9480, rawCell9481, rawCell9482, rawCell9483, rawCell9484, rawCell9485, rawCell9486, rawCell9487, rawCell9488, rawCell9489, rawCell9490, rawCell9491, rawCell9492, rawCell9493, rawCell9494, rawCell9495, rawCell9496, rawCell9497, rawCell9498, rawCell9499, rawCell9500, rawCell9501, rawCell9502, rawCell9503, rawCell9504, rawCell9505, rawCell9506, rawCell9507, rawCell9508, rawCell9509, rawCell9510, rawCell9511, rawCell9512, rawCell9513, rawCell9514, rawCell9515, rawCell9516, rawCell9517, rawCell9518, rawCell9519, rawCell9520, rawCell9521, rawCell9522, rawCell9523, rawCell9524, rawCell9525, rawCell9526, rawCell9527, rawCell9528, rawCell9529, rawCell9530, rawCell9531, rawCell9532, rawCell9533, rawCell9534, rawCell9535]
noncomputable def group148 : Short.Bucket s stream stride := ⟨cells148,by decide +kernel,directPush (x:=rawCell9472) (by decide +kernel) q7852 (directPush (x:=rawCell9473) (by decide +kernel) q7853 (directPush (x:=rawCell9474) (by decide +kernel) q7854 (directPush (x:=rawCell9475) (by decide +kernel) q7855 (directPush (x:=rawCell9476) (by decide +kernel) q7856 (directPush (x:=rawCell9477) (by decide +kernel) q7857 (directPush (x:=rawCell9478) (by decide +kernel) q7858 (directPush (x:=rawCell9479) (by decide +kernel) q7859 (directPush (x:=rawCell9480) (by decide +kernel) q7860 (directPush (x:=rawCell9481) (by decide +kernel) q7861 (directPush (x:=rawCell9482) (by decide +kernel) q7862 (directPush (x:=rawCell9483) (by decide +kernel) q7863 (directPush (x:=rawCell9484) (by decide +kernel) q7864 (directPush (x:=rawCell9485) (by decide +kernel) q7865 (directPush (x:=rawCell9486) (by decide +kernel) q7866 (directPush (x:=rawCell9487) (by decide +kernel) q7867 (directPush (x:=rawCell9488) (by decide +kernel) q7868 (directPush (x:=rawCell9489) (by decide +kernel) q7869 (directPush (x:=rawCell9490) (by decide +kernel) q7870 (directPush (x:=rawCell9491) (by decide +kernel) q7871 (directPush (x:=rawCell9492) (by decide +kernel) q7872 (directPush (x:=rawCell9493) (by decide +kernel) q7873 (directPush (x:=rawCell9494) (by decide +kernel) q7874 (directPush (x:=rawCell9495) (by decide +kernel) q7875 (directPush (x:=rawCell9496) (by decide +kernel) q7876 (directPush (x:=rawCell9497) (by decide +kernel) q7877 (directPush (x:=rawCell9498) (by decide +kernel) q7878 (directPush (x:=rawCell9499) (by decide +kernel) q7879 (directPush (x:=rawCell9500) (by decide +kernel) q7880 (directPush (x:=rawCell9501) (by decide +kernel) q7881 (directPush (x:=rawCell9502) (by decide +kernel) q7882 (directPush (x:=rawCell9503) (by decide +kernel) q7883 (directPush (x:=rawCell9504) (by decide +kernel) q7884 (directPush (x:=rawCell9505) (by decide +kernel) q7885 (directPush (x:=rawCell9506) (by decide +kernel) q7886 (directPush (x:=rawCell9507) (by decide +kernel) q7887 (directPush (x:=rawCell9508) (by decide +kernel) q7888 (directPush (x:=rawCell9509) (by decide +kernel) q7889 (directPush (x:=rawCell9510) (by decide +kernel) q7890 (directPush (x:=rawCell9511) (by decide +kernel) q7891 (directPush (x:=rawCell9512) (by decide +kernel) q7892 (directPush (x:=rawCell9513) (by decide +kernel) q7893 (directPush (x:=rawCell9514) (by decide +kernel) q7894 (directPush (x:=rawCell9515) (by decide +kernel) q7895 (directPush (x:=rawCell9516) (by decide +kernel) q7896 (directPush (x:=rawCell9517) (by decide +kernel) q7897 (directPush (x:=rawCell9518) (by decide +kernel) q7898 (directPush (x:=rawCell9519) (by decide +kernel) q7899 (directPush (x:=rawCell9520) (by decide +kernel) q7900 (directPush (x:=rawCell9521) (by decide +kernel) q7901 (directPush (x:=rawCell9522) (by decide +kernel) q7902 (directPush (x:=rawCell9523) (by decide +kernel) q7903 (directPush (x:=rawCell9524) (by decide +kernel) q7904 (directPush (x:=rawCell9525) (by decide +kernel) q7905 (directPush (x:=rawCell9526) (by decide +kernel) q7906 (directPush (x:=rawCell9527) (by decide +kernel) q7907 (directPush (x:=rawCell9528) (by decide +kernel) q7908 (directPush (x:=rawCell9529) (by decide +kernel) q7909 (directPush (x:=rawCell9530) (by decide +kernel) q7910 (directPush (x:=rawCell9531) (by decide +kernel) q7911 (directPush (x:=rawCell9532) (by decide +kernel) q7912 (directPush (x:=rawCell9533) (by decide +kernel) q7913 (directPush (x:=rawCell9534) (by decide +kernel) q7914 (directPush (x:=rawCell9535) (by decide +kernel) q7915 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7916 : Good s t7916 := Bundle.recover ready fiveMask_ok wiredM78R28S1 30 (by decide) t7916 q3060 (by decide +kernel) (by decide +kernel)
lemma q7917 : Good s t7917 := Bundle.recover ready fiveMask_ok wiredM78R28S1 35 (by decide) t7917 q3061 (by decide +kernel) (by decide +kernel)
lemma q7918 : Good s t7918 := Bundle.recover ready fiveMask_ok wiredM78R28S1 40 (by decide) t7918 q3062 (by decide +kernel) (by decide +kernel)
lemma q7919 : Good s t7919 := Bundle.recover ready fiveMask_ok wiredM78R28S1 45 (by decide) t7919 q4673 (by decide +kernel) (by decide +kernel)
lemma q7920 : Good s t7920 := Bundle.recover ready fiveMask_ok wiredM78R28S1 50 (by decide) t7920 q3063 (by decide +kernel) (by decide +kernel)
lemma q7921 : Good s t7921 := Bundle.recover ready fiveMask_ok wiredM78R28S1 55 (by decide) t7921 q3064 (by decide +kernel) (by decide +kernel)
lemma q7922 : Good s t7922 := Bundle.recover ready fiveMask_ok wiredM78R28S2 0 (by decide) t7922 q4674 (by decide +kernel) (by decide +kernel)
lemma q7923 : Good s t7923 := Bundle.recover ready fiveMask_ok wiredM78R28S2 5 (by decide) t7923 q4675 (by decide +kernel) (by decide +kernel)
lemma q7924 : Good s t7924 := shift hs t7924 70368746274818 0x9ed0074e500030019b20057d7000e001a1700583a0019001e2c00585e0013005eaf0031a5001a005a8f003202001a005e820032040015005ee7003333001a005ee10032ea00010062c30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7925 : Good s t7925 := shift hs t7925 70368746274849 0x7e10074e5000300138a0057d7000e001a1100583a0019001a1700585e0013005aa30031a5001a005a89003202001a005a8f0032040015005ef3003333001a005ee70032ea0001005ee10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7926 : Good s t7926 := shift hs t7926 70368746274880 0x8e50074e5000300169f0057d7000e001dc400583a0019001a1100585e0013005e7b0031a5001a005e99003202001a005a8900320400150062a3003333001a005ef30032ea0001005ee70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7927 : Good s t7927 := shift hs t7927 70368746274848 0x3850074e500080006e80057d700050006f10057fa001c0008e500583a00090007e100585e001200120800323f00150013d9003192000a001729003290000f0013290031f4001800169f003202000d00138a003204001a0017040032a900070016d700321e000500139c0032480002001dc40033330016001a110032ea000d001a170033b6000d005f220016ab0018005e7b0012d80017005aa300130d000f005e990017b80009005a890013d10013005a8f0017f60013005ead0017f4001b005ad90013bb0013005a9b00182600140062a300235e0005005ef3001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7928 : Good s t7928 := shift hs t7928 70368746274848 0x6fc00587b00100006e80057d7000a0006f10057fa00180008e500583a00170007e100585e000a000d5b00349f000700120800323f00120019ae0031ac001d00130b0031a800030013d900319200120017d20031cd000900151d0031ba00120017bc0031a6001800182d0031a5000d001ed40031db0019001b3d0031f90002001729003290001e0013290031f4000f00169f003202001600138a00320400100017040032a900030016d700321e000d00139c0032480018001dc40033330008001a110032ea000d001a170033b6001d005f220016ab0006005e6e00127c0003005a860012fc0006005e7b0012d80012005aa300130d0017006296001a5b0009005ecb0015e2001b005eda001a890002005a890013d10002005a8f0017f6000b005ead0017f40001005ad90013bb0003005a9b001826000b0062a300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7929 : Good s t7929 := shift hs t7929 70368746275841 0x8cd0074e500030015d20057d7000e00139c00583a001900194800585e0013005f340031a5001a005677003202001a005a270032040015005ad9003333001a005a9b0032ea0001005eab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7930 : Good s t7930 := shift hs t7930 70368746275872 0x6f10074e500030013290057d7000e0016d700583a001900139c00585e0013005f260031a5001a005a2d003202001a0056770032040015005ead003333001a005ad90032ea0001005a9b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7931 : Good s t7931 := shift hs t7931 70368746275840 0x45d0074e500080008930057d700050009df0057fa001c0006f100583a00090008cd00585e0012000e9100323f0015001af7003192000a001b6c003290000f001c150031f40018001329003202000d0015d2003204001a0022090032a9000700170400321e0005001a0c00324800020016d7003333001600139c0032ea000d0019480033b6000d005ebc0016ab0018005f260012d80017005f3400130d000f005a2d0017b800090056770013d10013005a270017f60013005ea90017f4001b005ae10013bb0013005eb40018260014005ead00235e0005005ad9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7932 : Good s t7932 := shift hs t7932 70368746275840 0x8e600587b00100008930057d7000a0009df0057fa00180006f100583a00170008cd00585e000a000bce00349f0007000e9100323f0012001ab00031ac001d0016110031a80003001af700319200120013d90031cd000900166f0031ba00120019a00031a600180021a50031a5000d00182d0031db0019001ac60031f90002001b6c003290001e001c150031f4000f00132900320200160015d200320400100022090032a9000300170400321e000d001a0c00324800180016d7003333000800139c0032ea000d0019480033b6001d005ebc0016ab0006005a3500127c0003005a520012fc0006005f260012d80012005f3400130d0017005e7b001a5b0009005aa30015e2001b005eaf001a8900020056770013d10002005a270017f6000b005ea90017f40001005ae10013bb0003005eb4001826000b005ead00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7933 : Good s t7933 := shift hs t7933 70368746276864 0x9df0074e50003001c150057d7000e00170400583a0019001a0c00585e001300649f0031a5001a005b61003202001a005b820032040015005ea9003333001a005ae10032ea0001005eb40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7934 : Good s t7934 := shift hs t7934 70368746275840 0x45d0074e50002000a1f0057e4001c0008930057d700040009df0057fa001b0006f100583a00160008cd00585e000d000bce00349f0015000e9100323f000a001ab00031ac000a001af700319200150019a00031a6001800182d0031db0005001ac60031f90002001b6c0032900013001c150031f4000900132900320200180015d200320400110022090032a9001400170400321e0002001a0c003248000c0016d7003333000600139c0032ea000b0019480033b6000b005ebc0016ab000700649f0016fc0018005e7b001a5b001b005aa30015e20013005eaf001a890014005b6100139a0018005b820013970011005a2d0017b8000e0056770013d1000b005a270017f6000b005ea90017f4001c005ae10013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7935 : Good s t7935 := Bundle.recover ready fiveMask_ok wiredM78R12S0 0 (by decide) t7935 q5753 (by decide +kernel) (by decide +kernel)
lemma q7936 : Good s t7936 := Bundle.recover ready fiveMask_ok wiredM78R28S2 10 (by decide) t7936 q3074 (by decide +kernel) (by decide +kernel)
lemma q7937 : Good s t7937 := Bundle.recover ready fiveMask_ok wiredM78R28S2 15 (by decide) t7937 q3075 (by decide +kernel) (by decide +kernel)
lemma q7938 : Good s t7938 := shift hs t7938 70368746307585 0x89f0074e500030019920057d7000e00138a00583a00190019b200585e0013005a520031a5001a005a7e003202001a005e720032040015005a89003333001a005a8f0032ea0001005e820033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7939 : Good s t7939 := shift hs t7939 70368746307616 0x6e80074e500030017290057d7000e00169f00583a001900138a00585e0013005a350031a5001a005e9e003202001a005a7e0032040015005e99003333001a005a890032ea0001005a8f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7940 : Good s t7940 := shift hs t7940 70368746307584 0x4470074e500080009a30057d700050008930057fa001c0006e800583a000900089f00585e0012000e7b00323f0015001611003192000a001f92003290000f001b6c0031f40018001729003202000d001992003204001a001c150032a9000700132900321e00050015d2003248000200169f003333001600138a0032ea000d0019b20033b6000d0062610016ab0018005a350012d80017005a5200130d000f005e9e0017b80009005a7e0013d10013005e720017f60013005a2d0017f4001b0056770013bb0013005a270018260014005e9900235e0005005a89001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7941 : Good s t7941 := shift hs t7941 70368746307584 0x8da00587b00100009a30057d7000a0008930057fa00180006e800583a001700089f00585e000a000bad00349f0007000e7b00323f001200193b0031ac001d00195c0031a80003001611003192001200130b0031cd00090016800031ba0012001d510031a600180019a00031a5000d0017bc0031db0019001a7f0031f90002001f92003290001e001b6c0031f4000f00172900320200160019920032040010001c150032a9000300132900321e000d0015d2003248001800169f003333000800138a0032ea000d0019b20033b6001d0062610016ab0006005e7000127c0003005e690012fc0006005a350012d80012005a5200130d0017005e6e001a5b0009005a860015e2001b005eb0001a890002005a7e0013d10002005e720017f6000b005a2d0017f400010056770013bb0003005a27001826000b005e9900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7942 : Good s t7942 := shift hs t7942 70368746308608 0x8930074e50003001b6c0057d7000e00132900583a00190015d200585e0013005ffe0031a5001a005b73003202001a005b630032040015005a2d003333001a0056770032ea0001005a270033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7943 : Good s t7943 := shift hs t7943 70368746307584 0x4470074e500020009be0057e4001c0009a30057d700040008930057fa001b0006e800583a001600089f00585e000d000bad00349f0015000e7b00323f000a00193b0031ac000a0016110031920015001d510031a600180017bc0031db0005001a7f0031f90002001f920032900013001b6c0031f4000900172900320200180019920032040011001c150032a9001400132900321e00020015d2003248000c00169f003333000600138a0032ea000b0019b20033b6000b0062610016ab0007005ffe0016fc0018005e6e001a5b001b005a860015e20013005eb0001a890014005b7300139a0018005b630013970011005e9e0017b8000e005a7e0013d1000b005e720017f6000b005a2d0017f4001c0056770013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7944 : Good s t7944 := Bundle.recover ready fiveMask_ok wiredM78R12S0 5 (by decide) t7944 q5763 (by decide +kernel) (by decide +kernel)
lemma q7945 : Good s t7945 := Bundle.recover ready fiveMask_ok wiredM78R28S2 20 (by decide) t7945 q3083 (by decide +kernel) (by decide +kernel)
lemma q7946 : Good s t7946 := Bundle.recover ready fiveMask_ok wiredM78R28S2 25 (by decide) t7946 q3084 (by decide +kernel) (by decide +kernel)
lemma q7947 : Good s t7947 := Bundle.recover ready fiveMask_ok wiredM78R28S2 30 (by decide) t7947 q3085 (by decide +kernel) (by decide +kernel)
lemma q7948 : Good s t7948 := shift hs t7948 70368746340352 0x9a30074e50003001f920057d7000e00172900583a001900199200585e0013005ef40031a5001a005f95003202001a005f9a0032040015005e9e003333001a005a7e0032ea0001005e720033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7949 : Good s t7949 := Bundle.recover ready fiveMask_ok wiredM78R28S2 35 (by decide) t7949 q3087 (by decide +kernel) (by decide +kernel)
lemma q7950 : Good s t7950 := Bundle.recover ready fiveMask_ok wiredM78R28S2 40 (by decide) t7950 q3088 (by decide +kernel) (by decide +kernel)
lemma q7951 : Good s t7951 := Bundle.recover ready fiveMask_ok wiredM78R28S2 45 (by decide) t7951 q3089 (by decide +kernel) (by decide +kernel)
lemma q7952 : Good s t7952 := Bundle.recover ready fiveMask_ok wiredM78R28S2 50 (by decide) t7952 q3090 (by decide +kernel) (by decide +kernel)
lemma q7953 : Good s t7953 := Bundle.recover ready fiveMask_ok wiredM78R28S2 55 (by decide) t7953 q3091 (by decide +kernel) (by decide +kernel)
lemma q7954 : Good s t7954 := Bundle.recover ready fiveMask_ok wiredM78R28S3 0 (by decide) t7954 q3092 (by decide +kernel) (by decide +kernel)
lemma q7955 : Good s t7955 := Bundle.recover ready fiveMask_ok wiredM78R28S3 5 (by decide) t7955 q3093 (by decide +kernel) (by decide +kernel)
lemma q7956 : Good s t7956 := Bundle.recover ready fiveMask_ok wiredM78R28S3 10 (by decide) t7956 q3094 (by decide +kernel) (by decide +kernel)
lemma q7957 : Good s t7957 := Bundle.recover ready fiveMask_ok wiredM78R28S3 15 (by decide) t7957 q3095 (by decide +kernel) (by decide +kernel)
lemma q7958 : Good s t7958 := shift hs t7958 70368747323393 0xa290074e50003001a7f0057d7000e001b3d00583a0019001e8400585e0013005fe90031a5001a005a86003202001a005eb00032040015005ecb003333001a005eda0032ea00010062ac0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7959 : Good s t7959 := shift hs t7959 70368747323424 0x96c0074e500030017bc0057d7000e001ed400583a0019001b3d00585e0013005f9c0031a5001a005e6e003202001a005a860032040015006296003333001a005ecb0032ea0001005eda0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7960 : Good s t7960 := shift hs t7960 70368747323392 0x5b60074e500080009be0057d70005000a1f0057fa001c00096c00583a0009000a2900585e00120014bb00323f0015001ab0003192000a001d51003290000f0019a00031f400180017bc003202000d001a7f003204001a0021a50032a9000700182d00321e0005001ac60032480002001ed40033330016001b3d0032ea000d001e840033b6000d0064f30016ab0018005f9c0012d80017005fe900130d000f005e6e0017b80009005a860013d10013005eb00017f60013005e7b0017f4001b005aa30013bb0013005eaf001826001400629600235e0005005ecb001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7961 : Good s t7961 := shift hs t7961 70368747323392 0xa2a00587b00100009be0057d7000a000a1f0057fa001800096c00583a0017000a2900585e000a00105700349f00070014bb00323f00120026b50031ac001d00193b0031a80003001ab000319200120019ae0031cd0009001b250031ba0012001eeb0031a6001800232a0031a5000d0026c10031db001900266f0031f90002001d51003290001e0019a00031f4000f0017bc0032020016001a7f00320400100021a50032a9000300182d00321e000d001ac60032480018001ed40033330008001b3d0032ea000d001e840033b6001d0064f30016ab0006005f2200127c0003005f370012fc0006005f9c0012d80012005fe900130d0017006357001a5b0009005fee0015e2001b00636b001a890002005a860013d10002005eb00017f6000b005e7b0017f40001005aa30013bb0003005eaf001826000b00629600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7962 : Good s t7962 := shift hs t7962 70368747324416 0xa1f0074e500030019a00057d7000e00182d00583a0019001ac600585e001300645c0031a5001a005a35003202001a005a520032040015005e7b003333001a005aa30032ea0001005eaf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7963 : Good s t7963 := shift hs t7963 70368747323392 0x5b60074e50002000b580057e4001c0009be0057d70004000a1f0057fa001b00096c00583a0016000a2900585e000d00105700349f00150014bb00323f000a0026b50031ac000a001ab00031920015001eeb0031a600180026c10031db000500266f0031f90002001d5100329000130019a00031f400090017bc0032020018001a7f00320400110021a50032a9001400182d00321e0002001ac6003248000c001ed40033330006001b3d0032ea000b001e840033b6000b0064f30016ab000700645c0016fc0018006357001a5b001b005fee0015e2001300636b001a890014005a3500139a0018005a520013970011005e6e0017b8000e005a860013d1000b005eb00017f6000b005e7b0017f4001c005aa30013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7964 : Good s t7964 := Bundle.recover ready fiveMask_ok wiredM78R28S3 20 (by decide) t7964 q3102 (by decide +kernel) (by decide +kernel)
lemma q7965 : Good s t7965 := Bundle.recover ready fiveMask_ok wiredM78R28S3 25 (by decide) t7965 q3103 (by decide +kernel) (by decide +kernel)
lemma q7966 : Good s t7966 := Bundle.recover ready fiveMask_ok wiredM78R28S3 30 (by decide) t7966 q3104 (by decide +kernel) (by decide +kernel)
lemma q7967 : Good s t7967 := Bundle.recover ready fiveMask_ok wiredM78R28S3 35 (by decide) t7967 q3105 (by decide +kernel) (by decide +kernel)
lemma q7968 : Good s t7968 := shift hs t7968 70368747356160 0x9be0074e50003001d510057d7000e0017bc00583a0019001a7f00585e0013005ebc0031a5001a005e70003202001a005e690032040015005e6e003333001a005a860032ea0001005eb00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7969 : Good s t7969 := Bundle.recover ready fiveMask_ok wiredM78R28S3 40 (by decide) t7969 q3106 (by decide +kernel) (by decide +kernel)
lemma q7970 : Good s t7970 := Bundle.recover ready fiveMask_ok wiredM78R28S3 45 (by decide) t7970 q3107 (by decide +kernel) (by decide +kernel)
lemma q7971 : Good s t7971 := Bundle.recover ready fiveMask_ok wiredM78R28S3 50 (by decide) t7971 q3108 (by decide +kernel) (by decide +kernel)
lemma q7972 : Good s t7972 := Bundle.recover ready fiveMask_ok wiredM78R28S3 55 (by decide) t7972 q3109 (by decide +kernel) (by decide +kernel)
lemma q7973 : Good s t7973 := Bundle.recover ready fiveMask_ok wiredM78R28S4 0 (by decide) t7973 q3110 (by decide +kernel) (by decide +kernel)
lemma q7974 : Good s t7974 := Bundle.recover ready fiveMask_ok wiredM78R28S4 5 (by decide) t7974 q3111 (by decide +kernel) (by decide +kernel)
lemma q7975 : Good s t7975 := Bundle.recover ready fiveMask_ok wiredM78R28S4 10 (by decide) t7975 q3112 (by decide +kernel) (by decide +kernel)
lemma q7976 : Good s t7976 := Bundle.recover ready fiveMask_ok wiredM78R28S4 15 (by decide) t7976 q3113 (by decide +kernel) (by decide +kernel)
lemma q7977 : Good s t7977 := Bundle.recover ready fiveMask_ok wiredM78R28S4 20 (by decide) t7977 q3114 (by decide +kernel) (by decide +kernel)
lemma q7978 : Good s t7978 := shift hs t7978 70368748371968 0xb580074e50003001eeb0057d7000e0026c100583a001900266f00585e00130069390031a5001a005f22003202001a005f370032040015006357003333001a005fee0032ea000100636b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7979 : Good s t7979 := Bundle.recover ready fiveMask_ok wiredM78R28S4 25 (by decide) t7979 q3116 (by decide +kernel) (by decide +kernel)
noncomputable def cells149 : List ℕ := [rawCell9536, rawCell9537, rawCell9538, rawCell9539, rawCell9540, rawCell9541, rawCell9542, rawCell9543, rawCell9544, rawCell9545, rawCell9546, rawCell9547, rawCell9548, rawCell9549, rawCell9550, rawCell9551, rawCell9552, rawCell9553, rawCell9554, rawCell9555, rawCell9556, rawCell9557, rawCell9558, rawCell9559, rawCell9560, rawCell9561, rawCell9562, rawCell9563, rawCell9564, rawCell9565, rawCell9566, rawCell9567, rawCell9568, rawCell9569, rawCell9570, rawCell9571, rawCell9572, rawCell9573, rawCell9574, rawCell9575, rawCell9576, rawCell9577, rawCell9578, rawCell9579, rawCell9580, rawCell9581, rawCell9582, rawCell9583, rawCell9584, rawCell9585, rawCell9586, rawCell9587, rawCell9588, rawCell9589, rawCell9590, rawCell9591, rawCell9592, rawCell9593, rawCell9594, rawCell9595, rawCell9596, rawCell9597, rawCell9598, rawCell9599]
noncomputable def group149 : Short.Bucket s stream stride := ⟨cells149,by decide +kernel,directPush (x:=rawCell9536) (by decide +kernel) q7916 (directPush (x:=rawCell9537) (by decide +kernel) q7917 (directPush (x:=rawCell9538) (by decide +kernel) q7918 (directPush (x:=rawCell9539) (by decide +kernel) q7919 (directPush (x:=rawCell9540) (by decide +kernel) q7920 (directPush (x:=rawCell9541) (by decide +kernel) q7921 (directPush (x:=rawCell9542) (by decide +kernel) q7922 (directPush (x:=rawCell9543) (by decide +kernel) q7923 (directPush (x:=rawCell9544) (by decide +kernel) q7924 (directPush (x:=rawCell9545) (by decide +kernel) q7925 (directPush (x:=rawCell9546) (by decide +kernel) q7926 (directPush (x:=rawCell9547) (by decide +kernel) q7927 (directPush (x:=rawCell9548) (by decide +kernel) q7928 (directPush (x:=rawCell9549) (by decide +kernel) q7929 (directPush (x:=rawCell9550) (by decide +kernel) q7930 (directPush (x:=rawCell9551) (by decide +kernel) q7931 (directPush (x:=rawCell9552) (by decide +kernel) q7932 (directPush (x:=rawCell9553) (by decide +kernel) q7933 (directPush (x:=rawCell9554) (by decide +kernel) q7934 (directPush (x:=rawCell9555) (by decide +kernel) q7935 (directPush (x:=rawCell9556) (by decide +kernel) q7936 (directPush (x:=rawCell9557) (by decide +kernel) q7937 (directPush (x:=rawCell9558) (by decide +kernel) q7938 (directPush (x:=rawCell9559) (by decide +kernel) q7939 (directPush (x:=rawCell9560) (by decide +kernel) q7940 (directPush (x:=rawCell9561) (by decide +kernel) q7941 (directPush (x:=rawCell9562) (by decide +kernel) q7942 (directPush (x:=rawCell9563) (by decide +kernel) q7943 (directPush (x:=rawCell9564) (by decide +kernel) q7944 (directPush (x:=rawCell9565) (by decide +kernel) q7945 (directPush (x:=rawCell9566) (by decide +kernel) q7946 (directPush (x:=rawCell9567) (by decide +kernel) q7947 (directPush (x:=rawCell9568) (by decide +kernel) q7948 (directPush (x:=rawCell9569) (by decide +kernel) q7949 (directPush (x:=rawCell9570) (by decide +kernel) q7950 (directPush (x:=rawCell9571) (by decide +kernel) q7951 (directPush (x:=rawCell9572) (by decide +kernel) q7952 (directPush (x:=rawCell9573) (by decide +kernel) q7953 (directPush (x:=rawCell9574) (by decide +kernel) q7954 (directPush (x:=rawCell9575) (by decide +kernel) q7955 (directPush (x:=rawCell9576) (by decide +kernel) q7956 (directPush (x:=rawCell9577) (by decide +kernel) q7957 (directPush (x:=rawCell9578) (by decide +kernel) q7958 (directPush (x:=rawCell9579) (by decide +kernel) q7959 (directPush (x:=rawCell9580) (by decide +kernel) q7960 (directPush (x:=rawCell9581) (by decide +kernel) q7961 (directPush (x:=rawCell9582) (by decide +kernel) q7962 (directPush (x:=rawCell9583) (by decide +kernel) q7963 (directPush (x:=rawCell9584) (by decide +kernel) q7964 (directPush (x:=rawCell9585) (by decide +kernel) q7965 (directPush (x:=rawCell9586) (by decide +kernel) q7966 (directPush (x:=rawCell9587) (by decide +kernel) q7967 (directPush (x:=rawCell9588) (by decide +kernel) q7968 (directPush (x:=rawCell9589) (by decide +kernel) q7969 (directPush (x:=rawCell9590) (by decide +kernel) q7970 (directPush (x:=rawCell9591) (by decide +kernel) q7971 (directPush (x:=rawCell9592) (by decide +kernel) q7972 (directPush (x:=rawCell9593) (by decide +kernel) q7973 (directPush (x:=rawCell9594) (by decide +kernel) q7974 (directPush (x:=rawCell9595) (by decide +kernel) q7975 (directPush (x:=rawCell9596) (by decide +kernel) q7976 (directPush (x:=rawCell9597) (by decide +kernel) q7977 (directPush (x:=rawCell9598) (by decide +kernel) q7978 (directPush (x:=rawCell9599) (by decide +kernel) q7979 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q7980 : Good s t7980 := Bundle.recover ready fiveMask_ok wiredM78R28S4 30 (by decide) t7980 q3117 (by decide +kernel) (by decide +kernel)
lemma q7981 : Good s t7981 := Bundle.recover ready fiveMask_ok wiredM78R28S4 35 (by decide) t7981 q3118 (by decide +kernel) (by decide +kernel)
lemma q7982 : Good s t7982 := Bundle.recover ready fiveMask_ok wiredM78R28S4 40 (by decide) t7982 q3409 (by decide +kernel) (by decide +kernel)
lemma q7983 : Good s t7983 := Bundle.recover ready fiveMask_ok wiredM78R28S4 45 (by decide) t7983 q3119 (by decide +kernel) (by decide +kernel)
lemma q7984 : Good s t7984 := Bundle.recover ready fiveMask_ok wiredM78R28S4 50 (by decide) t7984 q3120 (by decide +kernel) (by decide +kernel)
lemma q7985 : Good s t7985 := Bundle.recover ready fiveMask_ok wiredM78R28S4 55 (by decide) t7985 q3121 (by decide +kernel) (by decide +kernel)
lemma q7986 : Good s t7986 := Bundle.recover ready fiveMask_ok wiredM78R28S5 0 (by decide) t7986 q3122 (by decide +kernel) (by decide +kernel)
lemma q7987 : Good s t7987 := Bundle.recover ready fiveMask_ok wiredM78R28S5 5 (by decide) t7987 q3123 (by decide +kernel) (by decide +kernel)
lemma q7988 : Good s t7988 := Bundle.recover ready fiveMask_ok wiredM78R28S5 10 (by decide) t7988 q3124 (by decide +kernel) (by decide +kernel)
lemma q7989 : Good s t7989 := Bundle.recover ready fiveMask_ok wiredM78R28S5 15 (by decide) t7989 q3125 (by decide +kernel) (by decide +kernel)
lemma q7990 : Good s t7990 := shift hs t7990 70368777732099 0x9bc0074e50003001a330057d7000e00175200583a0019001d7c00585e00130057850031a5001a0056f2003202001a005b9a0032040015005b0d003333001a005b760032ea0001005f620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7991 : Good s t7991 := shift hs t7991 70368777732130 0x79f0074e500030013b80057d7000e0016d800583a001900175200585e00130051f80031a5001a00565c003202001a0056f20032040015005ade003333001a005b0d0032ea0001005b760033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7992 : Good s t7992 := shift hs t7992 70368777732161 0x7210074e5000300134b0057d7000e0016e700583a00190016d800585e00130051570031a5001a0056a2003202001a00565c0032040015005b03003333001a005ade0032ea0001005b0d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7993 : Good s t7993 := shift hs t7993 70368777732192 0x8430074e500030016650057d7000e001a3800583a00190016e700585e00130056190031a5001a005a63003202001a0056a20032040015005e97003333001a005b030032ea0001005ade0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7994 : Good s t7994 := shift hs t7994 70368777732160 0x3180074e5000800070e0057d700050007140057fa001c00084300583a000900072100585e001200143700323f0015001add003192000a001646003290000f0013180031f40018001665003202000d00134b003204001a0019aa0032a900070016a300321e00050013220032480002001a3800333300160016e70032ea000d0016d80033b6000d0056220016ab00180056190012d8001700515700130d000f005a630017b800090056a20013d1001300565c0017f60013005a730017f4001b0056ad0013bb001300567e0018260014005e9700235e0005005b03001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7995 : Good s t7995 := shift hs t7995 70368777732160 0x95800587b001000070e0057d7000a0007140057fa001800084300583a001700072100585e000a000e3c00349f000700143700323f0012001a830031ac001d001af50031a80003001add0031920012001e630031cd0009001b200031ba00120012cf0031a600180012da0031a5000d0016230031db00190013430031f90002001646003290001e0013180031f4000f001665003202001600134b00320400100019aa0032a900030016a300321e000d0013220032480018001a3800333300080016e70032ea000d0016d80033b6001d0056220016ab000600560500127c000300513b0012fc00060056190012d8001200515700130d0017005a49001a5b00090056200015e2001b005617001a8900020056a20013d1000200565c0017f6000b005a730017f400010056ad0013bb000300567e001826000b005e9700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7996 : Good s t7996 := shift hs t7996 70368777733122 0x8f30074e500030016d50057d7000e0013c000583a00190019ee00585e00130057960031a5001a005250003202001a0057bb003204001500567e003333001a0056fb0032ea0001005ba10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7997 : Good s t7997 := shift hs t7997 70368777733153 0x6540074e500030010b20057d7000e00132200583a00190013c000585e00130052510031a5001a005199003202001a00525000320400150056ad003333001a00567e0032ea00010056fb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7998 : Good s t7998 := shift hs t7998 70368777733184 0x7140074e500030013180057d7000e0016a300583a001900132200585e00130056990031a5001a00567a003202001a0051990032040015005a73003333001a0056ad0032ea000100567e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q7999 : Good s t7999 := shift hs t7999 70368777733152 0x2620074e500080005e20057d700050007c90057fa001c00071400583a000900065400585e001200113000323f0015001c73003192000a00166e003290000f00164b0031f40018001318003202000d0010b2003204001a001c940032a900070019aa00321e00050016cb00324800020016a300333300160013220032ea000d0013c00033b6000d0051940016ab00180056990012d8001700525100130d000f00567a0017b800090051990013d100130052500017f60013005dd00017f4001b0059e60013bb00130057780018260014005a7300235e00050056ad001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
