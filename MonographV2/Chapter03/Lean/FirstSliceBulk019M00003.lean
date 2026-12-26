module
public import FirstSliceBulk019M00002
public import FirstSliceSwitch019D
public import FirstSliceBundle019
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell426 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t352 : ℕ := Short.expand stream stride rawCell426
def rawCell427 : ℕ := by
  run_tac
    let w := short (thin 10 0x882a1b3d6ae69fd72d19acd90e5d37a4ba6cc96a03a569d3250822941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t353 : ℕ := Short.expand stream stride rawCell427
def rawCell428 : ℕ := by
  run_tac
    let w := short (thin 10 0x19fb51b114ae6bc972d192ce52e5d2b2cba58f96b2e32e981e50d07ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t354 : ℕ := Short.expand stream stride rawCell428
def rawCell429 : ℕ := by
  run_tac
    let w := short (thin 10 0x297a51c6dcae9699733ab2ce09cad1c015a3662ab0e6568ff8a0c50141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t355 : ℕ := Short.expand stream stride rawCell429
def rawCell430 : ℕ := by
  run_tac
    let w := short (thin 10 0xc58a1c0c14e8a12b30f454d35b5d0e0eba1ded6a883ae895b50a276a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t356 : ℕ := Short.expand stream stride rawCell430
def rawCell431 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x301ec0360c9c1101a5004c088026f683003bba735a086b730a5f2d7101501400000000000000000,3), (0xaf081b8654dc2f16626104547000800500080000003a003860e83c000007001a007000001807701d,4), (0x4026dbd8fd18be4a6277d4a969867df1cb22e078f8bc8e8b73a6784700fe0000a23a56b9dc002c9,5), (0x580007aa300021ee77a121c938634c2ce84de4a159438c8caa36942aec4,6)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v74 : ℕ := Short.expand stream stride rawCell431
def rawCell432 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 299)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t357 : ℕ := Short.expand stream stride rawCell432
def rawCell433 : ℕ := by
  run_tac
    let w := short (thin 10 0xf80a1cd894ea592b26de84c8a35d16b6ba493d6a9d1ae93bf50b1fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t358 : ℕ := Short.expand stream stride rawCell433
def rawCell434 : ℕ := by
  run_tac
    let w := short (thin 10 0xf84a1c8514e36443333454c8335d24feba2efd6ac37ae937750a74ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t359 : ℕ := Short.expand stream stride rawCell434
def rawCell435 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7805f00a00880c06bc4014075021ad02600e84a2c243817465831a3141a01800000000000000000,3), (0xf0c86e9cbc1c977ead0505cf50006007000280000000001c80b01200001c00260050000008024809,4), (0x6f8b27e0237e00f412505b4af9f537b57576133b29e9853cf5b0cdbde80ae000084e9196c8e001cc,5), (0x65e5ae40006824e8006f7055d509b1315dc40de34ed9e1caac4cd9106642a9fd,6)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v75 : ℕ := Short.expand stream stride rawCell435
def rawCell436 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t360 : ℕ := Short.expand stream stride rawCell436
def rawCell437 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 175)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t361 : ℕ := Short.expand stream stride rawCell437
def rawCell438 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x241dc01e0e200901e770280668170e83a019cd4d87815c8207688d0a00103800000000000000000,3), (0x3e65ee5e94182601448000200000a00500000000000c006680500200000f000a005800001c0c9c01,4), (0xb248eee083c3e9896ba626559e0fd5a1000a35eb92817a78406548390000480006312f51ee000015,5), (0x9b2c000a5400000118800da66c929464209393cb0c08fa29564a12e151af9877b42,6)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v76 : ℕ := Short.expand stream stride rawCell438
def rawCell439 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t362 : ℕ := Short.expand stream stride rawCell439
def rawCell440 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t363 : ℕ := Short.expand stream stride rawCell440
def rawCell441 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 166)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t364 : ℕ := Short.expand stream stride rawCell441
def rawCell442 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2c0b701005e00c0637004813181f58832053cabce2f7070cb07373ef81104000000000000000000,3), (0xf3883b98e0002e0b5ae0000da000c00700010000002a00050020160000090004004c00001e042810,4), (0x2fbb2a8b2ca03da842ae2b076d5f22159d8921b9c81c24047b696a61200ab000040afcf00700015a,5), (0x386cd000214209ec00001af603601f4d7bdcc8676a5c31a96bd9131fd7e7124ab553148c2,6)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v77 : ℕ := Short.expand stream stride rawCell442
def rawCell443 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 286)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t365 : ℕ := Short.expand stream stride rawCell443
def rawCell444 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t366 : ℕ := Short.expand stream stride rawCell444
def rawCell445 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 290)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t367 : ℕ := Short.expand stream stride rawCell445
def rawCell446 : ℕ := by
  run_tac
    let w := short (thin 10 0x344a180ca0e6ec2b20f084cca75d1aaeba550d6a6ffae8dfb50ab06a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t368 : ℕ := Short.expand stream stride rawCell446
def rawCell447 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e8251b1b14e6b72b2dd854c1c75d1b9eba355d6a711ae8dff509bf6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t369 : ℕ := Short.expand stream stride rawCell447
def rawCell448 : ℕ := by
  run_tac
    let w := short (thin 10 0x2eca1d5b14e04e432d6e54cc6b5d2996ba373d6ab1bae8e23509bfea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t370 : ℕ := Short.expand stream stride rawCell448
def rawCell449 : ℕ := by
  run_tac
    let w := short (thin 28 0x7b095011a515c7e5e05d9497a09640285567125501720f5972b156c5358d8ad31814763528a3e25081390b35b94d6ec29aa1fae0c6b5b838eaf532d526e7accd575999c6bb0ddd66149ad1637529c46a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t371 : ℕ := Short.expand stream stride rawCell449
def rawCell450 : ℕ := by
  run_tac
    let w := short (thin 40 0x56596011a529c7e5c05d9577a0954cc329c050a91c015d33b2873892c8f18a4d274b2029430bb2536af4acb3814202e43cb2e53ead8ab31b150630286c6a5347c4ac0272086b729add857543f53289ea3343d4c635ac81c75baa16a93a9d766c1a88dcf511aaeab338d421bba8c29355ac6ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t372 : ℕ := Short.expand stream stride rawCell450
def rawCell451 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c7e51acb94e6352b23e254ccab5d197eba09ed6a671ae8377508526a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t373 : ℕ := Short.expand stream stride rawCell451
def rawCell452 : ℕ := by
  run_tac
    let w := short (thin 28 0x77c9500a451408cae38fca977f964d1f2d4ca4a554e14fa492b0b2e5358bcad53a14763028ac545098d4ab0f894d65229a9f3ae0cab5b9a16af32fd5213daccd2b599a5ebb0a5d666bdad0ce35286eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t374 : ℕ := Short.expand stream stride rawCell452
def rawCell453 : ℕ := by
  run_tac
    let w := short (thin 40 0x5339600a452808cac38fcb777f9545c529da3e5920a15d2fc28665254a71254cf8cb2a462b155e535764acb11942a9c2bd49253d65cab317950a74286c605358a8ac31a9481f129aca45753e753190ea3333d4c655ac8d0b5b98d6a9071d76653a8827b511a56ab34bd4214ba8cd7b5599c6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t375 : ℕ := Short.expand stream stride rawCell453
def rawCell454 : ℕ := by
  run_tac
    let w := short (thin 10 0x8ca1d2494e6302b2c5454d45f5d1936ba33fd6a697ae8297509af6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t376 : ℕ := Short.expand stream stride rawCell454
def rawCell455 : ℕ := by
  run_tac
    let w := short (thin 35 0xef9288108ae0291440232b6e3f2d9dfe569714b568f954828528ca4aad231585d928ac4650aa70a9d249495972b0c5e5469d0aa31814262a298c6a5187c4a5b2914b4f9d4ea2fae0c6b5d838eb3329d6864dae0cff58997eae09ed56695aacd2f5e052ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t377 : ℕ := Short.expand stream stride rawCell455
def rawCell456 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6c0dd0280dac0400ee705c15d03c2a80804e0c6dddc7f50d86ddeee1c0900400000000000000000,3), (0xeef8bad93d50a2ec1f1e039840012003000780000018006d80a83800000b0010004400002a05280d,4), (0x9f9223faa4aba0512dde5e5a6c5720259f66336b8a9456ed96510b538012300002ae912dc8c06743,5), (0xd6907c1da007400d800038000000ba48201b9f5e5d28c20783d6e22d1d4d75dd05f2c6e1c4d1f30d,6), (0x8307df704a,7)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v78 : ℕ := Short.expand stream stride rawCell456
def rawCell457 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 290)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t378 : ℕ := Short.expand stream stride rawCell457
def rawCell458 : ℕ := by
  run_tac
    let w := short (thin 10 0x1dfe51b1794e1f12b2ca454cd0b5d04f6ba34ad6a1bbae8293509b2ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t379 : ℕ := Short.expand stream stride rawCell458
def rawCell459 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x380c18200a980304c4906c1cf014e48340aeb5dbd94847a97792515280307000000000000000000,3), (0x5a329300d5e010e1bd80001330006007400e00000012005ca0f03a0000170018006c00002c0ad417,4), (0xace6772d6e7a76336fe6ac030f7ca2da805f7432e04f43da2a25e99b40b8000029e05cad5305def,5), (0x782a009ee004000168004a8000000ae023e58106de213773053024b40409a603e3803ea9da80d370,6), (0x3bd15c733f4e9b,7)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v79 : ℕ := Short.expand stream stride rawCell459
def rawCell460 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t380 : ℕ := Short.expand stream stride rawCell460
def rawCell461 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t381 : ℕ := Short.expand stream stride rawCell461
def rawCell462 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x140f382004481c0659e03c110012858220dfa126faa765f5d579c79e00006000000000000000000,3), (0x532043d92ce00f9d21e80316d0036003400480000030003220302a0000050018003000001c0b3007,4), (0xb85ba2980f6ee73a8ddb5a287b908403f5ca3356b727ae60424709796c03d8000993cb09e680165c,5), (0xdf9c05b32001400d0000080000023838277894501a40bacb6ab4c4563a853e2a91e61ea8d2344793,6), (0x3648c00317328ddf21,7)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v80 : ℕ := Short.expand stream stride rawCell462
def rawCell463 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 290)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t382 : ℕ := Short.expand stream stride rawCell463
def rawCell464 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7807a01e03240d0198e0780f101733020068b18c1a6b9b005a692bac81004c00000000000000000,3), (0x35b53c8b0d4170ccbab0061240036006800a80000004003ea0900e00001d0014002400000c0dd41e,4), (0x69d0f38b5945f4554e2a969d83c448126472ad42d4372a57c5a8ce6bc0090000a5ec8a387e072e5,5), (0x54480672c002800e4460e6c00003be3802592edba2d990ccedb0057cc06ca5d82639b9f6af5dbe1d,6), (0x1541db3009492d094ec6,7)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v81 : ℕ := Short.expand stream stride rawCell464
def rawCell465 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 286)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t383 : ℕ := Short.expand stream stride rawCell465
def rawCell466 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 166)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t384 : ℕ := Short.expand stream stride rawCell466
def rawCell467 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x381578260504090448801415580bbe02a0ba989e6fdb5ca0dbaf651c81501400000000000000000,3), (0x8879ca9108819e33b60000770006002c00e8000002e003180302200000e000000500000300a300b,4), (0x70b3394721a4000b092fd0683f5689bf560e44420c2dc77336abc4d3cc1c0000001e5506ba40155c,5), (0x381c05b5a0010004f40075000000f8103883ca7a42dda7b06e424ef2a86ee8294cd8349d6bcb05e7,6), (0x744306400a6c1ac8e6ed20c9,7)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v82 : ℕ := Short.expand stream stride rawCell467
def rawCell468 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 286)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t385 : ℕ := Short.expand stream stride rawCell468
def rawCell469 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t386 : ℕ := Short.expand stream stride rawCell469
def rawCell470 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x17803c0490170228d028043011d601a0673c37e06e82ec5ce78f5681a00000000000000000000,3), (0x24e88a4d9669911f5998016c4003a001400400000032006fa0400a000015003a0010000010016815,4), (0xc836c006b1640ef840dbb98f429bc7ad0cd515e1e5eeb4db3591e3053013e00006895805950048d2,5), (0x3b0e0aaf8004400ea880d5c00001a4580146cec2d02f8b588d4e369d0c084c2e27006c06e37b940d,6), (0x3e3780c071408c416e819ad2f46,7)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v83 : ℕ := Short.expand stream stride rawCell470
def rawCell471 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 153)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t387 : ℕ := Short.expand stream stride rawCell471
def rawCell472 : ℕ := by
  run_tac
    let w := short (thin 10 0x231ca183c20e3b4432f1284d5135d1bf6ba560d6acbdae995f50c2eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t388 : ℕ := Short.expand stream stride rawCell472
def rawCell473 : ℕ := by
  run_tac
    let w := short (thin 10 0x1078a1b7614e38043276884cdef5d1bfeba37ed6acbbae997b50b2bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t389 : ℕ := Short.expand stream stride rawCell473
def rawCell474 : ℕ := by
  run_tac
    let w := short (thin 10 0x1118a1b5b94e38c43270084cdb35d1c46ba37fd6acc1ae997750b2f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t390 : ℕ := Short.expand stream stride rawCell474
def rawCell475 : ℕ := by
  run_tac
    let w := short (thin 10 0x22a0a182720e72943271884d51b5d2c6eba388d6b063ae998350b2eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t391 : ℕ := Short.expand stream stride rawCell475
def rawCell476 : ℕ := by
  run_tac
    let w := short (thin 28 0x4c42901765143f0ae4541494462a4aaa555068a555b14f6352b009c835adcad026a072e440add4509ca50b1c620d38041aa47ae151b5b9b66af58dd52711accdff59ab26bb39cd6676fad20c752b306a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t392 : ℕ := Short.expand stream stride rawCell476
def rawCell477 : ℕ := by
  run_tac
    let w := short (thin 40 0x9719601765283f0ac45415744629557329d554a943995d3c628683454a2a4a4a1c152abd2b01f6835d490c9b5202ab62bcc6a53c1390b35b95004d4065c8835ba8ac394a0838c41a70087548f532a16a33a9d4ca8dac8db35bc116a964bd76c9ba88e23511bfeab564d42739a8cedf55c18ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t393 : ℕ := Short.expand stream stride rawCell477
def rawCell478 : ℕ := by
  run_tac
    let w := short (thin 10 0x3e8a1b2914e9842b20d684d4e35d0526ba365d6a76fae8e2f50abbea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t394 : ℕ := Short.expand stream stride rawCell478
def rawCell479 : ℕ := by
  run_tac
    let w := short (thin 10 0x2002518f894e6ea2b330854cdf35d06eeba0a4d6a739ae8edf509c5ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t395 : ℕ := Short.expand stream stride rawCell479
def rawCell480 : ℕ := by
  run_tac
    let w := short (thin 28 0x80c950e3f294390ae07e149800964048554d70a52cb94f6302b0c6a5347c4ad03020704d40ada0508b910b37514d98429a641ae14db5b9be6af338d521bbacc29359ab4ebb38cd6671dad1593529ce6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t396 : ℕ := Short.expand stream stride rawCell480
def rawCell481 : ℕ := by
  run_tac
    let w := short (thin 40 0x583960e3f2a8390ac07e157800954ca929c090a91ae95d9c49466b8549068a4d2e4b25d92b00a68343ed0cb731425972bcc6053d8d4ab0f895006040609a835b40ac1722086ea29b308574c835318d6a3071d4ca6dac8df35baa36a936cd766f7a88377510526ab569d42719a8ce3b55ab26a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t397 : ℕ := Short.expand stream stride rawCell481
def rawCell482 : ℕ := by
  run_tac
    let w := short (thin 10 0x3cca1b1514e6d02b20e484d4f35d052eba35ed6a719ae8e3b50ab2ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t398 : ℕ := Short.expand stream stride rawCell482
def rawCell483 : ℕ := by
  run_tac
    let w := short (thin 10 0x390a1b1814e04d432da054d53f5d1a5eba0a5d6aad3ae8e33509c76a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t399 : ℕ := Short.expand stream stride rawCell483
def rawCell484 : ℕ := by
  run_tac
    let w := short (thin 28 0x165290046515758ae0721490f32a40d65561a0a552494fa742b0c605358a8ad240a0706040a09e8081350b36814d07241a9fbae153f5ba9e6af34bd5214baccd7b59aa3ebb387d66ab1ad15a7529c66a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t400 : ℕ := Short.expand stream stride rawCell484
def rawCell485 : ℕ := by
  run_tac
    let w := short (thin 40 0x936960046529758ac0721570f3294c5b29c1aca93ef15d3292870d0548d70a49e6952aaf2b089c83414d0c836a02a492bd4e853d8c0ab3151504814060c083413d0c026a086d029a0e48753f7531956a3342d4ca9fac94f35ba9b6a937cd76a71a88297511af6ab547d4270fa8d56355ab4ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t401 : ℕ := Short.expand stream stride rawCell485
def rawCell486 : ℕ := by
  run_tac
    let w := short (thin 10 0x1758a1d3a14e06043209e84daf75d1a36ba34dd6aa8fae8e1f50aac6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t402 : ℕ := Short.expand stream stride rawCell486
def rawCell487 : ℕ := by
  run_tac
    let w := short (thin 35 0x2ca509548ae0119445d62b61c85583cca6b16cb506b294fbc52a1a0aad5795805340a0da80a924a9d3a1496302b0c545452050a03020204f41809a819b40a583920b4fdd4ed7bae14db5d9be6b3538d6868dae0d37589a5eae0a5d566bdaad51f5e1c3ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t403 : ℕ := Short.expand stream stride rawCell487
def rawCell488 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5d3d6293238c934db26011c95996ec582c521a3cd840000000000000000000000000000000000000,0), (0x19,1), (0x2378c418c646eedc2121905c3f6bf1bc00cdbe84c000000000000000000140000000,2), (0xc11902c01901604b6402c0e58318401e02e4d3f6e7a8d53ee2c658d00f04400000000000000000,3), (0x41f75da122c9da56ae3801429b02406f400d940005d605bde005bc0f017701b40bc80c783807bc17,4), (0x166b976055e8af266a05c6e263590042c6f4f6cd92949e882f470979641e280002719700c05002d3,5), (0x95c000008000000000000000000124e0187b417a1b895cf153c82c42822d9c0d95bee2b2df96e220,6), (0x1f96118a0cef0d1a4c5dd0000024000008004c0040d18e6a5e,7)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v84 : ℕ := Short.expand stream stride rawCell488
def rawCell489 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 488)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t404 : ℕ := Short.expand stream stride rawCell489
def rawCell490 : ℕ := by
  run_tac
    let w := short (thin 10 0xb6ca1bf994e83b2b243e84c40b5d0c96ba3f7d6a86bae908f50b0e6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t405 : ℕ := Short.expand stream stride rawCell490
def rawCell491 : ℕ := by
  run_tac
    let w := short (thin 10 0x2596519c314e8f02b307654e2850d0cf6ba192d6a91fae90d750a11ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t406 : ℕ := Short.expand stream stride rawCell491
def rawCell492 : ℕ := by
  run_tac
    let w := short (thin 10 0x2642519b994e8852b31e054e3d10d0e76ba19ed6a8d1ae923f50a1aea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t407 : ℕ := Short.expand stream stride rawCell492
def rawCell493 : ℕ := by
  run_tac
    let w := short (thin 10 0xd08a1c0c94e26d43310a54c5ab5d2116ba1ced6ac41ae91a350a47ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t408 : ℕ := Short.expand stream stride rawCell493
def rawCell494 : ℕ := by
  run_tac
    let w := short (thin 28 0xa109511f329640a5e1a11499909647025546c8a53df94f33c2b1032534dccad3ee14781a28a7765089b50b44294d8f029a2a3ae05ab5bc7a20f422d5239dacc67b59a09ebb239d663a9ad188352a346a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t409 : ℕ := Short.expand stream stride rawCell494
def rawCell495 : ℕ := by
  run_tac
    let w := short (thin 40 0x7f69611f32aa40a5c1a115799095530129ce04a90c615d1cb286364549ae8a49541522f02b057853601cac9d39427bf2bc67853e064ab1b99507dc287034534eecac136a0888529b1e0574547530b16a38de40c2d5aca3d10b9f8ea91bdd76385a8873b510cf6ab413d42473a8c75355b106a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t410 : ℕ := Short.expand stream stride rawCell495
def rawCell496 : ℕ := by
  run_tac
    let w := short (thin 10 0x155251cc5cae3bb2b26b254e2b10d49ba1a8e642a473ae8753508eb6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t411 : ℕ := Short.expand stream stride rawCell496
def rawCell497 : ℕ := by
  run_tac
    let w := short (thin 10 0x240a5199e14e81a2b277654c4ab5d0eaeba93742a827ae88e7508ea6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t412 : ℕ := Short.expand stream stride rawCell497
def rawCell498 : ℕ := by
  run_tac
    let w := short (thin 28 0x5d1950a0729636a5e4814a95549652cd2d4710a519314f3c92b067853662e5d3eb1477dc28a6fa50a068ab1dd94d35929b11c8604ab5bc5620f1d5d5326e84e39909a186bb1e3d66355ad104f5291cea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t413 : ℕ := Short.expand stream stride rawCell498
def rawCell499 : ℕ := by
  run_tac
    let w := short (thin 40 0x470960a072aa36a5c4814b75549549c529e59a593bb4bd7ee9463885486c8a4c51cb28de9704f2534af0acc92ca23262bc79253ccf0ab4c5cb07d6286fb8534df4ac40d1483bb29a6b25762390340ea0349d40c255aca2b10b8b56a98f443714280a4dd0147320b430d423c7a8c6ab55a09ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t414 : ℕ := Short.expand stream stride rawCell499
def rawCell500 : ℕ := by
  run_tac
    let w := short (thin 10 0x23c65197494e37d2b2fec54c5135d49821a150d6a3c7ae86ab509ee6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t415 : ℕ := Short.expand stream stride rawCell500
def rawCell501 : ℕ := by
  run_tac
    let w := short (thin 10 0x236a519e494e7dc2b26fa54c4935d0b86ba93042a861ae878f508d56a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t416 : ℕ := Short.expand stream stride rawCell501
def rawCell502 : ℕ := by
  run_tac
    let w := short (thin 28 0x941951107294950ae46d4a98f19653b92d5900a53ad94f7792b0792534ba4ad0c3a077d628afdc509f70ab1be94d7f629a175ae04935b8a26af170d5326084c54359a0c6bb1e9d6683bad10c3528f1ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t417 : ℕ := Short.expand stream stride rawCell502
def rawCell503 : ℕ := by
  run_tac
    let w := short (thin 40 0x79a9611072a8950ac46d4b78f19549b729e7725903d95d163286c80548710a49249521c12b0dae5349e4ac95714275b2bcef253cf24ab174950187406fac535fb8ac3ee14837d29afec5742eb5342fa0385940c249ac85135b8956a98ac436281a8a4c1010a86ab418d423d3a8d07755a186a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t418 : ℕ := Short.expand stream stride rawCell503
def rawCell504 : ℕ := by
  run_tac
    let w := short (thin 10 0x950a1bbc94e7d62b2fdc54cecb5d0c9eba18cd6a831ae87a750a0eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t419 : ℕ := Short.expand stream stride rawCell504
def rawCell505 : ℕ := by
  run_tac
    let w := short (thin 35 0x1283289f465e441ca42542b71b52da3c656a6dcb59dc9540f6529900aa8e095827928a55c509d6ca9bbc9493c92b05d254461d0a3eb1427ee298fb8518df4a5bfb14b0bad4e765ae04ab5dc56213140d68327ae0633588b86ae9304162a1aad0635e0f4ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t420 : ℕ := Short.expand stream stride rawCell505
def rawCell506 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 46)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t421 : ℕ := Short.expand stream stride rawCell506
def rawCell507 : ℕ := by
  run_tac
    let w := short (thin 10 0x21f251bcb14e3862b2fe654dfd90d0bb6ba3d5d6a33dae864b509fbea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t422 : ℕ := Short.expand stream stride rawCell507
def rawCell508 : ℕ := by
  run_tac
    let w := short (thin 10 0x15125199e94e3732b270c54d2750d0b3eba176d6a39dae867b508c96a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t423 : ℕ := Short.expand stream stride rawCell508
def rawCell509 : ℕ := by
  run_tac
    let w := short (thin 10 0x23e651bdf94e8192b26e654e0750d202eba167d6a845ae873b508cf6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t424 : ℕ := Short.expand stream stride rawCell509
def rawCell510 : ℕ := by
  run_tac
    let w := short (thin 28 0x5a19510cd29540e5e47cca954496532f2d5fba553b594f3262b0f7e534cf4ad1e494733c28b31728a064ab1b994d38629a1cfae20750ba4ea0f405d522cfacc5db598eaebb9374271cc85108b528e76a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t425 : ℕ := Short.expand stream stride rawCell510
def rawCell511 : ℕ := by
  run_tac
    let w := short (thin 40 0x4749610cd2a940e5c47ccb75449549c929e65e593e24bd13c286fdd2c872ca4c564b22482b11bd2b4bc0acc8cca276b2bc64c53defcab19e9503c928667853662e5c40c94837329a70c57439f5309c6a38a340d03a8492750b8b16a98de4370f680859f510bb6ab1d5d4326e80e39905a116a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t426 : ℕ := Short.expand stream stride rawCell511
def rawCell512 : ℕ := by
  run_tac
    let w := short (thin 10 0x14265196794e98b97254454e1650d4a521a15ed6b26e86a399008a5ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t427 : ℕ := Short.expand stream stride rawCell512
def rawCell513 : ℕ := by
  run_tac
    let w := short (thin 10 0x140e5199314e33c2b33172ce17d0d0bdeba94a42a3abaea4dd00c73201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t428 : ℕ := Short.expand stream stride rawCell513
def rawCell514 : ℕ := by
  run_tac
    let w := short (thin 28 0x56b95108b29620e5e281ca9509964b9f2d458ca53b094f75b2b064c534b3cad3bc9473c928a5d2508cf0ab4c5cad2a229a22dae217d0bc2ca0f17bd5329484c57b598b86bb9304262a1ad075752c9ba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t429 : ℕ := Short.expand stream stride rawCell514
def rawCell515 : ℕ := by
  run_tac
    let w := short (thin 40 0x41296108b2aa20e5c281cb750995443329d73e5939fcbd16b2862c6549fba54c17cb22082b038253637a5cc50ca27612bceb653cc98ab167950779286792534ba4ac19e14898b95a54457445b5347f20385240d0be84a1650bc0ea0949d436fec80a529010af6ab170d4326080c543558eaea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t430 : ℕ := Short.expand stream stride rawCell515
def rawCell516 : ℕ := by
  run_tac
    let w := short (thin 10 0x220e51bad94e3c92b25d254c3235d0be6ba19fd6a2e1aea4c1008a86a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t431 : ℕ := Short.expand stream stride rawCell516
def rawCell517 : ℕ := by
  run_tac
    let w := short (thin 35 0xad728919a5e422ca4883976a072d94265690ccb55cf954e7f2a858caa9041588de94b143289d84a9bad9493262b059e545de4aa1e49422e929867851a62e5595114b116d4e191ae20750da4ea137f64282f9ae067f588bdeae94a4162bdaac5c35e498201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t432 : ℕ := Short.expand stream stride rawCell517
def rawCell518 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 58)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t433 : ℕ := Short.expand stream stride rawCell518
def rawCell519 : ℕ := by
  run_tac
    let w := short (thin 10 0x22c251bc494e33d2b2f2c54e1490d0b9eba417d6a2cfae85db509eaea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t434 : ℕ := Short.expand stream stride rawCell519
def rawCell520 : ℕ := by
  run_tac
    let w := short (thin 10 0x219a51bb594e7bf2b267a54e3f90d1f56ba173d6a80bae859f508bb6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t435 : ℕ := Short.expand stream stride rawCell520
def rawCell521 : ℕ := by
  run_tac
    let w := short (thin 28 0x91e95036c5161165e4334a98b09653312d45aca50a820f7612b0ed6535e24ad3ad94732628a59e509efcab19e94d79629a6f3ae23f90bc2920f3ead522e7acd05f598bdebb94a4262bdad1017528b3ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t436 : ℕ := Short.expand stream stride rawCell521
def rawCell522 : ℕ := by
  run_tac
    let w := short (thin 40 0x74296036c52a1165c4334b78b095498129e6625904b15d60a2862d65484f0a48ab9526c92b0410534920ac93214215043cec253ddacab3c495075b28664c534b3cac3df94833d29af2c574de753098ea3104d4d1fc84a1490b89c6a98a34361c1a885cf5120beab17bd4329480c57b55a02ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t437 : ℕ := Short.expand stream stride rawCell522
def rawCell523 : ℕ := by
  run_tac
    let w := short (thin 10 0x211651bb094e3262b259e54c3cb5d0d76ba171d6a2f7aea529008af6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t438 : ℕ := Short.expand stream stride rawCell523
def rawCell524 : ℕ := by
  run_tac
    let w := short (thin 35 0x123d289ece5e0db1448459770cd2da2c256a604b599895412c5285acaab6495824828a4c850854109bb094976b2b0f12545d6caa1931422cf298f7e518cf4a5bcb14b379d4e1e5ae04e35dc51a130e0d6835dae05c7589f56ae173d5682faac5ef5e4a5201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t439 : ℕ := Short.expand stream stride rawCell524
def rawCell525 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 168)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t440 : ℕ := Short.expand stream stride rawCell525
def rawCell526 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 154)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t441 : ℕ := Short.expand stream stride rawCell526
def rawCell527 : ℕ := by
  run_tac
    let w := short (thin 10 0x6d8a18a820e76b2b2f1254c38f5d1f96ba3f9d6a7d5ae85cf50a0bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t442 : ℕ := Short.expand stream stride rawCell527
def rawCell528 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t443 : ℕ := Short.expand stream stride rawCell528
def rawCell529 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 151)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t444 : ℕ := Short.expand stream stride rawCell529
def rawCell530 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 152)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t445 : ℕ := Short.expand stream stride rawCell530
def rawCell531 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 153)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t446 : ℕ := Short.expand stream stride rawCell531
def rawCell532 : ℕ := by
  run_tac
    let w := short (thin 10 0x22265192194e31c2b2f2054c3175d43da1a127d6a385ae866b509e2ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t447 : ℕ := Short.expand stream stride rawCell532
def rawCell533 : ℕ := by
  run_tac
    let w := short (thin 10 0x15ba51c8ccae3a72b263854e2210d46f21a87b42a37bae870b508cd6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t448 : ℕ := Short.expand stream stride rawCell533
def rawCell534 : ℕ := by
  run_tac
    let w := short (thin 10 0x25c25197814e8072b274e54c4d75d0b16ba8de42a7e3ae86f7508e16a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t449 : ℕ := Short.expand stream stride rawCell534
def rawCell535 : ℕ := by
  run_tac
    let w := short (thin 28 0x5809509a729537a5e4b84a956e9652b52d5dda5512414f8de9705e05364665d13c9472bc28b24b28a01cab1d394d31c29a1cdae04d75bc4420f162d531bc84e1ed098b56bb8f4427142850fc7528deea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t450 : ℕ := Short.expand stream stride rawCell535
def rawCell536 : ℕ := by
  run_tac
    let w := short (thin 40 0x4789609a72a937a5c4b84b756e954ae329e56a590ab15d7c4946eed2c8630a4c1bcb22ca2b0520535f80ac9a51422482bd1bd2bcbc0ab48ccb02792865785364965c4039483a729a63857439b530a8ea384640c26baca2210b9faea915ad76305a8a3790143da0b16ad431e880e285059f8ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t451 : ℕ := Short.expand stream stride rawCell536
def rawCell537 : ℕ := by
  run_tac
    let w := short (thin 10 0x125e51c50cae92597250454c3f35d24ea1a7f642b1e886a285008816a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t452 : ℕ := Short.expand stream stride rawCell537
def rawCell538 : ℕ := by
  run_tac
    let w := short (thin 10 0x137a51c6f4ae2bc2b324b2cc4375d40ea1a49d42a2d5aea3d100c50a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t453 : ℕ := Short.expand stream stride rawCell538
def rawCell539 : ℕ := by
  run_tac
    let w := short (thin 28 0x4f19508cd295f465e26f4a9497964a6f2d41eca510414f1c12b11bd2b62865d36b94727928a55c508af0ab492cad28229a151ae04375b87e6af81d41293a84dfd9098956bb8ac426281ad05ab52c7a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t454 : ℕ := Short.expand stream stride rawCell539
def rawCell540 : ℕ := by
  run_tac
    let w := short (thin 40 0x3ea9608cd2a9f465c26f4b749795440329d4de5906f15d73f9460f6549dda54bd14b219c2b0ce4534a40ac93a9422082bc38253e37a5b450cb06d72864f2534ab8ac15e14892595a5045742a3534472037cd40c21bac83f35b89aea988843618ba89275013fb20b12ad4315880c503558b56a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t455 : ℕ := Short.expand stream stride rawCell540
def rawCell541 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f46518e094e2792b255c54cdbf5d42fa1a85942a255aea2b1008a06a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t456 : ℕ := Short.expand stream stride rawCell541
def rawCell542 : ℕ := by
  run_tac
    let w := short (thin 35 0x9e3289f4a5e2334a47d19769bd2d925e56900cb55379541bc5281ecaa8ce15829028a4ea508820a98e09498de9711432c5b5caa13c9422ae29857851a4965594114b0a8d4e6dfae04d75dc442130c5d690be86216508c0ea0e49d416fec82c4ab5e456201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t457 : ℕ := Short.expand stream stride rawCell542
def rawCell543 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 166)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t458 : ℕ := Short.expand stream stride rawCell543
def rawCell544 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t459 : ℕ := Short.expand stream stride rawCell544
def rawCell545 : ℕ := by
  run_tac
    let w := short (thin 10 0x12ba5193214e91997248654df350d451a1a0e0d6b1bc86a1ed00893ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t460 : ℕ := Short.expand stream stride rawCell545
def rawCell546 : ℕ := by
  run_tac
    let w := short (thin 10 0x134e5192414e2f02b32332ce2390d09c6ba8a342a2c5aea37900c3da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t461 : ℕ := Short.expand stream stride rawCell546
def rawCell547 : ℕ := by
  run_tac
    let w := short (thin 28 0x4fe950f6729519a5e269ca94ae964a612d5cfe5536494f2082b0490534990ad0e09478de94b143288bc0ab48ccad24329a6e3ae22390bbe6a0f138d5314684c38359c0ea1b49d426fec85058b52c6f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t462 : ℕ := Short.expand stream stride rawCell547
def rawCell548 : ℕ := by
  run_tac
    let w := short (thin 40 0x3c8960f672a919a5c269cb74ae95444b29d4c25906395d096286e7f2c9f1254bc6cb26422b0338534b28ac9471426c92bc41053c920ab1321501c12871bd2b62865c17814891995a486574dc753073ea3103d4d11c849f350b8a8ea984643616fa8a28d010706ab81d40293a80dfd9058b16a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t463 : ℕ := Short.expand stream stride rawCell548
def rawCell549 : ℕ := by
  run_tac
    let w := short (thin 10 0x119a5190414e8de9731432cc2eb5d47f21a85242b03a86927500bfb201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t464 : ℕ := Short.expand stream stride rawCell549
def rawCell550 : ℕ := by
  run_tac
    let w := short (thin 35 0x9fd289e7a5e3d9ca44669769a72d92ba56912cb553095418e529cfe5ab211582ca28a51c509b24a99041492482b04c8544704aa46f4a28a19585e051a4665592194b371d4e175ae05475dc232130b7d691fc8621490889c6ae8a34161c1aae0750e24ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t465 : ℕ := Short.expand stream stride rawCell550
def rawCell551 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 175)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t466 : ℕ := Short.expand stream stride rawCell551
def rawCell552 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t467 : ℕ := Short.expand stream stride rawCell552
def rawCell553 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ece51b6494e2482b24c854c45b5d098eba104d6a271aea28d008706a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t468 : ℕ := Short.expand stream stride rawCell553
def rawCell554 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 179)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t469 : ℕ := Short.expand stream stride rawCell554
def rawCell555 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 180)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t470 : ℕ := Short.expand stream stride rawCell555
def rawCell556 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 181)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t471 : ℕ := Short.expand stream stride rawCell556
def rawCell557 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t472 : ℕ := Short.expand stream stride rawCell557
def rawCell558 : ℕ := by
  run_tac
    let w := short (thin 10 0x22425194714e34a2b2e3c54c3ab5d42321a0b7d6a2b5ae860b509f46a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t473 : ℕ := Short.expand stream stride rawCell558
def rawCell559 : ℕ := by
  run_tac
    let w := short (thin 10 0x23925196514e7e02b269454c4835d0a8eba84642a7ebae856b508c16a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t474 : ℕ := Short.expand stream stride rawCell559
def rawCell560 : ℕ := by
  run_tac
    let w := short (thin 28 0x8eb950f3d295f4a5e4724a98909652b72d4378a532114f19c2b0594534a38ad33914729028a4ea509f80ab1a514d71e29a819ae04835b8756af151d5308c84c2df5989aebb88842618bad0fd7528ad6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t475 : ℕ := Short.expand stream stride rawCell560
def rawCell561 : ℕ := by
  run_tac
    let w := short (thin 40 0x75e960f3d2a9f4a5c4724b7890954b2729e56e5931f95d0c72861bc548558a48aa95269e2b0e28535f54acbcc1426422bc33853cb28ab1471506722865205349d4ac3f014834a29ae3c575033530736a30fdd4c241ac83ab5b9e86a91a8d76725a8a1190105beab135d4311080c317559faea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t476 : ℕ := Short.expand stream stride rawCell561
def rawCell562 : ℕ := by
  run_tac
    let w := short (thin 35 0x11d72887f8ae3cf4a47d29771c92da24256ac9cb595b954c7e528378aab4f1587d528af30509908a98ce1492ca2b051c5459c8aa148142275298fc0518d28a5b8f14b40cd4e6b7ae0f435d8d46b3392d6911c861f35088a8eae84641616faac4d75e444201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t477 : ℕ := Short.expand stream stride rawCell562
def rawCell563 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 190)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t478 : ℕ := Short.expand stream stride rawCell563
def rawCell564 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 192)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t479 : ℕ := Short.expand stream stride rawCell564
def rawCell565 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t480 : ℕ := Short.expand stream stride rawCell565
def rawCell566 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e7a51b2114e2ca2b251c54c2a35d073eba103d6a2a3aea1190085bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t481 : ℕ := Short.expand stream stride rawCell566
def rawCell567 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 197)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t482 : ℕ := Short.expand stream stride rawCell567
def rawCell568 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 199)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t483 : ℕ := Short.expand stream stride rawCell568
def rawCell569 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t484 : ℕ := Short.expand stream stride rawCell569
def rawCell570 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t485 : ℕ := Short.expand stream stride rawCell570
def rawCell571 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 205)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t486 : ℕ := Short.expand stream stride rawCell571
def rawCell572 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x381300320b001e000200600b0002300360cce0ea00c909022246d58801e05000000000000000000,3), (0x1c0003c00000000000000000000000000000000000000000002a0b0003,4), (0x52a3e000000000000000000000000000000000000000000000000000000000000000000000000000,5), (0x440002400200003ac00002030000b2af6c0af348a6e5c467372240081a467120bebb628b6a,6), (0xf7104f555355cd17b148e550c485c000000000000000000000010003000706c007001a0000000000,7), (0x975a99c2d83705215a1b8954f858b6d0e6ba149d1211d9f9afc2cb50f114dcfce7cd2595c5b,8)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v85 : ℕ := Short.expand stream stride rawCell572
def rawCell573 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 488)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t487 : ℕ := Short.expand stream stride rawCell573
def rawCell574 : ℕ := by
  run_tac
    let w := short (thin 10 0x22ee5195114e3592b2f4854c5035d47321a14bd6a3a9ae875b509fc6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t488 : ℕ := Short.expand stream stride rawCell574
def rawCell575 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f4a518ce14e2902b24ea54cd6f5d44721a7cd42a26baea22100862ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t489 : ℕ := Short.expand stream stride rawCell575
def rawCell576 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1c1c700a078410033ab06014680ef703603bcaaed2d79d028e461ec200d05c00000000000000000,3), (0x770de5f2809d66100000001700006002800f00000038006380601000001700100044000006061406,4), (0x5a4c2bef6fefa823ea8400c05d2ad19106d03faede58a10f12000000780d0000000000000000019d,5), (0x40000400800000f4000038520019dbe153585413d57b30d9a94b40213239c3eda8761b7be,6), (0x7e12e56ada2b719c24f4a744079c000000000000000000000000c00a8012030006001c0000000000,7), (0xcefd34fb4ba913bbef9a9aea345943e1b41b014e9e95d7507112cf5bab6f1d4ce34ca1ad80758d40,8)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v86 : ℕ := Short.expand stream stride rawCell576
def rawCell577 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 488)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t490 : ℕ := Short.expand stream stride rawCell577
def rawCell578 : ℕ := by
  run_tac
    let w := short (thin 10 0x8fea1b17eae632d72c83acd3c65d2d0cba5b896b4212e991e50d054a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t491 : ℕ := Short.expand stream stride rawCell578
def rawCell579 : ℕ := by
  run_tac
    let w := short (thin 10 0x183f51a7f4ae580972aef2cdf4a5d269cba4ae96b2e12e95ba50c44ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t492 : ℕ := Short.expand stream stride rawCell579
def rawCell580 : ℕ := by
  run_tac
    let w := short (thin 10 0x23ae51bcf4ae8e49731212cdc50ad16515a28e2aafc0568d28a0b8f141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t493 : ℕ := Short.expand stream stride rawCell580
def rawCell581 : ℕ := by
  run_tac
    let w := short (thin 10 0x7f8a1b4f14e7d52b2f3054d1135d0736ba0fdd6a7a1ae86a3509c96a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t494 : ℕ := Short.expand stream stride rawCell581
def rawCell582 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1c01a81a0af8190294600013183ae982402c6f8e6a91740024b98fdb81500400000000000000000,3), (0x68ac0c2c7a461a09a35b0669e001c003800c00000034007100d00400001800000034000034052c01,4), (0x463c050ed93cb85b2986981adab8ab708d6c8ea68f952c0ea20000000405000009800000000002f2,5), (0x400e0000118000032a7801246eda8e129add370c8eaf2dad79950813ad5108c8f5c2,6), (0x768491c75071c03bc8d1b0f4c908000000000000000000000004c000800e024008000c0000000000,7), (0x52a0114a74546493331b439800f6f60c89bd1bdcb558a81bd90269ba3ef7102f60e0c8eedf1123ca,8), (0x320000de,9)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v87 : ℕ := Short.expand stream stride rawCell582
def rawCell583 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 488)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t495 : ℕ := Short.expand stream stride rawCell583
def wireM3R12S0 : ℕ × ℕ := by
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
    let x ← collect [270, 267, 264, 488]
    let y ← collect [426, 444, 460, 489]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM3R12S0 : Bundle.Follows s 1048576 wireM3R12S0.1 wireM3R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM3R0S0 : ℕ × ℕ := by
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
    let x ← collect [299, 295, 290, 286]
    let y ← collect [432, 439, 463, 468]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM3R0S0 : Bundle.Follows s 1 wireM3R0S0.1 wireM3R0S0.2 :=
  Bundle.follow readyGate0 (by decide +kernel) (by decide +kernel)

def wireM3R3S0 : ℕ × ℕ := by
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
    let x ← collect [295, 176, 290, 286, 167, 488]
    let y ← collect [436, 440, 457, 465, 469, 583]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM3R3S0 : Bundle.Follows s 32 wireM3R3S0.1 wireM3R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

def wireM3R6S0 : ℕ × ℕ := by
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
    let x ← collect [175, 286, 290, 167, 166, 488]
    let y ← collect [437, 443, 445, 461, 466, 577]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM3R6S0 : Bundle.Follows s 1024 wireM3R6S0.1 wireM3R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM3R9S0 : ℕ × ℕ := by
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
    let x ← collect [166, 153, 488]
    let y ← collect [441, 471, 573]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM3R9S0 : Bundle.Follows s 32768 wireM3R9S0.1 wireM3R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM3R18S0 : ℕ × ℕ := by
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
    let x ← collect [46, 58, 168, 154, 150, 151, 152, 153, 166, 167, 175, 176]
    let y ← collect [506, 518, 525, 526, 528, 529, 530, 531, 543, 544, 551, 552]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM3R18S0 : Bundle.Follows s 1073741824 wireM3R18S0.1 wireM3R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM3R18S1 : ℕ × ℕ := by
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
    let x ← collect [179, 180, 181, 182, 190, 192, 194, 197, 199, 201, 203, 205]
    let y ← collect [554, 555, 556, 557, 563, 564, 565, 567, 568, 569, 570, 571]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM3R18S1 : Bundle.Follows s 1073741824 wireM3R18S1.1 wireM3R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

lemma q352 : Good s t352 := Bundle.recover ready fiveMask_ok wiredM3R12S0 0 (by decide) t352 p55 (by decide +kernel) (by decide +kernel)
lemma q353 : Good s t353 := shift hs t353 33554432 0x587b0074e500030031a80057d7000e0031cd00583a00190031ba00585e001300110f0031a5001a0011c0003202001a00119800320400150015b4003333001a0012180032ea00010015dc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q354 : Good s t354 := shift hs t354 34603008 0x31ac0074e500030010ee0057d7000e00118800583a001900115800585e00130014170031a5001a001031003202001a00105b003204001500143d003333001a0010d30032ea00010014db0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q355 : Good s t355 := shift hs t355 35651584 0x152a0074e500030013a70057d7000e00143500583a00190014a100585e0013001dbe0031a5001a001917003202001a0018fd0032040015001e0a003333001a0019950032ea0001001e370033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q356 : Good s t356 := shift hs t356 36700160 0x18ad0074e50003001daf0057d7000e001e3800583a0019001e1100585e00130030040031a5001a002cef003202001a002d0c0032040015002f6f003333001a002d840032ea0001002f7c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p74 : Good s v74 := Short.verify (d:=stride) hs stream_ok v74 [(0x301ec0360c9c1101a5004c088026f683003bba735a086b730a5f2d7101501400000000000000000,packedGroup3), (0xaf081b8654dc2f16626104547000800500080000003a003860e83c000007001a007000001807701d,group4), (0x4026dbd8fd18be4a6277d4a969867df1cb22e078f8bc8e8b73a6784700fe0000a23a56b9dc002c9,group5)] (Packet.join (Packet.add 30 q352 (Packet.add 1 q348 (Packet.add 4 q312 (Packet.add 22 q313 (Packet.add 11 q314 (Packet.add 5 q315 (Packet.add 20 q316 (Packet.add 20 q317 (Packet.add 13 q318 (Packet.add 20 q319 (Packet.add 10 q320 (Packet.add 6 q321 (Packet.add 18 q322 (Packet.add 17 q323 (Packet.add 3 q324 (Packet.add 10 q325 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 22 q326 (Packet.add 2 q327 (Packet.add 10 q328 (Packet.add 18 q329 (Packet.add 23 q330 (Packet.add 9 q331 (Packet.add 8 q332 (Packet.add 7 q333 (Packet.add 11 q334 (Packet.add 24 q335 (Packet.add 3 q351 (Packet.add 20 q336 (Packet.add 17 q337 (Packet.add 1 q338 (Packet.add 7 q339 (Packet.add 9 q340 (partial_zero s))))))))))))))))) (Packet.add 14 q341 (Packet.add 8 q342 (Packet.add 2 q343 (Packet.add 26 q344 (Packet.add 27 q345 (Packet.add 25 q346 (Packet.add 29 q347 (Packet.add 1 p72 (Packet.add 22 q356 (Packet.add 21 p73 (partial_zero s))))))))))))) (by decide +kernel)
lemma q357 : Good s t357 := Bundle.recover ready fiveMask_ok wiredM3R0S0 0 (by decide) t357 p66 (by decide +kernel) (by decide +kernel)
lemma q358 : Good s t358 := shift hs t358 33554435 0x19770074e50003001f480057d7000e001ff000583a00190023d100585e0013002d560031a5001a002e04003202001a002fc10032040015003016003333001a00301d0032ea000100316d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q359 : Good s t359 := shift hs t359 33554528 0x19780074e50003001ea10057d7000e0023c600583a0019001f3100585e0013002d3a0031a5001a002fcd003202001a002e1d0032040015003149003333001a00300b0032ea00010030170033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p75 : Good s v75 := Short.verify (d:=stride) hs stream_ok v75 [(0x7805f00a00880c06bc4014075021ad02600e84a2c243817465831a3141a01800000000000000000,packedGroup3), (0xf0c86e9cbc1c977ead0505cf50006007000280000000001c80b01200001c00260050000008024809,group4), (0x6f8b27e0237e00f412505b4af9f537b57576133b29e9853cf5b0cdbde80ae000084e9196c8e001cc,group5)] (Packet.join (Packet.add 5 q357 (Packet.add 26 q352 (Packet.add 15 q358 (Packet.add 25 q359 (Packet.add 29 q350 (Packet.add 29 q312 (Packet.add 15 q313 (Packet.add 10 q314 (Packet.add 5 q315 (Packet.add 4 q316 (Packet.add 19 q317 (Packet.add 1 q318 (Packet.add 2 q319 (Packet.add 25 q320 (Packet.add 6 q321 (Packet.add 19 q322 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 24 q323 (Packet.add 10 q324 (Packet.add 5 q325 (Packet.add 7 q326 (Packet.add 28 q327 (Packet.add 25 q328 (Packet.add 22 q329 (Packet.add 19 q330 (Packet.add 6 q331 (Packet.add 30 q332 (Packet.add 6 q333 (Packet.add 16 q334 (Packet.add 24 q335 (Packet.add 4 q351 (Packet.add 29 q336 (Packet.add 10 q337 (partial_zero s))))))))))))))))) (Packet.add 12 q338 (Packet.add 2 q339 (Packet.add 27 q340 (Packet.add 4 q341 (Packet.add 20 q342 (Packet.add 26 q343 (Packet.add 21 q344 (Packet.add 2 q345 (Packet.add 28 q346 (Packet.add 30 q347 (Packet.add 6 p72 (Packet.add 25 q356 (Packet.add 1 p73 (Packet.add 21 p74 (partial_zero s))))))))))))))))) (by decide +kernel)
lemma q360 : Good s t360 := Bundle.recover ready fiveMask_ok wiredM3R3S0 0 (by decide) t360 p64 (by decide +kernel) (by decide +kernel)
lemma q361 : Good s t361 := Bundle.recover ready fiveMask_ok wiredM3R6S0 0 (by decide) t361 q147 (by decide +kernel) (by decide +kernel)
lemma p76 : Good s v76 := Short.verify (d:=stride) hs stream_ok v76 [(0x241dc01e0e200901e770280668170e83a019cd4d87815c8207688d0a00103800000000000000000,packedGroup3), (0x3e65ee5e94182601448000200000a00500000000000c006680500200000f000a005800001c0c9c01,group4), (0xb248eee083c3e9896ba626559e0fd5a1000a35eb92817a78406548390000480006312f51ee000015,group5)] (Packet.join (Packet.add 27 q360 (Packet.add 4 q361 (Packet.add 16 q359 (Packet.add 17 q350 (Packet.add 2 q312 (Packet.add 26 q313 (Packet.add 30 q314 (Packet.add 14 q315 (Packet.add 24 q316 (Packet.add 28 q317 (Packet.add 11 q318 (Packet.add 3 q319 (Packet.add 21 q320 (Packet.add 16 q321 (Packet.add 11 q322 (Packet.add 2 q323 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 10 q324 (Packet.add 18 q325 (Packet.add 21 q326 (Packet.add 18 q327 (Packet.add 2 q328 (Packet.add 29 q329 (Packet.add 3 q330 (Packet.add 1 q331 (Packet.add 12 q332 (Packet.add 24 q333 (Packet.add 18 q334 (Packet.add 7 q335 (Packet.add 17 q351 (Packet.add 25 q336 (Packet.add 9 q337 (Packet.add 2 q338 (partial_zero s))))))))))))))))) (Packet.add 4 q339 (Packet.add 4 q340 (Packet.add 3 q341 (Packet.add 5 q342 (Packet.add 5 q343 (Packet.add 9 q344 (Packet.add 22 q345 (Packet.add 25 q346 (Packet.add 20 q347 (Packet.add 13 p72 (Packet.add 21 q356 (Packet.add 20 p74 (Packet.add 5 p75 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q362 : Good s t362 := Bundle.recover ready fiveMask_ok wiredM3R0S0 5 (by decide) t362 p64 (by decide +kernel) (by decide +kernel)
lemma q363 : Good s t363 := Bundle.recover ready fiveMask_ok wiredM3R3S0 5 (by decide) t363 p28 (by decide +kernel) (by decide +kernel)
lemma q364 : Good s t364 := Bundle.recover ready fiveMask_ok wiredM3R9S0 0 (by decide) t364 q139 (by decide +kernel) (by decide +kernel)
lemma p77 : Good s v77 := Short.verify (d:=stride) hs stream_ok v77 [(0x2c0b701005e00c0637004813181f58832053cabce2f7070cb07373ef81104000000000000000000,packedGroup3), (0xf3883b98e0002e0b5ae0000da000c00700010000002a00050020160000090004004c00001e042810,group4), (0x2fbb2a8b2ca03da842ae2b076d5f22159d8921b9c81c24047b696a61200ab000040afcf00700015a,group5)] (Packet.join (Packet.join (Packet.add 25 q362 (Packet.add 6 q363 (Packet.add 28 q364 (Packet.add 27 q348 (Packet.add 1 q358 (Packet.add 5 q359 (Packet.add 12 q350 (Packet.add 2 q312 (Packet.add 6 q313 (Packet.add 18 q314 (Packet.add 2 q315 (Packet.add 19 q316 (Packet.add 10 q317 (Packet.add 13 q318 (Packet.add 21 q319 (Packet.add 4 q320 (partial_zero s))))))))))))))))) (Packet.add 9 q321 (Packet.add 28 q322 (Packet.add 28 q323 (Packet.add 23 q324 (Packet.add 30 q325 (Packet.add 7 q326 (Packet.add 6 q327 (Packet.add 17 q328 (Packet.add 12 q329 (Packet.add 15 q330 (Packet.add 13 q331 (Packet.add 9 q332 (Packet.add 13 q333 (Packet.add 12 q334 (Packet.add 24 q335 (Packet.add 15 q351 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 5 q336 (Packet.add 21 q337 (Packet.add 29 q338 (Packet.add 12 q339 (Packet.add 8 q340 (Packet.add 6 q341 (Packet.add 23 q342 (Packet.add 23 q343 (Packet.add 23 q344 (Packet.add 6 q345 (Packet.add 29 q346 (Packet.add 3 q347 (Packet.add 27 q356 (Packet.add 13 p73 (Packet.add 19 p74 (Packet.add 4 p75 (partial_zero s))))))))))))))))) (Packet.add 20 p76 (partial_zero s)))) (by decide +kernel)
lemma q365 : Good s t365 := Bundle.recover ready fiveMask_ok wiredM3R6S0 5 (by decide) t365 p60 (by decide +kernel) (by decide +kernel)
lemma q366 : Good s t366 := Bundle.recover ready fiveMask_ok wiredM3R12S0 5 (by decide) t366 p54 (by decide +kernel) (by decide +kernel)
lemma q367 : Good s t367 := Bundle.recover ready fiveMask_ok wiredM3R6S0 10 (by decide) t367 p62 (by decide +kernel) (by decide +kernel)
lemma q368 : Good s t368 := shift hs t368 1081346 0x16680074e5000300207b0057d7000e001c8300583a00190020da00585e0013002e570031a5001a002e83003202001a00307e0032040015002ead003333001a002eac0032ea000100308e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q369 : Good s t369 := shift hs t369 1081377 0x126c0074e50003001bcd0057d7000e001c4e00583a0019001c8300585e0013002b9f0031a5001a002ea1003202001a002e830032040015002eb6003333001a002ead0032ea0001002eac0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells6 : List ℕ := [rawCell384, rawCell385, rawCell386, rawCell387, rawCell388, rawCell389, rawCell390, rawCell391, rawCell392, rawCell393, rawCell394, rawCell395, rawCell396, rawCell397, rawCell398, rawCell399, rawCell400, rawCell401, rawCell402, rawCell403, rawCell404, rawCell405, rawCell406, rawCell407, rawCell408, rawCell409, rawCell410, rawCell411, rawCell412, rawCell413, rawCell414, rawCell415, rawCell416, rawCell417, rawCell418, rawCell419, rawCell420, rawCell421, rawCell422, rawCell423, rawCell424, rawCell425, rawCell426, rawCell427, rawCell428, rawCell429, rawCell430, rawCell431, rawCell432, rawCell433, rawCell434, rawCell435, rawCell436, rawCell437, rawCell438, rawCell439, rawCell440, rawCell441, rawCell442, rawCell443, rawCell444, rawCell445, rawCell446, rawCell447]
def group6 : Short.Bucket s stream stride := ⟨cells6,by decide +kernel,directPush (x:=rawCell384) (by decide +kernel) q312 (directPush (x:=rawCell385) (by decide +kernel) q313 (directPush (x:=rawCell386) (by decide +kernel) q314 (directPush (x:=rawCell387) (by decide +kernel) q315 (directPush (x:=rawCell388) (by decide +kernel) q316 (directPush (x:=rawCell389) (by decide +kernel) q317 (directPush (x:=rawCell390) (by decide +kernel) q318 (directPush (x:=rawCell391) (by decide +kernel) q319 (directPush (x:=rawCell392) (by decide +kernel) q320 (directPush (x:=rawCell393) (by decide +kernel) q321 (directPush (x:=rawCell394) (by decide +kernel) q322 (directPush (x:=rawCell395) (by decide +kernel) q323 (directPush (x:=rawCell396) (by decide +kernel) q324 (directPush (x:=rawCell397) (by decide +kernel) q325 (directPush (x:=rawCell398) (by decide +kernel) q326 (directPush (x:=rawCell399) (by decide +kernel) q327 (directPush (x:=rawCell400) (by decide +kernel) q328 (directPush (x:=rawCell401) (by decide +kernel) q329 (directPush (x:=rawCell402) (by decide +kernel) q330 (directPush (x:=rawCell403) (by decide +kernel) q331 (directPush (x:=rawCell404) (by decide +kernel) q332 (directPush (x:=rawCell405) (by decide +kernel) q333 (directPush (x:=rawCell406) (by decide +kernel) q334 (directPush (x:=rawCell407) (by decide +kernel) q335 (directPush (x:=rawCell408) (by decide +kernel) q336 (directPush (x:=rawCell409) (by decide +kernel) q337 (directPush (x:=rawCell410) (by decide +kernel) q338 (directPush (x:=rawCell411) (by decide +kernel) q339 (directPush (x:=rawCell412) (by decide +kernel) q340 (directPush (x:=rawCell413) (by decide +kernel) q341 (directPush (x:=rawCell414) (by decide +kernel) q342 (directPush (x:=rawCell415) (by decide +kernel) q343 (directPush (x:=rawCell416) (by decide +kernel) q344 (directPush (x:=rawCell417) (by decide +kernel) q345 (directPush (x:=rawCell418) (by decide +kernel) q346 (directPush (x:=rawCell419) (by decide +kernel) q347 (directPush (x:=rawCell420) (by decide +kernel) p72 (directPush (x:=rawCell421) (by decide +kernel) q348 (directPush (x:=rawCell422) (by decide +kernel) q349 (directPush (x:=rawCell423) (by decide +kernel) q350 (directPush (x:=rawCell424) (by decide +kernel) q351 (directPush (x:=rawCell425) (by decide +kernel) p73 (directPush (x:=rawCell426) (by decide +kernel) q352 (directPush (x:=rawCell427) (by decide +kernel) q353 (directPush (x:=rawCell428) (by decide +kernel) q354 (directPush (x:=rawCell429) (by decide +kernel) q355 (directPush (x:=rawCell430) (by decide +kernel) q356 (directPush (x:=rawCell431) (by decide +kernel) p74 (directPush (x:=rawCell432) (by decide +kernel) q357 (directPush (x:=rawCell433) (by decide +kernel) q358 (directPush (x:=rawCell434) (by decide +kernel) q359 (directPush (x:=rawCell435) (by decide +kernel) p75 (directPush (x:=rawCell436) (by decide +kernel) q360 (directPush (x:=rawCell437) (by decide +kernel) q361 (directPush (x:=rawCell438) (by decide +kernel) p76 (directPush (x:=rawCell439) (by decide +kernel) q362 (directPush (x:=rawCell440) (by decide +kernel) q363 (directPush (x:=rawCell441) (by decide +kernel) q364 (directPush (x:=rawCell442) (by decide +kernel) p77 (directPush (x:=rawCell443) (by decide +kernel) q365 (directPush (x:=rawCell444) (by decide +kernel) q366 (directPush (x:=rawCell445) (by decide +kernel) q367 (directPush (x:=rawCell446) (by decide +kernel) q368 (directPush (x:=rawCell447) (by decide +kernel) q369 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q370 : Good s t370 := shift hs t370 1081408 0x16520074e5000300204d0057d7000e0020b000583a0019001c4e00585e0013002e480031a5001a003060003202001a002ea100320400150030bb003333001a002eb60032ea0001002ead0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q371 : Good s t371 := shift hs t371 1081376 0x127c0074e500080016240057d700050011eb0057fa001c00165200583a000900126c00585e00120015ab00323f0015001490003192000a002090003290000f001b2e0031f4001800204d003202000d001bcd003204001a001bc70032a90007001bcc00321e000500178800324800020020b00033330016001c4e0032ea000d001c830033b6000d00303d0016ab0018002e480012d80017002b9f00130d000f0030600017b80009002ea10013d10013002e830017f60013002e660017f4001b002c0b0013bb0013002bd200182600140030bb00235e0005002eb6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q372 : Good s t372 := shift hs t372 1081376 0x103100587b00100016240057d7000a0011eb0057fa001800165200583a001700126c00585e000a00112d00349f00070015ab00323f00120019170031ac001d0018d20031a80003001490003192001200195d0031cd000900151a0031ba001200208b0031a60018001b700031a5000d0020540031db0019001c070031f90002002090003290001e001b2e0031f4000f00204d0032020016001bcd0032040010001bc70032a90003001bcc00321e000d00178800324800180020b00033330008001c4e0032ea000d001c830033b6001d00303d0016ab000600304100127c0003002e710012fc0006002e480012d80012002b9f00130d0017003070001a5b0009002ed70015e2001b002e8e001a890002002ea10013d10002002e830017f6000b002e660017f40001002c0b0013bb0003002bd2001826000b0030bb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q373 : Good s t373 := shift hs t373 1082400 0x11eb0074e50003001b2e0057d7000e001bcc00583a001900178800585e0013002e580031a5001a002e5d003202001a002bcc0032040015002e66003333001a002c0b0032ea0001002bd20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q374 : Good s t374 := shift hs t374 1082368 0x12480074e500080015e90057d700050015ba0057fa001c0011eb00583a000900124b00585e001200115b00323f00150018c0003192000a002033003290000f001fe00031f40018001b2e003202000d001bc6003204001a00200b0032a90007001bc700321e0005001bc10032480002001bcc00333300160017880032ea000d001be90033b6000d0030270016ab0018002e580012d80017002e7000130d000f002e5d0017b80009002bcc0013d10013002e780017f60013002e790017f4001b002bd30013bb0013002e8c0018260014002e6600235e0005002c0b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q375 : Good s t375 := shift hs t375 1082368 0xfff00587b00100015e90057d7000a0015ba0057fa00180011eb00583a001700124b00585e000a000dae00349f000700115b00323f00120019ab0031ac001d0018930031a800030018c000319200120014900031cd00090014bd0031ba0012001fdd0031a600180020460031a5000d001b700031db0019001bba0031f90002002033003290001e001fe00031f4000f001b2e0032020016001bc6003204001000200b0032a90003001bc700321e000d001bc10032480018001bcc00333300080017880032ea000d001be90033b6001d0030270016ab0006002e4f00127c0003002e610012fc0006002e580012d80012002e7000130d0017002e48001a5b0009002b9f0015e2001b002e57001a890002002bcc0013d10002002e780017f6000b002e790017f40001002bd30013bb0003002e8c001826000b002e6600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q376 : Good s t376 := shift hs t376 1083392 0x15ba0074e50003001fe00057d7000e001bc700583a0019001bc100585e00130030450031a5001a002e54003202001a002e6d0032040015002e79003333001a002bd30032ea0001002e8c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q377 : Good s t377 := shift hs t377 1082368 0x12480074e500020015d90057e4001c0015e90057d700040015ba0057fa001b0011eb00583a001600124b00585e000d000dae00349f001500115b00323f000a0019ab0031ac000a0018c00031920015001fdd0031a60018001b700031db0005001bba0031f900020020330032900013001fe00031f40009001b2e0032020018001bc6003204001100200b0032a90014001bc700321e0002001bc1003248000c001bcc00333300060017880032ea000b001be90033b6000b0030270016ab00070030450016fc0018002e48001a5b001b002b9f0015e20013002e57001a890014002e5400139a0018002e6d0013970011002e5d0017b8000e002bcc0013d1000b002e780017f6000b002e790017f4001c002bd30013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p78 : Good s v78 := Short.verify (d:=stride) hs stream_ok v78 [(0x6c0dd0280dac0400ee705c15d03c2a80804e0c6dddc7f50d86ddeee1c0900400000000000000000,packedGroup3), (0xeef8bad93d50a2ec1f1e039840012003000780000018006d80a83800000b0010004400002a05280d,group4), (0x9f9223faa4aba0512dde5e5a6c5720259f66336b8a9456ed96510b538012300002ae912dc8c06743,group5), (0xd6907c1da007400d800038000000ba48201b9f5e5d28c20783d6e22d1d4d75dd05f2c6e1c4d1f30d,group6)] (Packet.add 10 q370 (Packet.add 2 q371 (Packet.add 28 q372 (Packet.add 30 q373 (Packet.add 29 q374 (Packet.add 3 q375 (Packet.add 12 q376 (Packet.add 16 q377 (partial_zero s))))))))) (by decide +kernel)
lemma q378 : Good s t378 := Bundle.recover ready fiveMask_ok wiredM3R3S0 10 (by decide) t378 p62 (by decide +kernel) (by decide +kernel)
lemma q379 : Good s t379 := shift hs t379 1082369 0x124b0074e50003001bc60057d7000e00178800583a0019001be900585e0013002e700031a5001a002bcc003202001a002e780032040015002c0b003333001a002bd20032ea0001002e930033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p79 : Good s v79 := Short.verify (d:=stride) hs stream_ok v79 [(0x380c18200a980304c4906c1cf014e48340aeb5dbd94847a97792515280307000000000000000000,packedGroup3), (0x5a329300d5e010e1bd80001330006007400e00000012005ca0f03a0000170018006c00002c0ad417,group4), (0xace6772d6e7a76336fe6ac030f7ca2da805f7432e04f43da2a25e99b40b8000029e05cad5305def,group5), (0x782a009ee004000168004a8000000ae023e58106de213773053024b40409a603e3803ea9da80d370,group6)] (Packet.add 30 q378 (Packet.add 27 q370 (Packet.add 20 q371 (Packet.add 19 q372 (Packet.add 14 q379 (Packet.add 30 q373 (Packet.add 19 q374 (Packet.add 25 q375 (Packet.add 17 q376 (Packet.add 11 q377 (Packet.add 17 p78 (partial_zero s)))))))))))) (by decide +kernel)
lemma q380 : Good s t380 := Bundle.recover ready fiveMask_ok wiredM3R12S0 10 (by decide) t380 p53 (by decide +kernel) (by decide +kernel)
lemma q381 : Good s t381 := Bundle.recover ready fiveMask_ok wiredM3R6S0 15 (by decide) t381 p27 (by decide +kernel) (by decide +kernel)
lemma p80 : Good s v80 := Short.verify (d:=stride) hs stream_ok v80 [(0x140f382004481c0659e03c110012858220dfa126faa765f5d579c79e00006000000000000000000,packedGroup3), (0x532043d92ce00f9d21e80316d0036003400480000030003220302a0000050018003000001c0b3007,group4), (0xb85ba2980f6ee73a8ddb5a287b908403f5ca3356b727ae60424709796c03d8000993cb09e680165c,group5), (0xdf9c05b32001400d0000080000023838277894501a40bacb6ab4c4563a853e2a91e61ea8d2344793,group6)] (Packet.add 4 q380 (Packet.add 27 q381 (Packet.add 1 q370 (Packet.add 25 q371 (Packet.add 23 q372 (Packet.add 16 q379 (Packet.add 27 q373 (Packet.add 8 q374 (Packet.add 25 q375 (Packet.add 28 q376 (Packet.add 2 q377 (Packet.add 3 p78 (Packet.add 17 p79 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q382 : Good s t382 := Bundle.recover ready fiveMask_ok wiredM3R0S0 10 (by decide) t382 p62 (by decide +kernel) (by decide +kernel)
lemma p81 : Good s v81 := Short.verify (d:=stride) hs stream_ok v81 [(0x7807a01e03240d0198e0780f101733020068b18c1a6b9b005a692bac81004c00000000000000000,packedGroup3), (0x35b53c8b0d4170ccbab0061240036006800a80000004003ea0900e00001d0014002400000c0dd41e,group4), (0x69d0f38b5945f4554e2a969d83c448126472ad42d4372a57c5a8ce6bc0090000a5ec8a387e072e5,group5), (0x54480672c002800e4460e6c00003be3802592edba2d990ccedb0057cc06ca5d82639b9f6af5dbe1d,group6)] (Packet.add 2 q382 (Packet.add 29 q380 (Packet.add 6 q370 (Packet.add 22 q371 (Packet.add 19 q372 (Packet.add 12 q379 (Packet.add 18 q373 (Packet.add 16 q374 (Packet.add 22 q375 (Packet.add 4 q376 (Packet.add 9 q377 (Packet.add 9 p78 (Packet.add 22 p79 (Packet.add 21 p80 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q383 : Good s t383 := Bundle.recover ready fiveMask_ok wiredM3R3S0 15 (by decide) t383 p60 (by decide +kernel) (by decide +kernel)
lemma q384 : Good s t384 := Bundle.recover ready fiveMask_ok wiredM3R6S0 20 (by decide) t384 q139 (by decide +kernel) (by decide +kernel)
lemma p82 : Good s v82 := Short.verify (d:=stride) hs stream_ok v82 [(0x381578260504090448801415580bbe02a0ba989e6fdb5ca0dbaf651c81501400000000000000000,packedGroup3), (0x8879ca9108819e33b60000770006002c00e8000002e003180302200000e000000500000300a300b,group4), (0x70b3394721a4000b092fd0683f5689bf560e44420c2dc77336abc4d3cc1c0000001e5506ba40155c,group5), (0x381c05b5a0010004f40075000000f8103883ca7a42dda7b06e424ef2a86ee8294cd8349d6bcb05e7,group6)] (Packet.add 2 q383 (Packet.add 29 q384 (Packet.add 9 q370 (Packet.add 6 q371 (Packet.add 8 q372 (Packet.add 27 q379 (Packet.add 26 q373 (Packet.add 14 q374 (Packet.add 19 q375 (Packet.add 3 q376 (Packet.add 25 q377 (Packet.add 26 p78 (Packet.add 20 p79 (Packet.add 25 p80 (Packet.add 3 p81 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q385 : Good s t385 := Bundle.recover ready fiveMask_ok wiredM3R0S0 15 (by decide) t385 p60 (by decide +kernel) (by decide +kernel)
lemma q386 : Good s t386 := Bundle.recover ready fiveMask_ok wiredM3R3S0 20 (by decide) t386 p27 (by decide +kernel) (by decide +kernel)
lemma p83 : Good s v83 := Short.verify (d:=stride) hs stream_ok v83 [(0x17803c0490170228d028043011d601a0673c37e06e82ec5ce78f5681a00000000000000000000,packedGroup3), (0x24e88a4d9669911f5998016c4003a001400400000032006fa0400a000015003a0010000010016815,group4), (0xc836c006b1640ef840dbb98f429bc7ad0cd515e1e5eeb4db3591e3053013e00006895805950048d2,group5), (0x3b0e0aaf8004400ea880d5c00001a4580146cec2d02f8b588d4e369d0c084c2e27006c06e37b940d,group6)] (Packet.join (Packet.add 30 q385 (Packet.add 1 q386 (Packet.add 30 q384 (Packet.add 10 q381 (Packet.add 6 q370 (Packet.add 26 q371 (Packet.add 11 q372 (Packet.add 17 q379 (Packet.add 26 q373 (Packet.add 26 q374 (Packet.add 12 q375 (Packet.add 29 q377 (Packet.add 22 p78 (Packet.add 17 p79 (Packet.add 28 p80 (Packet.add 12 p81 (partial_zero s))))))))))))))))) (Packet.add 6 p82 (partial_zero s))) (by decide +kernel)
lemma q387 : Good s t387 := Bundle.recover ready fiveMask_ok wiredM3R9S0 5 (by decide) t387 p26 (by decide +kernel) (by decide +kernel)
lemma q388 : Good s t388 := shift hs t388 1048579 0x1e5e0074e500030020da0057d7000e00241600583a00190027eb00585e00130030720031a5001a002eac003202001a00308e003204001500318c003333001a0031850032ea000100338b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q389 : Good s t389 := shift hs t389 1048610 0x19b50074e50003001c830057d7000e0023e200583a001900241600585e0013002ea90031a5001a002ead003202001a002eac003204001500318b003333001a00318c0032ea00010031850033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q390 : Good s t390 := shift hs t390 1048641 0x19dd0074e50003001c4e0057d7000e0023ee00583a00190023e200585e0013002e9a0031a5001a002eb6003202001a002ead003204001500318e003333001a00318b0032ea000100318c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q391 : Good s t391 := shift hs t391 1048672 0x1e3f0074e500030020b00057d7000e00278b00583a00190023ee00585e00130030740031a5001a0030bb003202001a002eb6003204001500335f003333001a00318e0032ea000100318b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q392 : Good s t392 := shift hs t392 1048640 0x1a5b0074e500080016520057d700050016930057fa001c001e3f00583a00090019dd00585e0012001aec00323f00150019b1003192000a00204d003290000f001bcc0031f400180020b0003202000d001c4e003204001a0020af0032a9000700234600321e0005001c81003248000200278b00333300160023ee0032ea000d0023e20033b6000d0030510016ab00180030740012d80017002e9a00130d000f0030bb0017b80009002eb60013d10013002ead0017f600130030920017f4001b002eca0013bb0013002ee5001826001400335f00235e000500318e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q393 : Good s t393 := shift hs t393 1048640 0x143d00587b00100016520057d7000a0016930057fa0018001e3f00583a00170019dd00585e000a00158500349f0007001aec00323f0012001e0a0031ac001d00195d0031a800030019b10031920012001e400031cd00090019cf0031ba00120020540031a6001800215d0031a5000d0027b40031db00190023cc0031f9000200204d003290001e001bcc0031f4000f0020b00032020016001c4e00320400100020af0032a9000300234600321e000d001c81003248001800278b00333300080023ee0032ea000d0023e20033b6001d0030510016ab000600307000127c0003002ed70012fc00060030740012d80012002e9a00130d0017003350001a5b00090031790015e2001b00317b001a890002002eb60013d10002002ead0017f6000b0030920017f40001002eca0013bb0003002ee5001826000b00335f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q394 : Good s t394 := shift hs t394 1049602 0x16910074e50003001be90057d7000e001f1b00583a00190020cd00585e00130030660031a5001a002bd2003202001a002e930032040015002ee5003333001a002eb90032ea00010030a50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q395 : Good s t395 := shift hs t395 1049633 0x12cc0074e500030017880057d7000e001c8100583a0019001f1b00585e0013002eaa0031a5001a002c0b003202001a002bd20032040015002eca003333001a002ee50032ea0001002eb90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q396 : Good s t396 := shift hs t396 1049632 0x12d80074e500080011eb0057d7000500167b0057fa001c00169300583a00090012cc00585e00120015bb00323f00150018f3003192000a001b2e003290000f001bc70031f40018001bcc003202000d001788003204001a0020c20032a900070020af00321e0005001c6700324800020023460033330016001c810032ea000d001f1b0033b6000d002e4e0016ab00180030640012d80017002eaa00130d000f002e660017b80009002c0b0013d10013002bd20017f600130030970017f4001b002eba0013bb0013002ebc001826001400309200235e0005002eca001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q397 : Good s t397 := shift hs t397 1049632 0x104f00587b00100011eb0057d7000a00167b0057fa001800169300583a00170012cc00585e000a00112000349f00070015bb00323f00120018f40031ac001d0014900031a800030018f300319200120019b10031cd00090015280031ba0012001b700031a600180020b50031a5000d00215d0031db0019001c7d0031f90002001b2e003290001e001bc70031f4000f001bcc003202001600178800320400100020c20032a900030020af00321e000d001c6700324800180023460033330008001c810032ea000d001f1b0033b6001d002e4e0016ab0006002e4800127c0003002b9f0012fc00060030640012d80012002eaa00130d0017003074001a5b0009002e9a0015e2001b002ea9001a890002002c0b0013d10002002bd20017f6000b0030970017f40001002eba0013bb0003002ebc001826000b00309200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q398 : Good s t398 := shift hs t398 1050625 0x168a0074e50003001bc10057d7000e001c6700583a00190020d400585e001300306a0031a5001a002bd3003202001a002e8c0032040015002eba003333001a002ebc0032ea00010030930033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q399 : Good s t399 := shift hs t399 1050656 0x167b0074e50003001bc70057d7000e0020af00583a0019001c6700585e001300307d0031a5001a002e79003202001a002bd30032040015003097003333001a002eba0032ea0001002ebc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q400 : Good s t400 := shift hs t400 1050624 0x16fc0074e500080015ba0057d70005001b6d0057fa001c00167b00583a000900168a00585e001200160200323f0015001dff003192000a001fe0003290000f00200b0031f40018001bc7003202000d001bc1003204001a0024e30032a900070020c200321e00050020b100324800020020af0033330016001c670032ea000d0020d40033b6000d00302b0016ab001800307d0012d8001700306a00130d000f002e790017b80009002bd30013d10013002e8c0017f600130030750017f4001b002eb50013bb0013003086001826001400309700235e0005002eba001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q401 : Good s t401 := shift hs t401 1050624 0x140200587b00100015ba0057d7000a001b6d0057fa001800167b00583a001700168a00585e000a0010f900349f000700160200323f0012001d750031ac001d0018c00031a80003001dff00319200120018f30031cd00090019640031ba00120020460031a600180024b00031a5000d0020b50031db00190020cf0031f90002001fe0003290001e00200b0031f4000f001bc70032020016001bc100320400100024e30032a900030020c200321e000d0020b100324800180020af0033330008001c670032ea000d0020d40033b6001d00302b0016ab0006002e5800127c0003002e700012fc000600307d0012d8001200306a00130d0017003064001a5b0009002eaa0015e2001b003066001a890002002bd30013d10002002e8c0017f6000b0030750017f40001002eb50013bb0003003086001826000b00309700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q402 : Good s t402 := shift hs t402 1051648 0x1b6d0074e5000300200b0057d7000e0020c200583a00190020b100585e00130031eb0031a5001a002e74003202001a002e7b0032040015003075003333001a002eb50032ea00010030860033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q403 : Good s t403 := shift hs t403 1050624 0x16fc0074e50002001ae90057e4001c0015ba0057d70004001b6d0057fa001b00167b00583a001600168a00585e000d0010f900349f001500160200323f000a001d750031ac000a001dff00319200150020460031a600180020b50031db00050020cf0031f90002001fe0003290001300200b0031f40009001bc70032020018001bc100320400110024e30032a900140020c200321e00020020b1003248000c0020af0033330006001c670032ea000b0020d40033b6000b00302b0016ab00070031eb0016fc0018003064001a5b001b002eaa0015e20013003066001a890014002e7400139a0018002e7b0013970011002e790017b8000e002bd30013d1000b002e8c0017f6000b0030750017f4001c002eb50013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p84 : Good s v84 := Short.verify (d:=stride) hs stream_ok v84 [(0x5d3d6293238c934db26011c95996ec582c521a3cd840000000000000000000000000000000000000,packedGroup0), (0x19,packedGroup1), (0x2378c418c646eedc2121905c3f6bf1bc00cdbe84c000000000000000000140000000,packedGroup2), (0xc11902c01901604b6402c0e58318401e02e4d3f6e7a8d53ee2c658d00f04400000000000000000,packedGroup3), (0x41f75da122c9da56ae3801429b02406f400d940005d605bde005bc0f017701b40bc80c783807bc17,group4), (0x166b976055e8af266a05c6e263590042c6f4f6cd92949e882f470979641e280002719700c05002d3,group5), (0x95c000008000000000000000000124e0187b417a1b895cf153c82c42822d9c0d95bee2b2df96e220,group6)] (Packet.join (Packet.add 26 q387 (Packet.add 29 q388 (Packet.add 2 q389 (Packet.add 19 q390 (Packet.add 20 q391 (Packet.add 17 q392 (Packet.add 6 q393 (Packet.add 28 q394 (Packet.add 29 q395 (Packet.add 12 q396 (Packet.add 16 q397 (Packet.add 2 q398 (Packet.add 3 q399 (Packet.add 1 q400 (Packet.add 11 q401 (Packet.add 30 q402 (partial_zero s))))))))))))))))) (Packet.add 3 q403 (Packet.add 9 q384 (Packet.add 4 q381 (Packet.add 30 q370 (Packet.add 18 q371 (Packet.add 26 q372 (Packet.add 19 q379 (Packet.add 28 q373 (Packet.add 24 q374 (Packet.add 8 q375 (Packet.add 3 q376 (Packet.add 8 q377 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q404 : Good s t404 := Bundle.recover ready fiveMask_ok wiredM3R12S0 15 (by decide) t404 p84 (by decide +kernel) (by decide +kernel)
lemma q405 : Good s t405 := shift hs t405 1073741827 0x18720074e50003001d8a0057d7000e001dd200583a001900228100585e0013002c300031a5001a002cc0003202001a002f250032040015002f63003333001a002f510032ea000100314a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q406 : Good s t406 := shift hs t406 1073741858 0x14310074e5000300191d0057d7000e001e8700583a0019001dd200585e00130029030031a5001a002ccc003202001a002cc00032040015002fbd003333001a002f630032ea0001002f510033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q407 : Good s t407 := shift hs t407 1073741889 0x145c0074e5000300190a0057d7000e001e1c00583a0019001e8700585e00130029560031a5001a002cfc003202001a002ccc0032040015002f96003333001a002fbd0032ea0001002f630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q408 : Good s t408 := shift hs t408 1073741920 0x18d90074e50003001db00057d7000e0022cf00583a0019001e1c00585e0013002c980031a5001a002f50003202001a002cfc003204001500314e003333001a002f960032ea0001002fbd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q409 : Good s t409 := shift hs t409 1073741888 0x14dc0074e500080013c50057d700050013ce0057fa001c0018d900583a000900145c00585e001200191800323f0015001749003192000a001d56003290000f0018d30031f40018001db0003202000d00190a003204001a001d730032a90007001db100321e000500195200324800020022cf0033330016001e1c0032ea000d001e870033b6000d002c7f0016ab0018002c980012d8001700295600130d000f002f500017b80009002cfc0013d10013002ccc0017f60013002f410017f4001b002d670013bb0013002d02001826001400314e00235e0005002f96001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q410 : Good s t410 := shift hs t410 1073741888 0x12c200587b00100013c50057d7000a0013ce0057fa00180018d900583a001700145c00585e000a00144c00349f000700191800323f00120017230031ac001d0017620031a800030017490031920012001c510031cd000900183f0031ba00120018870031a600180018530031a5000d001d9e0031db001900193e0031f90002001d56003290001e0018d30031f4000f001db0003202001600190a0032040010001d730032a90003001db100321e000d00195200324800180022cf0033330008001e1c0032ea000d001e870033b6001d002c7f0016ab0006002c9000127c00030029400012fc0006002c980012d8001200295600130d0017002f1f001a5b0009002ceb0015e2001b002cf0001a890002002cfc0013d10002002ccc0017f6000b002f410017f40001002d670013bb0003002d02001826000b00314e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q411 : Good s t411 := shift hs t411 1073742881 0x10200074e500030014570057d7000e00195200583a00190018f000585e001300290e0031a5001a002999003202001a0029480032040015002d67003333001a002d020032ea0001002d040033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q412 : Good s t412 := shift hs t412 1073742912 0x13ce0074e500030018d30057d7000e001db100583a001900195200585e0013002c580031a5001a002d03003202001a0029990032040015002f41003333001a002d670032ea0001002d020033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q413 : Good s t413 := shift hs t413 1073742880 0x109d0074e50008000fcf0057d700050013a60057fa001c0013ce00583a000900102000585e001200143200323f001500175b003192000a0018bd003290000f0019600031f400180018d3003202000d001457003204001a001d6d0032a90007001d7300321e00050019140032480002001db100333300160019520032ea000d0018f00033b6000d0028f00016ab0018002c580012d8001700290e00130d000f002d030017b800090029990013d100130029480017f60013002f5e0017f4001b002d110013bb0013002cd80018260014002f4100235e0005002d67001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q414 : Good s t414 := shift hs t414 1073742880 0xf3c00587b0010000fcf0057d7000a0013a60057fa00180013ce00583a001700102000585e000a000fae00349f000700143200323f00120012420031ac001d0012ba0031a8000300175b00319200120017490031cd000900136f0031ba00120013aa0031a600180018100031a5000d0018530031db00190013f10031f900020018bd003290001e0019600031f4000f0018d300320200160014570032040010001d6d0032a90003001d7300321e000d0019140032480018001db100333300080019520032ea000d0018f00033b6001d0028f00016ab000600287f00127c00030024ff0012fc0006002c580012d8001200290e00130d0017002c98001a5b00090029560015e2001b002903001a8900020029990013d100020029480017f6000b002f5e0017f40001002d110013bb0003002cd8001826000b002f4100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q415 : Good s t415 := shift hs t415 1073743873 0x13bd0074e500030018800057d7000e00191400583a0019001d8d00585e0013002c720031a5001a002992003202001a002c7e0032040015002d11003333001a002cd80032ea0001002f0a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q416 : Good s t416 := shift hs t416 1073743904 0x13a60074e500030019600057d7000e001d7300583a001900191400585e0013002c520031a5001a002c9e003202001a0029920032040015002f5e003333001a002d110032ea0001002cd80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q417 : Good s t417 := shift hs t417 1073743872 0x140d0074e5000800134f0057d700050017eb0057fa001c0013a600583a00090013bd00585e00120014a800323f0015001bd7003192000a001cf2003290000f001d100031f40018001960003202000d001880003204001a0021e90032a90007001d6d00321e0005001d850032480002001d7300333300160019140032ea000d001d8d0033b6000d002be80016ab0018002c520012d80017002c7200130d000f002c9e0017b800090029920013d10013002c7e0017f60013002f460017f4001b002d170013bb0013002f4b0018260014002f5e00235e0005002d11001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q418 : Good s t418 := shift hs t418 1073743872 0x126600587b001000134f0057d7000a0017eb0057fa00180013a600583a00170013bd00585e000a000fa700349f00070014a800323f00120016120031ac001d0016fa0031a80003001bd7003192001200175b0031cd00090017e00031ba00120017580031a60018001c6e0031a5000d0018100031db00190018450031f90002001cf2003290001e001d100031f4000f001960003202001600188000320400100021e90032a90003001d6d00321e000d001d850032480018001d7300333300080019140032ea000d001d8d0033b6001d002be80016ab00060028c100127c00030028bb0012fc0006002c520012d80012002c7200130d0017002c58001a5b000900290e0015e2001b002c6e001a8900020029920013d10002002c7e0017f6000b002f460017f40001002d170013bb0003002f4b001826000b002f5e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q419 : Good s t419 := shift hs t419 1073744896 0x17eb0074e50003001d100057d7000e001d6d00583a0019001d8500585e0013002ee00031a5001a002cc1003202001a002cba0032040015002f46003333001a002d170032ea0001002f4b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q420 : Good s t420 := shift hs t420 1073743872 0x140d0074e5000200129d0057e4001c00134f0057d700040017eb0057fa001b0013a600583a00160013bd00585e000d000fa700349f00150014a800323f000a0016120031ac000a001bd700319200150017580031a600180018100031db00050018450031f90002001cf20032900013001d100031f40009001960003202001800188000320400110021e90032a90014001d6d00321e0002001d85003248000c001d7300333300060019140032ea000b001d8d0033b6000b002be80016ab0007002ee00016fc0018002c58001a5b001b00290e0015e20013002c6e001a890014002cc100139a0018002cba0013970011002c9e0017b8000e0029920013d1000b002c7e0017f6000b002f460017f4001c002d170013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q421 : Good s t421 := Bundle.recover ready fiveMask_ok wiredM3R18S0 0 (by decide) t421 q30 (by decide +kernel) (by decide +kernel)
lemma q422 : Good s t422 := shift hs t422 1073774594 0x13480074e50003001d2d0057d7000e00191d00583a0019001d8a00585e00130028580031a5001a002ca4003202001a002f030032040015002ccc003333001a002cc00032ea0001002f250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q423 : Good s t423 := shift hs t423 1073774625 0x10100074e500030018d40057d7000e00190a00583a001900191d00585e00130024ff0031a5001a002c95003202001a002ca40032040015002cfc003333001a002ccc0032ea0001002cc00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q424 : Good s t424 := shift hs t424 1073774656 0x13c50074e50003001d560057d7000e001db000583a001900190a00585e001300287f0031a5001a002f33003202001a002c950032040015002f50003333001a002cfc0032ea0001002ccc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q425 : Good s t425 := shift hs t425 1073774624 0x106d0074e500080013320057d70005000fcf0057fa001c0013c500583a000900101000585e001200146300323f00150012ba003192000a001d02003290000f0018bd0031f40018001d56003202000d0018d4003204001a0019600032a900070018d300321e00050014570032480002001db0003333001600190a0032ea000d00191d0033b6000d002c150016ab001800287f0012d800170024ff00130d000f002f330017b80009002c950013d10013002ca40017f60013002d030017f4001b0029990013bb00130029480018260014002f5000235e0005002cfc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q426 : Good s t426 := shift hs t426 1073774624 0xf4000587b00100013320057d7000a000fcf0057fa00180013c500583a001700101000585e000a000fb000349f000700146300323f00120012900031ac001d0016d30031a800030012ba00319200120017620031cd00090013780031ba00120017df0031a600180013aa0031a5000d0018870031db00190013e50031f90002001d02003290001e0018bd0031f4000f001d5600320200160018d400320400100019600032a900030018d300321e000d0014570032480018001db0003333000800190a0032ea000d00191d0033b6001d002c150016ab0006002c6600127c00030029050012fc000600287f0012d800120024ff00130d0017002c90001a5b00090029400015e2001b0028dd001a890002002c950013d10002002ca40017f6000b002d030017f400010029990013bb0003002948001826000b002f5000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells7 : List ℕ := [rawCell448, rawCell449, rawCell450, rawCell451, rawCell452, rawCell453, rawCell454, rawCell455, rawCell456, rawCell457, rawCell458, rawCell459, rawCell460, rawCell461, rawCell462, rawCell463, rawCell464, rawCell465, rawCell466, rawCell467, rawCell468, rawCell469, rawCell470, rawCell471, rawCell472, rawCell473, rawCell474, rawCell475, rawCell476, rawCell477, rawCell478, rawCell479, rawCell480, rawCell481, rawCell482, rawCell483, rawCell484, rawCell485, rawCell486, rawCell487, rawCell488, rawCell489, rawCell490, rawCell491, rawCell492, rawCell493, rawCell494, rawCell495, rawCell496, rawCell497, rawCell498, rawCell499, rawCell500, rawCell501, rawCell502, rawCell503, rawCell504, rawCell505, rawCell506, rawCell507, rawCell508, rawCell509, rawCell510, rawCell511]
def group7 : Short.Bucket s stream stride := ⟨cells7,by decide +kernel,directPush (x:=rawCell448) (by decide +kernel) q370 (directPush (x:=rawCell449) (by decide +kernel) q371 (directPush (x:=rawCell450) (by decide +kernel) q372 (directPush (x:=rawCell451) (by decide +kernel) q373 (directPush (x:=rawCell452) (by decide +kernel) q374 (directPush (x:=rawCell453) (by decide +kernel) q375 (directPush (x:=rawCell454) (by decide +kernel) q376 (directPush (x:=rawCell455) (by decide +kernel) q377 (directPush (x:=rawCell456) (by decide +kernel) p78 (directPush (x:=rawCell457) (by decide +kernel) q378 (directPush (x:=rawCell458) (by decide +kernel) q379 (directPush (x:=rawCell459) (by decide +kernel) p79 (directPush (x:=rawCell460) (by decide +kernel) q380 (directPush (x:=rawCell461) (by decide +kernel) q381 (directPush (x:=rawCell462) (by decide +kernel) p80 (directPush (x:=rawCell463) (by decide +kernel) q382 (directPush (x:=rawCell464) (by decide +kernel) p81 (directPush (x:=rawCell465) (by decide +kernel) q383 (directPush (x:=rawCell466) (by decide +kernel) q384 (directPush (x:=rawCell467) (by decide +kernel) p82 (directPush (x:=rawCell468) (by decide +kernel) q385 (directPush (x:=rawCell469) (by decide +kernel) q386 (directPush (x:=rawCell470) (by decide +kernel) p83 (directPush (x:=rawCell471) (by decide +kernel) q387 (directPush (x:=rawCell472) (by decide +kernel) q388 (directPush (x:=rawCell473) (by decide +kernel) q389 (directPush (x:=rawCell474) (by decide +kernel) q390 (directPush (x:=rawCell475) (by decide +kernel) q391 (directPush (x:=rawCell476) (by decide +kernel) q392 (directPush (x:=rawCell477) (by decide +kernel) q393 (directPush (x:=rawCell478) (by decide +kernel) q394 (directPush (x:=rawCell479) (by decide +kernel) q395 (directPush (x:=rawCell480) (by decide +kernel) q396 (directPush (x:=rawCell481) (by decide +kernel) q397 (directPush (x:=rawCell482) (by decide +kernel) q398 (directPush (x:=rawCell483) (by decide +kernel) q399 (directPush (x:=rawCell484) (by decide +kernel) q400 (directPush (x:=rawCell485) (by decide +kernel) q401 (directPush (x:=rawCell486) (by decide +kernel) q402 (directPush (x:=rawCell487) (by decide +kernel) q403 (directPush (x:=rawCell488) (by decide +kernel) p84 (directPush (x:=rawCell489) (by decide +kernel) q404 (directPush (x:=rawCell490) (by decide +kernel) q405 (directPush (x:=rawCell491) (by decide +kernel) q406 (directPush (x:=rawCell492) (by decide +kernel) q407 (directPush (x:=rawCell493) (by decide +kernel) q408 (directPush (x:=rawCell494) (by decide +kernel) q409 (directPush (x:=rawCell495) (by decide +kernel) q410 (directPush (x:=rawCell496) (by decide +kernel) q411 (directPush (x:=rawCell497) (by decide +kernel) q412 (directPush (x:=rawCell498) (by decide +kernel) q413 (directPush (x:=rawCell499) (by decide +kernel) q414 (directPush (x:=rawCell500) (by decide +kernel) q415 (directPush (x:=rawCell501) (by decide +kernel) q416 (directPush (x:=rawCell502) (by decide +kernel) q417 (directPush (x:=rawCell503) (by decide +kernel) q418 (directPush (x:=rawCell504) (by decide +kernel) q419 (directPush (x:=rawCell505) (by decide +kernel) q420 (directPush (x:=rawCell506) (by decide +kernel) q421 (directPush (x:=rawCell507) (by decide +kernel) q422 (directPush (x:=rawCell508) (by decide +kernel) q423 (directPush (x:=rawCell509) (by decide +kernel) q424 (directPush (x:=rawCell510) (by decide +kernel) q425 (directPush (x:=rawCell511) (by decide +kernel) q426 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q427 : Good s t427 := shift hs t427 1073775617 0xfd50074e500030018660057d7000e00145700583a001900183900585e00130028bb0031a5001a0029ac003202001a002c8c0032040015002999003333001a0029480032ea0001002c790033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q428 : Good s t428 := shift hs t428 1073775648 0xfcf0074e500030018bd0057d7000e0018d300583a001900145700585e00130028c10031a5001a002ca9003202001a0029ac0032040015002d03003333001a0029990032ea00010029480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q429 : Good s t429 := shift hs t429 1073775616 0x10370074e500080013110057d7000500134f0057fa001c000fcf00583a0009000fd500585e001200109b00323f00150016fa003192000a001cf8003290000f001cf20031f400180018bd003202000d001866003204001a001d100032a9000700196000321e000500188000324800020018d300333300160014570032ea000d0018390033b6000d002c440016ab00180028c10012d800170028bb00130d000f002ca90017b800090029ac0013d10013002c8c0017f60013002c9e0017f4001b0029920013bb0013002c7e0018260014002d0300235e0005002999001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q430 : Good s t430 := shift hs t430 1073775616 0xede00587b00100013110057d7000a00134f0057fa0018000fcf00583a0017000fd500585e000a000ce500349f000700109b00323f001200120b0031ac001d0017020031a800030016fa00319200120012ba0031cd00090012fb0031ba001200179f0031a600180017580031a5000d0013aa0031db001900136d0031f90002001cf8003290001e001cf20031f4000f0018bd00320200160018660032040010001d100032a9000300196000321e000d00188000324800180018d300333300080014570032ea000d0018390033b6001d002c440016ab000600296000127c00030028b40012fc00060028c10012d800120028bb00130d001700287f001a5b00090024ff0015e2001b002858001a8900020029ac0013d10002002c8c0017f6000b002c9e0017f400010029920013bb0003002c7e001826000b002d0300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q431 : Good s t431 := shift hs t431 1073776640 0x134f0074e50003001cf20057d7000e00196000583a001900188000585e0013002bf60031a5001a002caa003202001a002ccd0032040015002c9e003333001a0029920032ea0001002c7e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q432 : Good s t432 := shift hs t432 1073775616 0x10370074e50002000f320057e4001c0013110057d7000400134f0057fa001b000fcf00583a0016000fd500585e000d000ce500349f001500109b00323f000a00120b0031ac000a0016fa003192001500179f0031a600180013aa0031db000500136d0031f90002001cf80032900013001cf20031f400090018bd00320200180018660032040011001d100032a9001400196000321e0002001880003248000c0018d300333300060014570032ea000b0018390033b6000b002c440016ab0007002bf60016fc001800287f001a5b001b0024ff0015e20013002858001a890014002caa00139a0018002ccd0013970011002ca90017b8000e0029ac0013d1000b002c8c0017f6000b002c9e0017f4001c0029920013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q433 : Good s t433 := Bundle.recover ready fiveMask_ok wiredM3R18S0 5 (by decide) t433 q42 (by decide +kernel) (by decide +kernel)
lemma q434 : Good s t434 := shift hs t434 1073807361 0x137c0074e50003001d200057d7000e0018d400583a0019001d2d00585e00130028b40031a5001a002ca1003202001a002f450032040015002c95003333001a002ca40032ea0001002f030033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q435 : Good s t435 := shift hs t435 1073807392 0x13320074e50003001d020057d7000e001d5600583a00190018d400585e00130029600031a5001a002f18003202001a002ca10032040015002f33003333001a002c950032ea0001002ca40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q436 : Good s t436 := shift hs t436 1073807360 0x13ea0074e5000800174d0057d700050013110057fa001c00133200583a000900137c00585e001200146400323f0015001702003192000a0021b2003290000f001cf80031f40018001d02003202000d001d20003204001a001cf20032a900070018bd00321e00050018660032480002001d5600333300160018d40032ea000d001d2d0033b6000d002ea70016ab00180029600012d800170028b400130d000f002f180017b80009002ca10013d10013002f450017f60013002ca90017f4001b0029ac0013bb0013002c8c0018260014002f3300235e0005002c95001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q437 : Good s t437 := shift hs t437 1073807360 0x120e00587b001000174d0057d7000a0013110057fa001800133200583a001700137c00585e000a000f8c00349f000700146400323f001200162d0031ac001d001ba10031a8000300170200319200120016d30031cd00090016ee0031ba0012001c600031a6001800179f0031a5000d0017df0031db00190017fb0031f900020021b2003290001e001cf80031f4000f001d020032020016001d200032040010001cf20032a900030018bd00321e000d0018660032480018001d5600333300080018d40032ea000d001d2d0033b6001d002ea70016ab0006002c5f00127c0003002c320012fc00060029600012d800120028b400130d0017002c66001a5b00090029050015e2001b002c0e001a890002002ca10013d10002002f450017f6000b002ca90017f400010029ac0013bb0003002c8c001826000b002f3300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q438 : Good s t438 := shift hs t438 1073808384 0x13110074e50003001cf80057d7000e0018bd00583a001900186600585e0013002c200031a5001a002cdc003202001a002c9f0032040015002ca9003333001a0029ac0032ea0001002c8c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q439 : Good s t439 := shift hs t439 1073807360 0x13ea0074e5000200127f0057e4001c00174d0057d700040013110057fa001b00133200583a001600137c00585e000d000f8c00349f001500146400323f000a00162d0031ac000a0017020031920015001c600031a600180017df0031db00050017fb0031f900020021b20032900013001cf80031f40009001d020032020018001d200032040011001cf20032a900140018bd00321e0002001866003248000c001d5600333300060018d40032ea000b001d2d0033b6000b002ea70016ab0007002c200016fc0018002c66001a5b001b0029050015e20013002c0e001a890014002cdc00139a0018002c9f0013970011002f180017b8000e002ca10013d1000b002f450017f6000b002ca90017f4001c0029ac0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q440 : Good s t440 := Bundle.recover ready fiveMask_ok wiredM3R18S0 10 (by decide) t440 q140 (by decide +kernel) (by decide +kernel)
lemma q441 : Good s t441 := Bundle.recover ready fiveMask_ok wiredM3R18S0 15 (by decide) t441 q127 (by decide +kernel) (by decide +kernel)
lemma q442 : Good s t442 := shift hs t442 1073840128 0x174d0074e500030021b20057d7000e001d0200583a0019001d2000585e0013002c110031a5001a002f20003202001a002f270032040015002f18003333001a002ca10032ea0001002f450033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q443 : Good s t443 := Bundle.recover ready fiveMask_ok wiredM3R18S0 20 (by decide) t443 q124 (by decide +kernel) (by decide +kernel)
lemma q444 : Good s t444 := Bundle.recover ready fiveMask_ok wiredM3R18S0 25 (by decide) t444 q125 (by decide +kernel) (by decide +kernel)
lemma q445 : Good s t445 := Bundle.recover ready fiveMask_ok wiredM3R18S0 30 (by decide) t445 q126 (by decide +kernel) (by decide +kernel)
lemma q446 : Good s t446 := Bundle.recover ready fiveMask_ok wiredM3R18S0 35 (by decide) t446 p26 (by decide +kernel) (by decide +kernel)
lemma q447 : Good s t447 := shift hs t447 1074790402 0x13550074e500030017da0057d7000e0018b300583a0019001d2700585e0013002bf30031a5001a0028dd003202001a002c550032040015002cf0003333001a002cc80032ea0001002ef30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q448 : Good s t448 := shift hs t448 1074790433 0x103a0074e500030013e50057d7000e00193e00583a00190018b300585e00130028ea0031a5001a002940003202001a0028dd0032040015002ceb003333001a002cf00032ea0001002cc80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q449 : Good s t449 := shift hs t449 1074790464 0x143c0074e500030018870057d7000e001d9e00583a001900193e00585e0013002c630031a5001a002c90003202001a0029400032040015002f1f003333001a002ceb0032ea0001002cf00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q450 : Good s t450 := shift hs t450 1074790432 0x104c0074e50008000f9f0057d70005000faa0057fa001c00143c00583a000900103a00585e001200142600323f0015001242003192000a0017df003290000f0013aa0031f40018001887003202000d0013e5003204001a0018100032a9000700185300321e00050013f10032480002001d9e003333001600193e0032ea000d0018b30033b6000d002c140016ab0018002c630012d800170028ea00130d000f002c900017b800090029400013d100130028dd0017f60013002c980017f4001b0029560013bb00130029030018260014002f1f00235e0005002ceb001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q451 : Good s t451 := shift hs t451 1074790432 0xf4400587b0010000f9f0057d7000a000faa0057fa001800143c00583a001700103a00585e000a00103d00349f000700142600323f00120016ed0031ac001d0012900031a8000300124200319200120017230031cd00090013030031ba00120018610031a600180018270031a5000d001d770031db00190018e10031f900020017df003290001e0013aa0031f4000f00188700320200160013e500320400100018100032a9000300185300321e000d0013f10032480018001d9e003333000800193e0032ea000d0018b30033b6001d002c140016ab0006002c7f00127c00030028a80012fc0006002c630012d800120028ea00130d0017002f23001a5b0009002c880015e2001b002cb0001a8900020029400013d100020028dd0017f6000b002c980017f400010029560013bb0003002903001826000b002f1f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q452 : Good s t452 := shift hs t452 1074791425 0xf630074e5000300136d0057d7000e0013f100583a001900181900585e0013002c2a0031a5001a0024ff003202001a0028580032040015002956003333001a0029030032ea0001002c300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q453 : Good s t453 := shift hs t453 1074791456 0xfaa0074e500030013aa0057d7000e00185300583a00190013f100585e0013002c3b0031a5001a00287f003202001a0024ff0032040015002c98003333001a0029560032ea00010029030033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q454 : Good s t454 := shift hs t454 1074791424 0xfbd0074e50008000f320057d7000500129d0057fa001c000faa00583a0009000f6300585e001200100300323f0015001612003192000a00179f003290000f0017580031f400180013aa003202000d00136d003204001a001c6e0032a9000700181000321e0005001845003248000200185300333300160013f10032ea000d0018190033b6000d002bd60016ab0018002c3b0012d80017002c2a00130d000f00287f0017b800090024ff0013d100130028580017f60013002c580017f4001b00290e0013bb0013002c6e0018260014002c9800235e0005002956001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q455 : Good s t455 := shift hs t455 1074791424 0xeb600587b0010000f320057d7000a00129d0057fa0018000faa00583a0017000f6300585e000a000ccd00349f000700100300323f00120016750031ac001d00120b0031a8000300161200319200120012420031cd000900126e0031ba00120017330031a60018001c090031a5000d0018270031db001900180c0031f9000200179f003290001e0017580031f4000f0013aa003202001600136d0032040010001c6e0032a9000300181000321e000d001845003248001800185300333300080013f10032ea000d0018190033b6001d002bd60016ab00060028f000127c000300282f0012fc0006002c3b0012d80012002c2a00130d0017002c63001a5b00090028ea0015e2001b002bf3001a8900020024ff0013d100020028580017f6000b002c580017f4000100290e0013bb0003002c6e001826000b002c9800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q456 : Good s t456 := shift hs t456 1074792448 0x129d0074e500030017580057d7000e00181000583a001900184500585e0013002e9d0031a5001a0028c1003202001a0028bb0032040015002c58003333001a00290e0032ea0001002c6e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q457 : Good s t457 := shift hs t457 1074791424 0xfbd0074e5000200129e0057e4001c000f320057d7000400129d0057fa001b000faa00583a0016000f6300585e000d000ccd00349f001500100300323f000a0016750031ac000a00161200319200150017330031a600180018270031db000500180c0031f9000200179f00329000130017580031f400090013aa003202001800136d0032040011001c6e0032a9001400181000321e0002001845003248000c00185300333300060013f10032ea000b0018190033b6000b002bd60016ab0007002e9d0016fc0018002c63001a5b001b0028ea0015e20013002bf3001a8900140028c100139a00180028bb001397001100287f0017b8000e0024ff0013d1000b0028580017f6000b002c580017f4001c00290e0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q458 : Good s t458 := Bundle.recover ready fiveMask_ok wiredM3R18S0 40 (by decide) t458 q139 (by decide +kernel) (by decide +kernel)
lemma q459 : Good s t459 := Bundle.recover ready fiveMask_ok wiredM3R18S0 45 (by decide) t459 p27 (by decide +kernel) (by decide +kernel)
lemma q460 : Good s t460 := shift hs t460 1074823169 0xf7a0074e500030017fb0057d7000e0013e500583a00190017da00585e001300282f0031a5001a002905003202001a002c0e0032040015002940003333001a0028dd0032ea0001002c550033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q461 : Good s t461 := shift hs t461 1074823200 0xf9f0074e500030017df0057d7000e00188700583a00190013e500585e00130028f00031a5001a002c66003202001a0029050032040015002c90003333001a0029400032ea00010028dd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q462 : Good s t462 := shift hs t462 1074823168 0xfca0074e5000800127f0057d70005000f320057fa001c000f9f00583a0009000f7a00585e0012000ffc00323f001500120b003192000a001c60003290000f00179f0031f400180017df003202000d0017fb003204001a0017580032a900070013aa00321e000500136d003248000200188700333300160013e50032ea000d0017da0033b6000d002e9f0016ab00180028f00012d8001700282f00130d000f002c660017b800090029050013d10013002c0e0017f6001300287f0017f4001b0024ff0013bb00130028580018260014002c9000235e0005002940001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q463 : Good s t463 := shift hs t463 1074823168 0xe9400587b001000127f0057d7000a000f320057fa0018000f9f00583a0017000f7a00585e000a000cf100349f0007000ffc00323f001200165e0031ac001d00162d0031a8000300120b00319200120012900031cd00090012590031ba0012001bd90031a600180017330031a5000d0018610031db00190018250031f90002001c60003290001e00179f0031f4000f0017df00320200160017fb00320400100017580032a900030013aa00321e000d00136d003248001800188700333300080013e50032ea000d0017da0033b6001d002e9f0016ab0006002c1500127c0003002c310012fc00060028f00012d8001200282f00130d0017002c7f001a5b00090028a80015e2001b002be5001a8900020029050013d10002002c0e0017f6000b00287f0017f400010024ff0013bb0003002858001826000b002c9000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q464 : Good s t464 := shift hs t464 1074824192 0xf320074e5000300179f0057d7000e0013aa00583a001900136d00585e0013002be80031a5001a002960003202001a0028b4003204001500287f003333001a0024ff0032ea00010028580033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q465 : Good s t465 := shift hs t465 1074823168 0xfca0074e5000200126a0057e4001c00127f0057d70004000f320057fa001b000f9f00583a0016000f7a00585e000d000cf100349f0015000ffc00323f000a00165e0031ac000a00120b0031920015001bd90031a600180018610031db00050018250031f90002001c60003290001300179f0031f400090017df00320200180017fb00320400110017580032a900140013aa00321e000200136d003248000c00188700333300060013e50032ea000b0017da0033b6000b002e9f0016ab0007002be80016fc0018002c7f001a5b001b0028a80015e20013002be5001a89001400296000139a00180028b40013970011002c660017b8000e0029050013d1000b002c0e0017f6000b00287f0017f4001c0024ff0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q466 : Good s t466 := Bundle.recover ready fiveMask_ok wiredM3R18S0 50 (by decide) t466 q147 (by decide +kernel) (by decide +kernel)
lemma q467 : Good s t467 := Bundle.recover ready fiveMask_ok wiredM3R18S0 55 (by decide) t467 p28 (by decide +kernel) (by decide +kernel)
lemma q468 : Good s t468 := shift hs t468 1074855936 0x127f0074e50003001c600057d7000e0017df00583a00190017fb00585e0013002c440031a5001a002c5f003202001a002c320032040015002c66003333001a0029050032ea0001002c0e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q469 : Good s t469 := Bundle.recover ready fiveMask_ok wiredM3R18S1 0 (by decide) t469 q150 (by decide +kernel) (by decide +kernel)
lemma q470 : Good s t470 := Bundle.recover ready fiveMask_ok wiredM3R18S1 5 (by decide) t470 q151 (by decide +kernel) (by decide +kernel)
lemma q471 : Good s t471 := Bundle.recover ready fiveMask_ok wiredM3R18S1 10 (by decide) t471 q152 (by decide +kernel) (by decide +kernel)
lemma q472 : Good s t472 := Bundle.recover ready fiveMask_ok wiredM3R18S1 15 (by decide) t472 p29 (by decide +kernel) (by decide +kernel)
lemma q473 : Good s t473 := shift hs t473 1075838977 0x135c0074e500030018250057d7000e0018e100583a0019001cb500585e0013002c180031a5001a0028a8003202001a002be50032040015002c88003333001a002cb00032ea0001002f160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q474 : Good s t474 := shift hs t474 1075839008 0x13b00074e500030018610057d7000e001d7700583a00190018e100585e0013002c4e0031a5001a002c7f003202001a0028a80032040015002f23003333001a002c880032ea0001002cb00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q475 : Good s t475 := shift hs t475 1075838976 0x13b70074e5000800126a0057d7000500129e0057fa001c0013b000583a000900135c00585e001200142700323f0015001675003192000a001bd9003290000f0017330031f40018001861003202000d001825003204001a001c090032a9000700182700321e000500180c0032480002001d7700333300160018e10032ea000d001cb50033b6000d002f3a0016ab0018002c4e0012d80017002c1800130d000f002c7f0017b800090028a80013d10013002be50017f60013002c630017f4001b0028ea0013bb0013002bf30018260014002f2300235e0005002c88001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q476 : Good s t476 := shift hs t476 1075838976 0x122a00587b001000126a0057d7000a00129e0057fa00180013b000583a001700135c00585e000a00105f00349f000700142700323f0012001bd60031ac001d00165e0031a8000300167500319200120016ed0031cd00090016ec0031ba0012001c350031a60018001cab0031a5000d001d6c0031db0019001d2f0031f90002001bd9003290001e0017330031f4000f00186100320200160018250032040010001c090032a9000300182700321e000d00180c0032480018001d7700333300080018e10032ea000d001cb50033b6001d002f3a0016ab0006002c1400127c0003002c2b0012fc0006002c4e0012d80012002c1800130d0017002efe001a5b0009002cd60015e2001b002ec0001a8900020028a80013d10002002be50017f6000b002c630017f400010028ea0013bb0003002bf3001826000b002f2300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q477 : Good s t477 := shift hs t477 1075838976 0x13b70074e500020017950057e4001c00126a0057d7000400129e0057fa001b0013b000583a001600135c00585e000d00105f00349f001500142700323f000a001bd60031ac000a0016750031920015001c350031a60018001d6c0031db0005001d2f0031f90002001bd900329000130017330031f4000900186100320200180018250032040011001c090032a9001400182700321e000200180c003248000c001d7700333300060018e10032ea000b001cb50033b6000b002f3a0016ab0007002e890016fc0018002efe001a5b001b002cd60015e20013002ec0001a8900140028f000139a001800282f0013970011002c7f0017b8000e0028a80013d1000b002be50017f6000b002c630017f4001c0028ea0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q478 : Good s t478 := Bundle.recover ready fiveMask_ok wiredM3R18S1 20 (by decide) t478 p30 (by decide +kernel) (by decide +kernel)
lemma q479 : Good s t479 := Bundle.recover ready fiveMask_ok wiredM3R18S1 25 (by decide) t479 p31 (by decide +kernel) (by decide +kernel)
lemma q480 : Good s t480 := Bundle.recover ready fiveMask_ok wiredM3R18S1 30 (by decide) t480 p32 (by decide +kernel) (by decide +kernel)
lemma q481 : Good s t481 := shift hs t481 1075871744 0x126a0074e50003001bd90057d7000e00186100583a001900182500585e0013002bd60031a5001a002c15003202001a002c310032040015002c7f003333001a0028a80032ea0001002be50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q482 : Good s t482 := Bundle.recover ready fiveMask_ok wiredM3R18S1 35 (by decide) t482 p33 (by decide +kernel) (by decide +kernel)
lemma q483 : Good s t483 := Bundle.recover ready fiveMask_ok wiredM3R18S1 40 (by decide) t483 p34 (by decide +kernel) (by decide +kernel)
lemma q484 : Good s t484 := Bundle.recover ready fiveMask_ok wiredM3R18S1 45 (by decide) t484 p35 (by decide +kernel) (by decide +kernel)
lemma q485 : Good s t485 := Bundle.recover ready fiveMask_ok wiredM3R18S1 50 (by decide) t485 p36 (by decide +kernel) (by decide +kernel)
lemma q486 : Good s t486 := Bundle.recover ready fiveMask_ok wiredM3R18S1 55 (by decide) t486 p37 (by decide +kernel) (by decide +kernel)
lemma p85 : Good s v85 := Short.verify (d:=stride) hs stream_ok v85 [(0x381300320b001e000200600b0002300360cce0ea00c909022246d58801e05000000000000000000,packedGroup3), (0x1c0003c00000000000000000000000000000000000000000002a0b0003,group4), (0x52a3e000000000000000000000000000000000000000000000000000000000000000000000000000,group5), (0x440002400200003ac00002030000b2af6c0af348a6e5c467372240081a467120bebb628b6a,group6), (0xf7104f555355cd17b148e550c485c000000000000000000000010003000706c007001a0000000000,group7)] (Packet.join (Packet.join (Packet.add 27 q427 (Packet.add 2 q428 (Packet.add 23 q429 (Packet.add 18 q430 (Packet.add 5 q431 (Packet.add 9 q432 (Packet.add 19 q433 (Packet.add 15 q434 (Packet.add 14 q435 (Packet.add 30 q436 (Packet.add 19 q437 (Packet.add 27 q438 (Packet.add 20 q439 (Packet.add 8 q440 (Packet.add 28 q441 (Packet.add 1 q442 (partial_zero s))))))))))))))))) (Packet.add 21 q443 (Packet.add 5 q444 (Packet.add 11 q445 (Packet.add 24 q446 (Packet.add 15 q447 (Packet.add 13 q448 (Packet.add 30 q449 (Packet.add 19 q450 (Packet.add 29 q451 (Packet.add 8 q452 (Packet.add 8 q453 (Packet.add 2 q454 (Packet.add 29 q455 (Packet.add 4 q456 (Packet.add 5 q457 (Packet.add 20 q458 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 11 q459 (Packet.add 19 q460 (Packet.add 3 q461 (Packet.add 26 q462 (Packet.add 22 q463 (Packet.add 5 q464 (Packet.add 22 q465 (Packet.add 16 q466 (Packet.add 15 q467 (Packet.add 10 q468 (Packet.add 5 q469 (Packet.add 17 q470 (Packet.add 27 q471 (Packet.add 16 q472 (Packet.add 22 q473 (Packet.add 2 q474 (partial_zero s))))))))))))))))) (Packet.add 18 q475 (Packet.add 2 q476 (Packet.add 28 q477 (Packet.add 6 q478 (Packet.add 24 q479 (Packet.add 22 q480 (Packet.add 16 q481 (Packet.add 19 q482 (Packet.add 9 q483 (Packet.add 13 q484 (Packet.add 29 q485 (Packet.add 18 q486 (partial_zero s))))))))))))))) (by decide +kernel)
lemma q487 : Good s t487 := Bundle.recover ready fiveMask_ok wiredM3R9S0 10 (by decide) t487 p84 (by decide +kernel) (by decide +kernel)
lemma q488 : Good s t488 := shift hs t488 1073742850 0x13870074e500030018390057d7000e0018f000583a0019001d3b00585e0013002c6e0031a5001a002948003202001a002c790032040015002d02003333001a002d040032ea0001002f260033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q489 : Good s t489 := shift hs t489 1075840000 0x129e0074e500030017330057d7000e00182700583a001900180c00585e0013002e890031a5001a0028f0003202001a00282f0032040015002c63003333001a0028ea0032ea0001002bf30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells8 : List ℕ := [rawCell512, rawCell513, rawCell514, rawCell515, rawCell516, rawCell517, rawCell518, rawCell519, rawCell520, rawCell521, rawCell522, rawCell523, rawCell524, rawCell525, rawCell526, rawCell527, rawCell528, rawCell529, rawCell530, rawCell531, rawCell532, rawCell533, rawCell534, rawCell535, rawCell536, rawCell537, rawCell538, rawCell539, rawCell540, rawCell541, rawCell542, rawCell543, rawCell544, rawCell545, rawCell546, rawCell547, rawCell548, rawCell549, rawCell550, rawCell551, rawCell552, rawCell553, rawCell554, rawCell555, rawCell556, rawCell557, rawCell558, rawCell559, rawCell560, rawCell561, rawCell562, rawCell563, rawCell564, rawCell565, rawCell566, rawCell567, rawCell568, rawCell569, rawCell570, rawCell571, rawCell572, rawCell573, rawCell574, rawCell575]
def group8 : Short.Bucket s stream stride := ⟨cells8,by decide +kernel,directPush (x:=rawCell512) (by decide +kernel) q427 (directPush (x:=rawCell513) (by decide +kernel) q428 (directPush (x:=rawCell514) (by decide +kernel) q429 (directPush (x:=rawCell515) (by decide +kernel) q430 (directPush (x:=rawCell516) (by decide +kernel) q431 (directPush (x:=rawCell517) (by decide +kernel) q432 (directPush (x:=rawCell518) (by decide +kernel) q433 (directPush (x:=rawCell519) (by decide +kernel) q434 (directPush (x:=rawCell520) (by decide +kernel) q435 (directPush (x:=rawCell521) (by decide +kernel) q436 (directPush (x:=rawCell522) (by decide +kernel) q437 (directPush (x:=rawCell523) (by decide +kernel) q438 (directPush (x:=rawCell524) (by decide +kernel) q439 (directPush (x:=rawCell525) (by decide +kernel) q440 (directPush (x:=rawCell526) (by decide +kernel) q441 (directPush (x:=rawCell527) (by decide +kernel) q442 (directPush (x:=rawCell528) (by decide +kernel) q443 (directPush (x:=rawCell529) (by decide +kernel) q444 (directPush (x:=rawCell530) (by decide +kernel) q445 (directPush (x:=rawCell531) (by decide +kernel) q446 (directPush (x:=rawCell532) (by decide +kernel) q447 (directPush (x:=rawCell533) (by decide +kernel) q448 (directPush (x:=rawCell534) (by decide +kernel) q449 (directPush (x:=rawCell535) (by decide +kernel) q450 (directPush (x:=rawCell536) (by decide +kernel) q451 (directPush (x:=rawCell537) (by decide +kernel) q452 (directPush (x:=rawCell538) (by decide +kernel) q453 (directPush (x:=rawCell539) (by decide +kernel) q454 (directPush (x:=rawCell540) (by decide +kernel) q455 (directPush (x:=rawCell541) (by decide +kernel) q456 (directPush (x:=rawCell542) (by decide +kernel) q457 (directPush (x:=rawCell543) (by decide +kernel) q458 (directPush (x:=rawCell544) (by decide +kernel) q459 (directPush (x:=rawCell545) (by decide +kernel) q460 (directPush (x:=rawCell546) (by decide +kernel) q461 (directPush (x:=rawCell547) (by decide +kernel) q462 (directPush (x:=rawCell548) (by decide +kernel) q463 (directPush (x:=rawCell549) (by decide +kernel) q464 (directPush (x:=rawCell550) (by decide +kernel) q465 (directPush (x:=rawCell551) (by decide +kernel) q466 (directPush (x:=rawCell552) (by decide +kernel) q467 (directPush (x:=rawCell553) (by decide +kernel) q468 (directPush (x:=rawCell554) (by decide +kernel) q469 (directPush (x:=rawCell555) (by decide +kernel) q470 (directPush (x:=rawCell556) (by decide +kernel) q471 (directPush (x:=rawCell557) (by decide +kernel) q472 (directPush (x:=rawCell558) (by decide +kernel) q473 (directPush (x:=rawCell559) (by decide +kernel) q474 (directPush (x:=rawCell560) (by decide +kernel) q475 (directPush (x:=rawCell561) (by decide +kernel) q476 (directPush (x:=rawCell562) (by decide +kernel) q477 (directPush (x:=rawCell563) (by decide +kernel) q478 (directPush (x:=rawCell564) (by decide +kernel) q479 (directPush (x:=rawCell565) (by decide +kernel) q480 (directPush (x:=rawCell566) (by decide +kernel) q481 (directPush (x:=rawCell567) (by decide +kernel) q482 (directPush (x:=rawCell568) (by decide +kernel) q483 (directPush (x:=rawCell569) (by decide +kernel) q484 (directPush (x:=rawCell570) (by decide +kernel) q485 (directPush (x:=rawCell571) (by decide +kernel) q486 (directPush (x:=rawCell572) (by decide +kernel) p85 (directPush (x:=rawCell573) (by decide +kernel) q487 (directPush (x:=rawCell574) (by decide +kernel) q488 (directPush (x:=rawCell575) (by decide +kernel) q489 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma p86 : Good s v86 := Short.verify (d:=stride) hs stream_ok v86 [(0x1c1c700a078410033ab06014680ef703603bcaaed2d79d028e461ec200d05c00000000000000000,packedGroup3), (0x770de5f2809d66100000001700006002800f00000038006380601000001700100044000006061406,group4), (0x5a4c2bef6fefa823ea8400c05d2ad19106d03faede58a10f12000000780d0000000000000000019d,group5), (0x40000400800000f4000038520019dbe153585413d57b30d9a94b40213239c3eda8761b7be,group6), (0x7e12e56ada2b719c24f4a744079c000000000000000000000000c00a8012030006001c0000000000,group7), (0xcefd34fb4ba913bbef9a9aea345943e1b41b014e9e95d7507112cf5bab6f1d4ce34ca1ad80758d40,group8)] (partial_zero s) (by decide +kernel)
lemma q490 : Good s t490 := Bundle.recover ready fiveMask_ok wiredM3R6S0 25 (by decide) t490 p84 (by decide +kernel) (by decide +kernel)
lemma q491 : Good s t491 := shift hs t491 1073741824 0x589a0074e5000300315d0057d7000e00316000583a001900316f00585e0013000fbd0031a5001a00106d003202001a00108400320400150014dc003333001a0011130032ea00010014d60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q492 : Good s t492 := shift hs t492 1074790400 0x313d0074e50003000fca0057d7000e00104c00583a001900104300585e001300129e0031a5001a000f9f003202001a000f7a003204001500143c003333001a00103a0032ea00010013550033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q493 : Good s t493 := shift hs t493 1075838976 0x13b70074e5000300126a0057d7000e0013b000583a001900135c00585e0013001cab0031a5001a001861003202001a0018250032040015001d77003333001a0018e10032ea0001001cb50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q494 : Good s t494 := shift hs t494 1076887552 0x17950074e50003001c350057d7000e001d6c00583a0019001d2f00585e0013002f720031a5001a002c14003202001a002c2b0032040015002efe003333001a002cd60032ea0001002ec00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p87 : Good s v87 := Short.verify (d:=stride) hs stream_ok v87 [(0x1c01a81a0af8190294600013183ae982402c6f8e6a91740024b98fdb81500400000000000000000,packedGroup3), (0x68ac0c2c7a461a09a35b0669e001c003800c00000034007100d00400001800000034000034052c01,group4), (0x463c050ed93cb85b2986981adab8ab708d6c8ea68f952c0ea20000000405000009800000000002f2,group5), (0x400e0000118000032a7801246eda8e129add370c8eaf2dad79950813ad5108c8f5c2,group6), (0x768491c75071c03bc8d1b0f4c908000000000000000000000004c000800e024008000c0000000000,group7), (0x52a0114a74546493331b439800f6f60c89bd1bdcb558a81bd90269ba3ef7102f60e0c8eedf1123ca,group8)] (Packet.add 6 q490 (Packet.add 25 q494 (Packet.add 30 p86 (partial_zero s)))) (by decide +kernel)
lemma q495 : Good s t495 := Bundle.recover ready fiveMask_ok wiredM3R3S0 25 (by decide) t495 p84 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
