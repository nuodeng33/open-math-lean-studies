module
public import FirstSliceBulk019M00008
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell1300 : ℕ := by
  run_tac
    let w := short (thin 35 0x28b28942e5e28c4a427a9764cf2d8a4656a43155aa595450682a590aa91ba1881b28b194508add09c401498542b1126546170aa1ce1424072990f0519088a5c4e94b51d68e3acd6075dadd136b31f36a93b7ae27d358905b4ea1fd5641ed2e71f5e3ccea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1148 : ℕ := Short.expand stream stride rawCell1300
def rawCell1301 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 804)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1149 : ℕ := Short.expand stream stride rawCell1301
def rawCell1302 : ℕ := by
  run_tac
    let w := short (thin 10 0x14625195ba0e8542b312654c799ad128b5a2706aa416d6a87f50907b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1150 : ℕ := Short.expand stream stride rawCell1302
def rawCell1303 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 807)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1151 : ℕ := Short.expand stream stride rawCell1303
def rawCell1304 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 809)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1152 : ℕ := Short.expand stream stride rawCell1304
def rawCell1305 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 810)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1153 : ℕ := Short.expand stream stride rawCell1305
def rawCell1306 : ℕ := by
  run_tac
    let w := short (thin 10 0x176a51c6514e8c12b259484c961ad5136ba1f36aa4aad6892da0ae6341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1154 : ℕ := Short.expand stream stride rawCell1306
def rawCell1307 : ℕ := by
  run_tac
    let w := short (thin 10 0x15fe51c0d94e1fb43318254c7a5ad0ebb5aa26d6aaaad68955a0925b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1155 : ℕ := Short.expand stream stride rawCell1307
def rawCell1308 : ℕ := by
  run_tac
    let w := short (thin 28 0x318950a172955aa5e2bfca95da964820554b310511ba0f7f82b1036536328ad118a0784c28b1485087ed0b46094d2ca41adf0d607a5ab92c34f1d769344dacc7cda98edb5ba23d66400d51555a292ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1156 : ℕ := Short.expand stream stride rawCell1308
def rawCell1309 : ℕ := by
  run_tac
    let w := short (thin 40 0xa59960a172a95aa5c2bfcb75da9553a051d040a9375a1d283406598848b69049ab2121f743058c834ac10c99ea0223743cff053e06cab465150231407098536290ac0fda088c129a594875be1a30e13431f768c3d2d48961abab3b4926d6b6b6ed0a89b510f9b4b1db683447a8c801a5aaab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1157 : ℕ := Short.expand stream stride rawCell1309
def rawCell1310 : ℕ := by
  run_tac
    let w := short (thin 10 0x15aa51bfc14e84c2b314854d4fdad4cf6ba9c5d6a3b6d6a88f50900341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1158 : ℕ := Short.expand stream stride rawCell1310
def rawCell1311 : ℕ := by
  run_tac
    let w := short (thin 35 0x63128a6da5e285ca456a976aff2d976a56ce8155410294dd6828b310a8fba182b040a67a8088dd09bfc14981b2b11945448c50a4261428a42983f681a304a596520b6f868ea7ed6159dad936b535b76a933dae2717588ebb4ea26d563e6d2c76dae511ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1159 : ℕ := Short.expand stream stride rawCell1311
def rawCell1312 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 817)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1160 : ℕ := Short.expand stream stride rawCell1312
def rawCell1313 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 818)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1161 : ℕ := Short.expand stream stride rawCell1313
def rawCell1314 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1162 : ℕ := Short.expand stream stride rawCell1314
def rawCell1315 : ℕ := by
  run_tac
    let w := short (thin 10 0x142e5191ba0e81b2b319454c665ad0f135a2156aa3aed6a89b508f9b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1163 : ℕ := Short.expand stream stride rawCell1315
def rawCell1316 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 821)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1164 : ℕ := Short.expand stream stride rawCell1316
def rawCell1317 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 822)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1165 : ℕ := Short.expand stream stride rawCell1317
def rawCell1318 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 823)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1166 : ℕ := Short.expand stream stride rawCell1318
def rawCell1319 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1167 : ℕ := Short.expand stream stride rawCell1319
def rawCell1320 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1168 : ℕ := Short.expand stream stride rawCell1320
def rawCell1321 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x245ee91413816c8357d196e69499a1e867ba8000000000000000000000000000000000,1), (0x1200000,2), (0xc80000000000000000002800000000000000000000000,11), (0x8ab1378bba35bcf51511af95a49405a591086c413760c5981ee5c0200000000000000003c0088000,13), (0x1f427b806eb4c27606544910613d601b3c51aece18f4c6b7aea1191209faaab1c003a2640d6c108f,14), (0xaab044bbcba25758c7cf80e082b1152f39a348b5a02b35d2f23dc80c00090700006c000032000000,15), (0x7400028000100000140181e00001b2871a8a1a560731826f0816181a52d6a5f83e25eb7077cde16,16), (0xa309b458b8eca1b275ee8b530ba0cba74ab185a73a4bad779e1ab493800031800003200000000140,17), (0x3c006801000060012a004133e28000002dccc431511a9597988c51f7b90f04a905925548a056426,18), (0x4400b800001c00000000000000000000000000001400680000026004dba0010200080,19), (0x1ace352764869642325246851831a5afad82d25dc9ebe6367a0f,20)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v152 : ℕ := Short.expand stream stride rawCell1321
def rawCell1322 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1169 : ℕ := Short.expand stream stride rawCell1322
def rawCell1323 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 227)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1170 : ℕ := Short.expand stream stride rawCell1323
def rawCell1324 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d0a1a1714ea849735412cceb4ad48715a9722ab246569490a0ce6941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1171 : ℕ := Short.expand stream stride rawCell1324
def rawCell1325 : ℕ := by
  run_tac
    let w := short (thin 10 0x10b8a197820e90e2b32e454c7a35d24b6ba48ed6a8e7ae8a6b50a46ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1172 : ℕ := Short.expand stream stride rawCell1325
def rawCell1326 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 145)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1173 : ℕ := Short.expand stream stride rawCell1326
def rawCell1327 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1326)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1174 : ℕ := Short.expand stream stride rawCell1327
def rawCell1328 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 147)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1175 : ℕ := Short.expand stream stride rawCell1328
def rawCell1329 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1328)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1176 : ℕ := Short.expand stream stride rawCell1329
def rawCell1330 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x401d80007041206fd605c092838940000ed375113608fadec12f2cc00005400000000000000000,3), (0xd0e690b1b6a81a0a71aa06e60001c002000000000006001720083800001800260058000006044009,4), (0x729d25beb0642565aa55bc54e28e0db2e1d8c541b9f00d2228c5987aec12a8009b26a06bd1103ab4,5), (0xd5aa007a0002c00d0000828000018ad015aeb774f734bd1993062d3e70d67433e50abc243d50a7d6,6), (0x95ed7b6f01868e4ddd83038008c80b0706031c01795d902e56,7), (0x28140000000001601c0e0003500000000000000000000,9), (0xe800000000000000000000000000000000000000000000000000000000000000000000,10), (0x14a024b3ab6c896a800000000000014000000000000,11), (0xd8000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0xac003ab66d4ac04b81350440ae80040399638800a801902c0005003081af03d407278f00c0007000,19), (0x24008100e0c00000000000000000000000000000000000000000000000e0000,20)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v153 : ℕ := Short.expand stream stride rawCell1330
def rawCell1331 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 849)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1177 : ℕ := Short.expand stream stride rawCell1331
def rawCell1332 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc634564e5870bf8edee4830000000000000000000000000000000000,1), (0x1d227f1375637bea2a035f6959280a4b6010dc8266c38b301dcbc0400000000000000001800d8000,13), (0x36c4e780dc69c4ec08a99220c27ac0363aa359bc31ab8d6b7c4a303413d55d23900364c058d8a11e,14), (0x5d228973b64cacb18fbe098305620b567356154b48167b25e573d00880120640005c000026000000,15), (0x6c00050000200000280303c00001750a351c34ac0a630c9e10a83134a5ad4bd1744bd6e4cf9bc2d,16), (0x4e11783551d943746fdc1ea417c1964ed5630b4e74955aef3d352b27000063000002600000000280,17), (0x7800d0001000c00216000647cd0000005a99c86226152b6d319883ef721e89520364aa1540a4c4c,18), (0x6800a80000700000000000000000000000000000400078001000a0041030020400100,19), (0xd800000000010159c6a5e4d0c2cc46424ac0a70634b5e5b45a43f92df8e687600,20)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v154 : ℕ := Short.expand stream stride rawCell1332
def rawCell1333 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1178 : ℕ := Short.expand stream stride rawCell1333
def rawCell1334 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1179 : ℕ := Short.expand stream stride rawCell1334
def rawCell1335 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x585164860f1e49293d5bc54fde0d831876894ab01537a8000000000000000000000000000000000,1), (0x1300000,2), (0x900000000000000000001808000340000040000000000,11), (0x8611b2ae9317145c31b03ab131b00c8f1bad2575153447080af480b0000000000000000440058000,13), (0xd2b79002fe6eb7254d11d9a2595c00914c0bb8f08664ce68f8d890b2cb33e11e0028b2685c45ac5,14), (0x3e1161bd4e88dc784145d074d611a767bd311987880fb74646bcac0400030780002400003a000000,15), (0x5000060000580000300080a000009655138372c257b0d0e5ad334808c79c8ca8ba0cae7832ecb5c,16), (0x892c96f188a1b49b50af8647a9344e8d18e0d737b8d939d3ca0e263b800010800003a00000000300,17), (0x1400c801a00020058e00687bf6000002b9eed615c5b3371dd8057052bda555830706cc1980c76a2,18), (0x6c00a8000018000000000000000000000000000038005000f0020007312001ab002c0,19), (0x3e0d000000000038213ea2667f6c2376a1b44c2d448108f253f2b9b49e3a17612ab00,20)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v155 : ℕ := Short.expand stream stride rawCell1335
def rawCell1336 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1180 : ℕ := Short.expand stream stride rawCell1336
def rawCell1337 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 244)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1181 : ℕ := Short.expand stream stride rawCell1337
def rawCell1338 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3cc0159c0a4cb859de75aa4c0864aae09b7cad8c731a10000000000000000000000000000000000,1), (0x1900320,2), (0x7800000000000000600005000000000000000000,9), (0x58000000000000000000283a0003c0001050000000000,11), (0x9b72323e09729046dbb3921a9ad816d2bbbd85f77437c2b808c080f00000000000000000800e0000,13), (0x3c2e6100ec50ee6e5d7aafbae790a03f1163954c39d3ca520cd7b93f3c89937380020fe6dcacfbc4,14), (0x9373eab105d54b29cd04d9f7db73b2b630972ed2d02432e84b30bc0c801506000004000022000000,15), (0x40000340007800001a03808000001b5f299f696e5e33dd45bddb793d6b4a549936568560e288b6a,16), (0xd73c1eaad982f61f408c9d2bb175c5d42c53de86356c94c3083b53530000738000022000000001a0,17), (0x1000a001b000e007a4006ea3c3400002f488de77eba95a8b199df34231b45ed502ab66aec06c6ee,18), (0x68007800000400000000000000000000000000000400e000a002e0074b2003af003c0,19), (0x155e90130000000000802c98e52b647ce5c6e7f696edeb873d68492af4f0995810672a240,20)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v156 : ℕ := Short.expand stream stride rawCell1338
def rawCell1339 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 851)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1182 : ℕ := Short.expand stream stride rawCell1339
def rawCell1340 : ℕ := by
  run_tac
    let w := short (thin 10 0x19b0a187520e176432ace84d5635d1e7eba59ed6ab8bae972b50ba66a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1183 : ℕ := Short.expand stream stride rawCell1340
def rawCell1341 : ℕ := by
  run_tac
    let w := short (thin 10 0x7e8a1baa94e1774322ec84ce1f5d1df6ba3cfd6ab8dae971750ae56a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1184 : ℕ := Short.expand stream stride rawCell1341
def rawCell1342 : ℕ := by
  run_tac
    let w := short (thin 10 0x192ca186da0e14f432b5e84d53b5d1e4eba594d6ab7bae976350baa6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1185 : ℕ := Short.expand stream stride rawCell1342
def rawCell1343 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1186 : ℕ := Short.expand stream stride rawCell1343
def rawCell1344 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1187 : ℕ := Short.expand stream stride rawCell1344
def rawCell1345 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x11b6d168015caa8ef5ddf67443872b988d6fa92956448907a7e139a521e867ba000000000000000,1), (0x1400260,2), (0xc00000000000000000000000000000,7), (0x5800000000000000440056800000000000000000,9), (0xe0000000000000000000480e000060000550000000000,11), (0xe2dd80ec8a9c8415d5fca096a6d415b49fef237d993c74cc023401b00000000000000004400f0000,13), (0xc93b180323963b13f7566ddf3d8520c9c55ca643ce54729483b5cfcbec2aa2dc60009b3fa7275ee1,14), (0xa2dd768c49b3534e7041f67cfa9df4a98ca9eab4b02984da1a8c2e07000d01800020000018000000,15), (0x100002c0005c0000160c802000008af5cae3cb53f59cf361ef57cecb5a52b42e8bb4291b30643d2,16), (0xb1ee87caae26bc8b9023e15be83e69b12a9cf4b18b6aa510c2cad4d880009cc00001800000000160,17), (0x4002801e0032005e80079b832c00003a566379dd9ead492ce677c108de176ad049b55eaa05b3b3,18), (0x140068000070000000000000000000000000000060004001a003c006255001fb002e0,19), (0xbf476be8087ac0600000000006836a6395a1b2f3d33b9bdb53f58f9cb4a1a4ba5bc06d20719108e0,20), (0x4,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v157 : ℕ := Short.expand stream stride rawCell1345
def rawCell1346 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1188 : ℕ := Short.expand stream stride rawCell1346
def rawCell1347 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1189 : ℕ := Short.expand stream stride rawCell1347
def rawCell1348 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x20bd7da40176c84eaddd67de005c87849603a10ba0d070000000000000000000000000000000000,1), (0x1400080,2), (0x200000000000000000000000000000,7), (0x9800000000000000180041800000000000000000,9), (0xa0000000000000000000b8040001200006b0000000000,11), (0xbcf626aaa6f474d9e53766a66764193c53292d45f565dc781a8580a00000000000000001400d8000,13), (0x7d4a4b01e8888a4e97877513e537007f7597e2287bcdd18ea83d3b7a29a664f70002aaecbd1dd28d,14), (0x64f74723583bb0cbdf4d93e49cf52ccc206f732c38182c1edc25a80d800e0400002c000002000000,15), (0x540004c000500000260781a00000bc9766ba479e943793ad29665b7b9c31b9bb26f9a8c1f60da51,16), (0x3f68b4c73baf24ba55a8b8dd2b27d83d7387946423b263561a7ccce20000f7800000200000000260,17), (0x340018012001e005180049c284c00000a30894f51d26e4701bbd57d6a12d172e045d99f320984be,18), (0x30000000005400000000000000000000000000005000d000300080024c60012a00280,19), (0x840c38030000000000300660ecdc4069ee04afa1f9e91faf7b86d644a3a590eab44f3e8e0,20), (0xf05a0,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v158 : ℕ := Short.expand stream stride rawCell1348
def rawCell1349 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 849)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1190 : ℕ := Short.expand stream stride rawCell1349
def rawCell1350 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x318d1592c385dbdc906000000000000000,1), (0xd21a963a3b5fb0c4133abe11b0900487b3398dc75c6767ac185180e0000000000000000000000000,13), (0xac4f2302a5f24f2b1c500f32b731e0adb04abfc5ad776ef625872dae399bba1aa0022eb4d7e6f38c,14), (0xba1bc0970f805f7d6b0c9d67925b372295b58897802e97c0c291b80680010280000c000028000000,15), (0x4400020000700000100a81800000321dbbd67a4b1e9a984d39926da843de858d93458f2aa6a1a7e,16), (0x85b83cf88d88a63e4585d74333656f8448fa9fb29049bdc558aa361900005ac00002800000000100,17), (0x3000e8013002a0072e004c2952000000fda25d57433b179f4d55dac6153c1c810782440880450eb,18), (0x7800d8000008000000000000000000000000000060007801b0004001b100032e00380,19), (0x365fc003000140000000000008801ba37622d38b150f5e404b9c2d5a87acbf8fde18a18b1357e1c0,20), (0x3600100b,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v159 : ℕ := Short.expand stream stride rawCell1350
def rawCell1351 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 851)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1191 : ℕ := Short.expand stream stride rawCell1351
def rawCell1352 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 149)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1192 : ℕ := Short.expand stream stride rawCell1352
def rawCell1353 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1352)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1193 : ℕ := Short.expand stream stride rawCell1353
def rawCell1354 : ℕ := by
  run_tac
    let w := short (thin 10 0x28a651a1094e4852b328254c8af5d544a1a233d6a4bfae89c750a2fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1194 : ℕ := Short.expand stream stride rawCell1354
def rawCell1355 : ℕ := by
  run_tac
    let w := short (thin 10 0x2956519f514e8d62b290a54c8b35d0f36baa8942a895ae897f50938ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1195 : ℕ := Short.expand stream stride rawCell1355
def rawCell1356 : ℕ := by
  run_tac
    let w := short (thin 28 0xac695137f2968625e52aca9a2996556b2d6640a542e94f3ad2b07d4535084ad43b1473d328a84050a358ab24294d94129a871ae08b35b915eaf1e6d5351284c8cf5990aebba08426465ad112b5292fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1196 : ℕ := Short.expand stream stride rawCell1356
def rawCell1357 : ℕ := by
  run_tac
    let w := short (thin 40 0x46c2a137f2aa8625c52acb7a29954dbb29ead659173a1d95f28732054a6e8a4ce71528642b11445363b8acc5194285d2bc75a53cfa8ab2109508762867a6535080ac46b14848529b2825750e3531016a3237d4c459ac88af5ba4c6a9260d768cfa8aa2501119eab215d4341080c8cb55a256a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1197 : ℕ := Short.expand stream stride rawCell1357
def rawCell1358 : ℕ := by
  run_tac
    let w := short (thin 10 0x2862519d694e3d32b284054d0cf5d4d421a99842a42baea821009196a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1198 : ℕ := Short.expand stream stride rawCell1358
def rawCell1359 : ℕ := by
  run_tac
    let w := short (thin 35 0x158d288d78ae4dfca4a189774ab2da8a656b6ecb5ab59545ce82a640aac321588ee28b14650a174a99d69493ea2b08425461d8aa1e99424202991ac519214a5ca094b438d4e867ae12635d9306b3467d69350862661088f36aea89416467aac8575e504201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1199 : ℕ := Short.expand stream stride rawCell1359
def rawCell1360 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1ca611980d2fb0c0640e111b49d3bd09c09db7b4577062875c2ae9ae06318b2c785e61140000000,1), (0x200360,2), (0x341820020ca00600aa20640888240200008e3a10a7098931496553c100005800000000000000000,3), (0x7be3acfb00482a02688602d200022003000000000002006780c0260000050022006400000009ec1a,4), (0x32053370d3bc19960a528d36a07759973d7aa52ccc1b2c0578281a2c01998019135693aeb8059dd,5), (0x4f1208b80000800c2c00ecc00002fb600928116e83792c6a4436d28bf4a23302b81c94622fc0faef,6), (0x5404512657f66c532ee02e8008c40a021604300385b20b4faa,7), (0x1012020000000090480900835a9c00000000000000000,9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,10), (0x1671fb7e17014edce0b83a000220009e90000000000,11), (0xbcf626aaa6f474d9e53766a66764193c53292d45f565dc781a8580a0000000000000000580088000,13), (0x7d4a4b01e8888a4e97877513e537007f7597e2287bcdd18ea83d3b7a29a664f70002aaecbd1dd28d,14), (0x64f74723583bb0cbdf4d93e49cf52ccc206f732c38182c1edc25a80d800e0400002c000002000000,15), (0x540004c000500000260781a00000bc9766ba479e943793ad29665b7b9c31b9bb26f9a8c1f60da51,16), (0x3f68b4c73baf24ba55a8b8dd2b27d83d7387946423b263561a7ccce20000f7800000200000000260,17), (0x3340018012001e005180049c284c00800a30894f51d26e4701bbd57d6a12d172e045d99f320984be,18), (0x3d00d224aedc417f03b10281c5800103b3ed1c002001602f2001c112805503f20020890512a02e80,19), (0x64c3903c20c84070366058220380e60ecdc4069ee04afa1f9e91faf7b86d644a3a590eab44f6e860,20), (0x6b2b072b20476e800296,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v160 : ℕ := Short.expand stream stride rawCell1360
def rawCell1361 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 840)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1200 : ℕ := Short.expand stream stride rawCell1361
def rawCell1362 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 823)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1201 : ℕ := Short.expand stream stride rawCell1362
def rawCell1363 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xbbaa2d202f6ca4140d430154bb5a31b5a87737e00d848000000000000000000000000000000000,1), (0x200300,2), (0x2c16001e06ec1a04b9c0041e101a9b000088fae5ebad7b7aed01f96d00004000000000000000000,3), (0x6f6b271e31010082b5000020002600480000000003a002c80983000000a0028005800003803580b,4), (0x828de88c2839b660bc94d1bd55cabe32d2feda392a08a40276f31e1d500dc80046e61190a0f0204c,5), (0x1c5a0ace80028000800018c0000339400d9a170bc8f271f33ad7afa30587be13c8b7ddd588561bcd,6), (0x7875eacfc63359d1132e8c400e900b007a04ec01a13a9b3a22,7), (0x682e0d800000018074060543833800000000000000000,9), (0x800000000000000000000000000000000000000000000000000000000000000000000,10), (0x3830d06402c25607af20b0220003c00643b0000000000,11), (0xe2dd80ec8a9c8415d5fca096a6d415b49fef237d993c74cc023401b0000000000000000000058000,13), (0xc93b180323963b13f7566ddf3d8520c9c55ca643ce54729483b5cfcbec2aa2dc60009b3fa7275ee1,14), (0xa2dd768c49b3534e7041f67cfa9df4a98ca9eab4b02984da1a8c2e07000d01800020000018000000,15), (0x100002c0005c0000160c802000008af5cae3cb53f59cf361ef57cecb5a52b42e8bb4291b30643d2,16), (0xb1ee87caae26bc8b9023e15be83e69b12a9cf4b18b6aa510c2cad4d880009cc00001800000000160,17), (0x9040f280de03f20b5e806f9b832c0a727a566379dd9ead492ce677c108de176ad049b55eaa05b3b3,18), (0x1c0c8af1ab9405a80d80780520005031f4ea40008015026600001b4012300ce00065a06dfb04ee0,19), (0x800a040e0000000000b000a6395a1b2f3d33b9bdb53f58f9cb4a1a4ba5bc06d2071998800,20), (0x41e000000000000001bd8340,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v161 : ℕ := Short.expand stream stride rawCell1363
def rawCell1364 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1202 : ℕ := Short.expand stream stride rawCell1364
def rawCell1365 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x78c669b804d6dc5fac61424f2939878bd50d34aed42e1f5e3c0f0cd19a0a17d6000000000000000,1), (0x6001c0,2), (0x7407082005301c02a690001a58153c0000ed2052b6f87407eb170ec5c0004400000000000000000,3), (0x7a856942d8382408f0b702660001e003800000000010000600200a0000130014002000002600e801,4), (0x765b9138c77a85799fc2bf9e870dada78525f365464b7b6c1d79af041017d0005d61799150a040b3,5), (0x5dce0378a005400b0000e4800000ae6003b50aaa6ebc9524b38cc490548269a3e76d8b69d31ee090,6), (0x7b9547217a1d637440f9aec00c84030182063c010d6741e541,7), (0x581e098000000170440101b66ed000000000000000000,9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,10), (0x50086208081d76173ea028040000c0030f70000000000,11), (0xac352c7077b7638822757c617120080f66739b8eb0cedf5811a301c0000000000000000580090000,13), (0x58dc56016aec9c56b88116676e63c05b6285fbaa5aeeddec6a0e5b5cf3177c3540007c69eddd6738,14), (0x7c35912a3e08bcfad6383acf34366f45297b110f081f2f05842b320d000205000018000012000000,15), (0xc00040000640000200583000000643b57acf686b935389873a0fa5885bd8b1a2e891ed16c4b0fd,16), (0xb7269f51a190e6c8f0aaec4764ede08d1e5bb6528917b8e915c2e228000b5800001200000000200,17), (0x3e012d81c704d60d65e079c52a4012135db4cb8be0677277c9aaf958c6878b9020744881100825d6,18), (0x80c10d11b470415881270001b98007045f04d000a801e0146005c0d280b502120976fa0667c01320,19), (0x3629403c6013c000000000000a82974eae452736225cbc8496385ab58b787f5dbcb1421e24bd47c0,20), (0x2803a0000000000005401d033c,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v162 : ℕ := Short.expand stream stride rawCell1365
def rawCell1366 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 851)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1203 : ℕ := Short.expand stream stride rawCell1366
def rawCell1367 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x32fd56ee050b3d699cf33dcf1921bde2930470f03c8096e178588a6b3cdb77296ab23d4c2000000,1), (0x1d00200,2), (0x581ea0320e3c0f00f5601819e8353400006ad7d19a238dea20fb42cb80005800000000000000000,3), (0xb313b18e2a00380526f104320000e006c0000000002a0021605824000011002e005c000022001c17,4), (0x796dbea89c7f5e49304644a8c65a501be410d2f4bf972bf18f39fcd1640b100075f7c8887c601d77,5), (0x83800e5a200440032ee014000001de782ea9e0098438ff658bed5b375d2f5bbba599d801c532698c,6), (0x9dacb2b71e56519987712d0002f00a062803a01b972f14f86b,7), (0x980a0800000000906407019b74a800000000000000000,9), (0x18154ac642301e705ae01834000240025130000000000,11), (0x8ab1378bba35bcf51511af95a49405a591086c413760c5981ee5c0200000000000000004c00c0000,13), (0x1f427b806eb4c27606544910613d601b3c51aece18f4c6b7aea1191209faaab1c003a2640d6c108f,14), (0xaab044bbcba25758c7cf80e082b1152f39a348b5a02b35d2f23dc80c00090700006c000032000000,15), (0x7400028000100000140181e00001b2871a8a1a560731826f0816181a52d6a5f83e25eb7077cde16,16), (0xa309b458b8eca1b275ee8b530ba0cba74ab185a73a4bad779e1ab493800031800003200000000140,17), (0xb3c0f6811002060012a05c133e281ec0c2dccc431511a9597988c51f7b90f04a905925548a056426,18), (0x8dc1e0ab99a2810a03060381a380030742a51400000090176003c169802304d2094afe0610204c80,19), (0xa3b630354099014022e090200081face352764869642325246851831a5afad82d25dc9ebe63178e0,20), (0x38f17800da9db090ac00200548355,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v163 : ℕ := Short.expand stream stride rawCell1367
def rawCell1368 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1204 : ℕ := Short.expand stream stride rawCell1368
def rawCell1369 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 822)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1205 : ℕ := Short.expand stream stride rawCell1369
def rawCell1370 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x71bb88f603e4a6005fbdf1565bafc2c2abb17c98d16c10000000000000000000000000000000000,1), (0xf00100,2), (0x340990000950090762803c0428066080000a8b5881bda71f62bfc9a280004c00000000000000000,3), (0xc46af35805e82a098897071000002006c00000000006007340e81000000000360070000028018c0c,4), (0xe8af0b14ce8165de0450d898390ea2867a5b3bd5874a5b34ba6fad29a80a8801b312cc61b20019ce,5), (0xae8c045f4000000700007dc0000302b012721199f7aafeb799202cb5a5cde5e700c866190590a7c7,6), (0x10d59f2528e60de08b87e58003101a031e0f7413c10bca8886,7), (0x360e0000000180680302bb7a8c00000000000000000,9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,10), (0xd8327b819d50fab40480b036000100076bd0000000000,11), (0x5400c0000,13), (0x801b0006000c0018000d000000006e4800000000000000000000000000000000000000000000000,18), (0xaec03c78181841b2003904c0b4000c043a135c00d800a03fa00141c3827c025c05119b0500006c00,19), (0x46e02c41e0018010260580e000000000000000000000000000000000000000000000070080,20), (0x19300000adc0000000000c00001a781a0,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v164 : ℕ := Short.expand stream stride rawCell1370
def rawCell1371 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 849)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1206 : ℕ := Short.expand stream stride rawCell1371
def rawCell1372 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x32750ab80c71f81e35cb11b38633b18afb2cc7ad676c7aeb1f24510f92dc4ea0d739d3500000000,1), (0x300060,2), (0x80c882e091c130283e01c144005338000d4973ae2dd218f098ee710c0001800000000000000000,3), (0x479add1485703c05625303d60000000100000000003a004940b02e000010000e00380000320c440a,4), (0x49b26478da26b633f6642b502b72de65651f1110cf20cc91c00c921a10155800133fa9f11d206096,5), (0xe3400f6000028004580029c00001ec683815d24a507d6bad3379a48997719860b9af6042b85e5c48,6), (0x8362798eb06353c89b66df800ec40d059e053c130d07ad49ef,7), (0x88120b00000000507014025a876800000000000000000,9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,10), (0x4018de4a480c2150d560e0160001600278e0000000000,11), (0x4c0030000,13), (0x78001000e001c0038000480000000e32c00000000000000000000000000000000000000000000000,18), (0x3c135f220474015807702c1ec801d069eec9800380090220000810383da03040d8d550300005000,19), (0x16004c40b3c0800ba068220280c0000000000000000000000000000000000000000000000c03c0,20), (0xe2003980009780a21a514794000009b0287,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v165 : ℕ := Short.expand stream stride rawCell1372
def rawCell1373 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1207 : ℕ := Short.expand stream stride rawCell1373
def rawCell1374 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 821)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1208 : ℕ := Short.expand stream stride rawCell1374
def rawCell1375 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x710d66680aba4ca3bcd4693620406d817b79751375b170000000000000000000000000000000000,1), (0xf00100,2), (0x4403900605b4010207b0601db80dd300001176b56d6dca8065b76a2840007400000000000000000,3), (0xad30454fbd58000b526e008400020000c0000000001e002420281e00001800120064000028099c18,4), (0xf253904bd39656ca133742520563402ce5e058e5ad2240b7dbdc7a4bac168801bd9b18cce4c05ec3,5), (0xbc160e55c000800e00009000000385d009c182b38431259cf09b14c9903d930760d8d38752bb4fc7,6), (0xb52511cfa22f04aaafd75d400c181b00d200b402a2244e769a,7), (0x68280c00000000c0581c06e7e43c00000000000000000,9), (0xa000000000000000000000000000000000000000000000000000000000000000000000,10), (0x81c2326e194f918c04014000040043ab0000000000,11), (0x648dcdc1f68d6fb9244c6de56524092d44427a088bc83d44173f41000000000000000005800b8000,13), (0xc3d19e8313af1191a2855045186f40c0ee9c6ab3c62c35adf32846c0c3766c8c7001f0192353043b,14), (0x6c8c154efa2ab4d632fb2608248c4d49cf68d12d281bcd17b4cf4203000a01c0007800001c000000,15), (0x3c00048000040000240c03600001e4a0d6609691a1cc22ba422486c294b5ab66c9a97a9f1d77495,16), (0x28c3e155267d09e0bf7362d44e8a3a2bd3ac2179ca936b3cf7c4acac80008c400001c00000000240,17), (0x7ec0b583a404300785a03915c3c803eb10b7721881456a574e6620cbdce4ba12a055499512093911,18), (0xb480489a959501a602860501d9000903d2dc4c0010011074e00680730314005e08e3b60305007820,19), (0x14804a40d001e0202e0a03d671ad49b831a39180969121478c297b6d50b0f66a7ef983dca0,20), (0x7c005600000c01700000000001400001ac0280,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v166 : ℕ := Short.expand stream stride rawCell1375
def rawCell1376 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1209 : ℕ := Short.expand stream stride rawCell1376
def rawCell1377 : ℕ := by
  run_tac
    let w := short (thin 10 0x26fe51c2e94e3ea2b284254c71f5d1116ba206d6a3cdaeaa2500919ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1210 : ℕ := Short.expand stream stride rawCell1377
def rawCell1378 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3a3766ca00368d26ce08166a7a29748dc6a57617e8f814f684d7afebef8df380603875980000000,1), (0xe00040,2), (0x2414d808087811072a005c0b902eec0000a640440c61049138f593e540004000000000000000000,3), (0x1b88b8c0b48812068d74012a00018006c00000000020000fc0583400000c002a001000002405ac0f,4), (0x40b27f6c45440e98b81c9908b7da84d661173f78b2b50e3ae83110361c16c800b9af93f7b6a06f63,5), (0x9af204c540034002880099c00001e15821bf31126cb0e46b8543dd0ca87a8b8f197105e9021c6051,6), (0x2f23ac904450695be455dac008141a014c0b8012f062c802ea,7), (0x281c04000000000020040502b06400000000000000000,9), (0x2000000000000000000000000000000000000000000000000000000000000000000000,10), (0x3014c04b193b6cac04a0300c000300051260000000000,11), (0x79ee4d516ce8eba3ce4fc54ece4c1370e452da8aeacbb8f4150b4140000000000000000540058000,13), (0xf2d48683d019148dab2ee265da6a20f6eb3f4470f799b319707276f4d34cc1ee100174d97a3ba53a,14), (0xc1ee9e42b1772387beba2f8b29ee589842cee678703048b9b943520b801c00400058000004000000,15), (0x2c0001c0002400000e0f0340000169aaec7c8d3da84f2f1a52ccb7f73863735745f35187cd134a3,16), (0x76d3690e775e4b64af5079b856cbb172e71f28c84726c62c35f1d9c40000ef4000004000000000e0,17), (0x2e806301a5053c05a7000978409c1b83d461129ea3a4cc8e227fa8fad425aaa7c00f933e6603895d,18), (0x920176175293c02a821a01c08c00110148faa0007800c00b6005000b024107220994e30225402120,19), (0x1e0038a098c180710010000a82cc15d998093dc895e4bb3d2bb7ef70dac0d464b61c5e89e6d5c0,20), (0x3a9b02c500f00b02e09780945002d05a000011c8331,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v167 : ℕ := Short.expand stream stride rawCell1378
def rawCell1379 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 849)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1211 : ℕ := Short.expand stream stride rawCell1379
def rawCell1380 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3d5a3c1205a3aebb7d9ae6bd7555211904d9c19c85a5bea65d93ba187d09c13a31faa3114000000,1), (0x1600020,2), (0x5412480205a40206c3103005e017d2800003f483041ab4e34d2c73e500005400000000000000000,3), (0xb3b471be514018022d1903640000a00040000000000a001f80d0220000150002005c00002600ec1e,4), (0x6db8c91ecfe1d8952ab8c2e2316b07504bec9a5253d193cbc8886323b807000112d9c794d8f02784,5), (0x60b20db2c007800756e0b1800000f8981dec7b4688c2faa816f6cfcb5384afbc249dce92df038f62,6), (0xa05f1ed7a1bbda3556515d800ba0160606079c0a57553b874e,7), (0x603a0480000001607809018a543000000000000000000,9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,10), (0x702cada2855ca08aaaa0f01e00028004f0b0000000000,11), (0x1000c0000,13), (0xe0000000000000000000000000000045800000000000000000000000000000000000000000000000,18), (0x34c0fe0f2679c1b6807a04c1e80006006a918c00f001403bc004411a802602580080f70380001800,19), (0x9ed750000001c00024a0000201800000000000000000000000000000000000000000000000040000,20), (0x758b10000d00120200000700eafb0fe1a600000000012,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v168 : ℕ := Short.expand stream stride rawCell1380
def rawCell1381 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1212 : ℕ := Short.expand stream stride rawCell1381
def rawCell1382 : ℕ := by
  run_tac
    let w := short (thin 10 0x28c251b87a0e3964328e884d939ad347b5a6dd6aad40d68c91a0b96341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1213 : ℕ := Short.expand stream stride rawCell1382
def rawCell1383 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x328a70ce032defce9fdcf2f8eb154587088bd88991de3dace0e9d2605757b7bdb201d7f08000000,1), (0x1500300,2), (0x3815782e0a500a052150780ae00f61800031fb368f01e113e3b21b63c0000000000000000000000,3), (0xbbef683848b03000b35d044a00030000c000000000360035207020000018000600640000100c6419,4), (0xcfa32c5a69e8ede876d03863ba86564cee765887ecc74c81758bb35de01ae8003e5b4fb5b1501794,5), (0x547c089e000580075000d40000036fe018ac82b679a5d9f57478f0c39c12ea78891370282bd07b21,6), (0x350394d69df3faf8cefcec400b3c05017204e416df65714a45,7), (0xc8000580000000806400029ef6d000000000000000000,9), (0xa800000000000000000000000000000000000000000000000000000000000000000000,10), (0x1023b1904a9e49e4a080780c000300003a10000000000,11), (0x6800b0000,13), (0xf0000000000000000000000000000098800000000000000000000000000000000000000000000000,18), (0xeec0f2242a03c1ee81f001c12e001d054a9ce4000801806e0001c07e020f046207123b0140005800,19), (0xd1aa0000007000014c05028030000000000000000000000000000000000000000000000000c0000,20), (0x64d803d4002c08000e0200000441bc3b6d083a00000068019,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v169 : ℕ := Short.expand stream stride rawCell1383
def rawCell1384 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1214 : ℕ := Short.expand stream stride rawCell1384
def rawCell1385 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 609)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1215 : ℕ := Short.expand stream stride rawCell1385
def rawCell1386 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 796)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1216 : ℕ := Short.expand stream stride rawCell1386
def rawCell1387 : ℕ := by
  run_tac
    let w := short (thin 10 0xa4651c4994e4222b313a54e7175d50feba20f6ab43daea84b5091bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1217 : ℕ := Short.expand stream stride rawCell1387
def rawCell1388 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 808)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1218 : ℕ := Short.expand stream stride rawCell1388
def rawCell1389 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4d5dcc0805b2fdebc18445e3ab8d72a444b9caec1daea60422d168bfa31cc6a4000000000000000,1), (0x400340,2), (0x140ba02e04e0190448e0240d1815c700007b5e962dfc056ec97bbd16c0003c00000000000000000,3), (0xba53b7cef4e81c0176a800340003000500000000002e005d40e01800000000060028000038054004,4), (0xac13b156ec432f25b867598aad3414b60549d0e2dc29ce85f5f31e10100af00100629bb22dd06d1b,5), (0xed7800916006400500002b80000060781eb75c2f46e98492606f5dc762ce89af622a0e3e1b7aeea7,6), (0xf6f55d34d1c404aaafd7a10009c00f06bc0cdc021b2927b9a3,7), (0x824070000000160541004c5515400000000000000000,9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,10), (0x2fbc082dd9ad40420683a0001c004c7c0000000000,11), (0xb9af9f24238d1d70b4394a9539b20ec70956c9c89d318f2804ecc0d0000000000000000680010000,13), (0xa422d6002b06027ae928100b2c09e89531d70237212a5849b129b283d1a8afa20a148a84e9e2bcea,14), (0x139a4f48eaa309514837b08d4c180f2d5baf110a9ba8925c0874c805000c0140005400001c000000,15), (0x3c000500006000001e0e80400000f07af6f40a9807d5cee7d9de6fc7408ab87ad6234bdd9b38f17,16), (0xcd91be061c281981b9434e8972ec68d18a5e6cbccd7d0841ac587a98800030c00000a00000000120,17), (0x88013b002e0530059380933d2a641c13f035407ec8237af414784693d235231e4615693e207f300c,18), (0x654036b121f1400880ac004082001e0408ad1c002000a01d8004c180839c0738078b6a050fc01d60,19), (0x244ad04a605e404003c0b01a0c830044f2c30afb680d879ed2c4b28adf53984aa048dc2901669960,20), (0xddb28b02800000009d0000304000180e700000000001e001c19e8324,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v170 : ℕ := Short.expand stream stride rawCell1389
def rawCell1390 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1219 : ℕ := Short.expand stream stride rawCell1390
def rawCell1391 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1220 : ℕ := Short.expand stream stride rawCell1391
def rawCell1392 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7707492208504eedc9c8cf525e50540391c998b5550bee0072e59cf0266cae65000000000000000,1), (0x1c000c0,2), (0x1801001208780b024630101ac011080000cd987317dd5dbb3f3ab78dc0000000000000000000000,3), (0x34b746060a40120cc7bb0466000240078000000000220035c018240000030004001c00000002a000,4), (0xa83775866db33663f5c7b9df4b9c93440be92681e28dc9b0b5a214b454155000686bb376e4002845,5), (0xac560f15c007800080004e400000e67001abdc2b5e8e9bcacae3db43a20b015fb3da366ce63d2fc8,6), (0xf56812968a6a71b2227ca9000a3c0504d40b78108c54a934cc,7), (0x4832018000000100001a0181ab8000000000000000000,9), (0x2800000000000000000000000000000000000000000000000000000000000000000000,10), (0x1f84fad925f7ab7600b80c0001c00174c0000000000,11), (0xf20d52f919a95fca2e5391a3e684b565e29b5653531040b40846c0800000000000000004c0008000,13), (0x88e0d981a0b2d6f2b5e7e9360c90d2e6ad09acdb6326091c9d409c4642ad7011c74ce98d28c67996,14), (0x56bcdf20f21968e32d3c9ddd6e2910c5467deefcc4090a0ae5beda00000504000050000014000000,15), (0x60000600006c00000a070080000162d8dd3b4228adea9037ba4a93d5120365c59c04d22bce15904,16), (0xb3ed2485598c9931bacd7665d5f8bd0ef1e25c2848b4000c7aa50c6b000021400001a000000000e0,17), (0x93c108016103f401b6c0ab3cd5b0141e70c0e038252e8589686342e3b58947012dab429294805422,18), (0xcbc108f18cd2013d810600c0b1801d00c558540060007017c006c153009402ee00d0cb0360302aa0,19), (0x21cb304c60be41906580a01605815a6738e63a3cc67daf72a0439d5ddb33c86942458a8e2667f020,20), (0xc1fc6b6dc000c0000000848000556000280e08000000000000054157006d,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v171 : ℕ := Short.expand stream stride rawCell1392
def rawCell1393 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1221 : ℕ := Short.expand stream stride rawCell1393
def rawCell1394 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3257a1ee0f14867d696f445c426774492868fc08619e39dfe6c6105275abf61de719ca5c0000000,1), (0x5001e0,2), (0x741bb012056016017d204004c83b1500000c2a023af533c1c026e3aac0005c00000000000000000,3), (0x3936fc4a6c100e0e5ba5048800006004c0000000000c005c00d03c00001600300074000030016004,4), (0x840938c65e8a68549232d4c7d1946f3017ce1ef13756ad8cf4633ab4040b0000b2a0e502a5e05570,5), (0x741806548004400ba800c680000296a82611bd03ed31a2e503b5275c9a95002b129d3d33f4a07359,6), (0x39c2c0495d1fb7cf511a73c00c5802049408a00a1bbb004c46,7), (0x602e0c80000001b074180051df2800000000000000000,9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,10), (0x10304c43a2a750534de0183000004000ad40000000000,11), (0x98d44ecc752773aba3cbf2a530b3a4a724f813cbdd071604031b80300000000000000006c0020000,13), (0x914c15802082119e87363c5c0ac55ed0a065a14ea5160f5a271e1b1a18816807a6aecf95ef4a4e90,14), (0xd8a6198ede2f6ed521fa5f1b0d6c66490b673b9a49a26be39de38200001d0180005c000036000000,15), (0x24000240003800003a06822000010ec147b05989233bf01cebfaeb15de0555bd59b018ee6dc4071,16), (0x8661e7b37597a8b2b6016d7c744fa7639338f1837e040014a2bdd4a800008f4000002000000002c0,17), (0x64063010c06440286002526145017dd534625898df8346103a058db068f1e81e76c58f6f6301198,18), (0x32c16ee709a7403201e9000069800e02510c5000b000d064c001019202da04a6021864028c500880,19), (0x8db4b02ca0e1015051207822098362a6b4da365a4d6629e8801b5a4742abab2f78ca9b9256a7e980,20), (0x13305a6a839a07581c04c403180101000182e0d101a7f091bf5e001004380b2,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v172 : ℕ := Short.expand stream stride rawCell1394
def rawCell1395 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 840)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1222 : ℕ := Short.expand stream stride rawCell1395
def rawCell1396 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 818)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1223 : ℕ := Short.expand stream stride rawCell1396
def rawCell1397 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5848c3e60662478782e22cf087745ade6c218acc9a8cd2746a50f4a742c01f9a000000000000000,1), (0x1200300,2), (0x540d70180d9c0805c28004096816d6000098cf7115d92ab4d8f525dc40002c00000000000000000,3), (0xad5ba32e2d983606b13d03220002e005800000000030005660d82e000006002a00280000340bdc0b,4), (0x6656a03a35a5012a59b29b32395a999cba0cad4ef45588cd208b70e2640a30018709c965aab0617c,5), (0xd63808df600480040000a18000037c081828b052c6afcccf3b21710759b070256225d8f0a88e1892,6), (0x543c68544d9bdc8bbf06a2c007b01d05240b58115e805663cb,7), (0x8240a80000000401813049a4f5800000000000000000,9), (0x4800000000000000000000000000000000000000000000000000000000000000000000,10), (0x581f121207d3087168e008140002e001a450000000000,11), (0xde7a1b17437e1b6cf29b337233f01c9e2894d4b27e93e63c0d42c050000000000000000180040000,13), (0xbea42582e4c0642f49d33aa8f2d980bf9bcbb304bdc7e8c7449abdb516c3367a800345f25f8ea956,14), (0x367aa391ac99d86dedb64dd34e7a86e21037bb86980c164d6e12d40e800702000054000020000000,15), (0x6800064000280000320b82c000015e4ba3dd23cf4a1b49d694f13db9cf189edd175cdc22eb82d38,16), (0x9f955a639dd393556ac4dc4e95d1ec9eb8cbca2211f831e90dbe467100007bc00002000000000320,17), (0x4d812883c9062e0e28c09a4e146409dc251804b72ce8376190ddcbb6b5096cb87060fccbb80cc24f,18), (0x3f0062d8dd2f005280360240b0000a04291f540050009014e006400b820005260f6e8005e8500140,19), (0x1d1801400ea40a00780d01e0e82e38746e2414f7425754dcf4cfd7b9e363625152c87d58377b6e0,20), (0x1d1001c180000000001400000008080000d4000300ce400000000002001808d03b2,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v173 : ℕ := Short.expand stream stride rawCell1397
def rawCell1398 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1224 : ℕ := Short.expand stream stride rawCell1398
def rawCell1399 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1a0063ce04312cbdac6b1f278d4c061a477f6ec093842d0bef7414ba6dd113c12dae1bb28000000,1), (0x1400380,2), (0x819683206881c05026040125013bb80006e1ea04e3b41fb4982479780000000000000000000000,3), (0x8a98b96488481808cd6a00da00022002400000000032007b40a0120000110014004c0000160b7018,4), (0xb4ee92da0682b8928a70c06af1f1e375c9bb02469658ae011ea2240728154800de1e63bd83c022a2,5), (0xc0c090dc007800c2980ed800003ab083b14b48a0e4ea93a49a8b8428ae231a77d201eb728728e1a,6), (0xd4b2ee092baef6e3134d1ac00ea41c06fc0d9417044963d33c,7), (0xb8200300000000a0681c0416c40c00000000000000000,9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,10), (0x50269e57b1972a429320f01e000060020740000000000,11), (0x8ab1378bba35bcf51511af95a49405a591086c413760c5981ee5c020000000000000000180048000,13), (0x1f427b806eb4c27606544910613d601b3c51aece18f4c6b7aea1191209faaab1c003a2640d6c108f,14), (0xaab044bbcba25758c7cf80e082b1152f39a348b5a02b35d2f23dc80c00090700006c000032000000,15), (0x7400028000100000140181e00001b2871a8a1a560731826f0816181a52d6a5f83e25eb7077cde16,16), (0xa309b458b8eca1b275ee8b530ba0cba74ab185a73a4bad779e1ab493800031800003200000000140,17), (0x7bc016819005860292a0a4133e28103042dccc431511a9597988c51f7b90f04a905925548a056426,18), (0xc5805d006104010c807601c14b000e02ca7ae400e801a021e00600ef036204540450d40310201080,19), (0x2004e00800c540407960e82e06807ace352764869642325246851831a5afad82d25dc9ebe631f860,20), (0x61803a00568000000009141807440ccc0006aa0c02c056808d06fe2c8000541c38308,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v174 : ℕ := Short.expand stream stride rawCell1399
def rawCell1400 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1225 : ℕ := Short.expand stream stride rawCell1400
def rawCell1401 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 817)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1226 : ℕ := Short.expand stream stride rawCell1401
def rawCell1402 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x584806d002941d17004b224830150daf2b990f726f97c69b9f4e966e8a693628000000000000000,1), (0xc001a0,2), (0xc13200007881a0583a0301aa0039c80002ef310f1b6aabbcd732bcc80003c00000000000000000,3), (0xc18f907840e82e0d18d6013600028005400000000004006740581c000007000c007800001c01e41d,4), (0xc4114e32d38c95bea0c92aad744b4d75728277c22576ee2e019d32cb3c02a00023ef5ce778d02434,5), (0x51e07d22001800e00001f40000022d80fdf02734cb47c3c4d289ab3e855bc588c3623e02b4ec2b3,6), (0x4a5da1c49525425d55fb36c00868100516060c1548ad2cd656,7), (0x6800008000000010580204f455e000000000000000000,9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,10), (0x10335cd0696349ae5740280c000060053b70000000000,11), (0x95c7e21d0d3142902ed57eba63e71c1457a727c14d5fc8ac11f200d00000000000000002c0028000,13), (0xe3fd4681e2334cb47229e4b977614ccda0498e142112f2a34ba6dcb6a32517322f5f9885f543e5a5,14), (0xa1278470d2db12216b8960664604b8f48c156661556064c34032300f000c06400074000032000000,15), (0x74000340005c00002a0d03000001438c7a6f48581a4f0cd07beaf61db38e3d57c53aacd614f3df9,16), (0x9e7c785c1a74f923b0b5e501d97a0f283da4b89b3aab18bcddf02b7d00002c000003600000000180,17), (0x554077034006460363808f1040940bafb21987ac071ec20c6333fbc3299a89dc0977454e01ae5a8e,18), (0x5341a9644b64c041025a0700fe001b05c35354000800604080004027805903f000aac50381401260,19), (0xb0a9b054c01c80b01820381e008098871e651cd5b93a3cdeb77e1ca73683f5d9b9594576d00452a0,20), (0x22e0021900019b8064ccbc003000000008281b057006004087810293985cc6006c1d4809b,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v175 : ℕ := Short.expand stream stride rawCell1402
def rawCell1403 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1227 : ℕ := Short.expand stream stride rawCell1403
def rawCell1404 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5c45abc60a496ab4152bd692aabd515eeba4a366cb4a364d65f22374342a62423706a3340000000,1), (0x1000380,2), (0x6015401c00b80504ae406c199802188000b204c339e0361cab6d1b4e80001c00000000000000000,3), (0xa08b5e993e08120b957d06ea0002c0010000000000180062c028380000130002001400001c0b2801,4), (0xca9c40599703a21515c3414848420f9503644984dab27491207555c1f81d1801113ada8b9ec009aa,5), (0x9e38087300064006ec00cc80000379f038caeaa15cfa08e6cfc13dc946211b5d9c2623f5cdae78f4,6), (0xee4f7a06a0b5e1a701fe56c0086411020c0f2409a76e4c9e62,7), (0xf01e01800000005014030469224800000000000000000,9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,10), (0xe805412418d8324c1d409814000340077990000000000,11), (0xa77170e44b8a50a06aaddd9f1cb8c7833569aae8537676680cb880b0000000000000000280098000,13), (0x3eee5583708ae3a11d8a3d0fd99a4375481e60850855b48ada2fa7a589c981dd0bf4e6276c5cb969,14), (0x2878611e34f0d50858ea1a3811a126bd22893b8893491512c0888c0b80030380003c00001c000000,15), (0x3c0002c0007400001a0b00c000005ce3165bc292469b47059edbb5c55c63ee5d315f273485bef6e,16), (0xe3af9274169f0f4c8d2d3940fa5c9b482f654c3ecc9ac66e2fb81bdb000049000003c00000000060,17), (0xb419982c003b00898e061c414241a3ddc8e21e301f630e3188ede78c87666660a3ec9518163d4b3,18), (0xe40d819d336c16101c40240b2801302b3e004001000a016c005000e816106f001002400c0506f80,19), (0xac23e03620c041a02640e02208802621f719662de85f8775bdd9a729acb8bf47ea56499f840a95a0,20), (0x65c13780840380e50301752e06901d0790021807034200820020418400ba1e9400780fd8024,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v176 : ℕ := Short.expand stream stride rawCell1404
def rawCell1405 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1228 : ℕ := Short.expand stream stride rawCell1405
def rawCell1406 : ℕ := by
  run_tac
    let w := short (thin 35 0xfb92896e50e5184a400a2b60825582a8a68086b5a8e294ae5aa8b190acfb21857ed4aafba89c3d099bea093964308e8845e190a1fea02447418f6281919d05c3320b5a880e12d0610060d8bdc134758285d6d60b79a8b5034e324696e58d2da31ae193b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1229 : ℕ := Short.expand stream stride rawCell1406
def rawCell1407 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2ed8692403c8c160e08bdd1773d19a4b2b47984e8a249847805390e4cb4708ba000000000000000,1), (0x700180,2), (0x7805c00a03981503b640201ed83c3c0000819a7623b53aee53a8a7a6c0002400000000000000000,3), (0xbdacdb7771c0200810b607ac0003200240000000003a002e40b00800001a000c002800000c080019,4), (0x54fa073a226f4ed3e413b53cef43c8358dddad183b46bca7d62385b70c083800067048b254703e08,5), (0xa10007388001000c80008a00000060c02482892973fb67636d81c895f1a42711d504b8b611e032b5,6), (0x8cfb0ad79e73553663567e4001dc0001b40694106bdccdf450,7), (0xa830080000000070540402757db800000000000000000,9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,10), (0x600c582b9ab4e353a6004006000100017ae0000000000,11), (0xa2f807eacef1a8091fabf1f04a6eb2f0413c0e65abaac33c035140800000000000000003c0010000,13), (0x1057ba814d1d2b7544099a56a2c77a5f8dcec49563354dcbd13b6eac5dc73ef011e3068f03784f0c,14), (0x799768f0a3897c736c20f55352024363e9391dca37b6af4db4396c04800506400014000002000000,15), (0x540002800064000022040220000019fb86223d98d6dd0bcaee638279b81a6f9e7a358418e08bea8,16), (0x5548983935265a75a992ab54a3140cabd8ae73c622d021069ddcaa348000100000034000000001a0,17), (0x3e80600344045e0ddac03b63020c1c63f489e6d383a7143225caad52e0531cbaa46f39b292fda946,18), (0x5ec0192a27a840c2003d01808e8019077c10980060019076e000c0fd02f500e00aef1805052000c0,19), (0x8364033404240001b4028200c800ce3d02a61d0689cf9f66aaeaf9689b2838774e69a22098ce6c0,20), (0x60e0022e0002030580f202d3920609f80d007c099c0000ca068140f4c16a613043ce00080a7828c,21)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v177 : ℕ := Short.expand stream stride rawCell1407
def rawCell1408 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 840)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1230 : ℕ := Short.expand stream stride rawCell1408
def rawCell1409 : ℕ := by
  run_tac
    let w := short (thin 10 0xd78a1c3214e8ee2b314654d0835d1016ba237d6a931ae898350a33ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1231 : ℕ := Short.expand stream stride rawCell1409
def rawCell1410 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x405c417c010159f7bbcbd4877c724845d580baa131bacc1cd7ae64515c6d48ed3280b6840000000,1), (0x300200,2), (0x401a082c04ec03003a70041c7001be80009e769c3dd4dea09b805c3b00002400000000000000000,3), (0xbd0faebaec300a0a660d01cc00010001c0000000003c004ee0683c0000170032001400001c00601a,4), (0x5778bee88cb650325f4eaf532a3e6abe1eba791542ae00992180a429841b80010644c74e6e304f71,5), (0x45ec0189c0000009200032400000a148222eaded383c2256d4b4060bdb1eb70442d5513e217ba68f,6), (0x3b8de685eacdab60f28bac800ae011066005100d1ea523473c,7), (0xc81804000000015054030226e8bc00000000000000000,9), (0x8000000000000000000000000000000000000000000000000000000000000000000000,10), (0x3393b62f1201cd6580b032000100005590000000000,11), (0x555c0bb56778d404cfd57cd82577497c01964732d1f461dc112c8040000000000000000540090000,13), (0xc2bdd00b68ab5b2e014cd2a5963adabc6ef605a319aaea5f89db6566cf39f5908b183c3a1b46586,14), (0xb8eabc3a51c49f31f6007ea9a1013135d594cce51bfa57e6ca9c960a001207000048000020000000,15), (0x68000140007000003002030000010cbdc3111fcc697e85e47731c1b8dd0575cfb91ac20e60c5f44,16), (0x2e85441e9a172d3a94c9d58a51c806d5cc5739e3154810c15eea751a000008000001a000000002c0,17), (0x83403001a2062e0ead609db081440e9dda4cf17941f3821b12e157a930398a7c52779c59697e94a3,18), (0x73003444045000f6009601006280190265aca4005000c06d40078148813c06e8049b1b0042904c60,19), (0x80122019a02180004e60203c04800675c81530e8b04f7cfb25d377cb06c941e3ba714d1104c07160,20), (0x78268010009810a02c1730179492202ac1b079a0c9c0d04480b80a07cc0c90746c5b8000405d014b,21), (0x10c,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v178 : ℕ := Short.expand stream stride rawCell1410
def rawCell1411 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1232 : ℕ := Short.expand stream stride rawCell1411
def rawCell1412 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x38a3cda80d0881a32ecc3a99218a70c28c7b89dc239d5cc923f6114b8de022d5818a328bc000000,1), (0x300300,2), (0x401a68360c600506a690181d10397b0000cb7d471f2330aa5aaa78dd00006800000000000000000,3), (0x399de48b269022098c1302b200012000800000000030002b80b0020000010020005c0000160a601b,4), (0x119705f4a491473b469d240a74cafc0697de08a369fd4bba66cc2eb6bc14b001462c902eefe02762,5), (0x6caa04f88003000ba56084c00000cdd83221a68bd278a247204fb56db113e6fd3e530d101869dfb9,6), (0x7c7097fba11e3900d2f41dc006081001d408d4167d33defbca,7), (0x80600000000010020000002bbe000000000000000000,9), (0xc800000000000000000000000000000000000000000000000000000000000000000000,10), (0xf00a5e082710f7ca2b20b02a00000002c2f0000000000,11), (0x800d8000,13), (0x7000000000000000000000000000001a800000000000000000000000000000000000000000000000,18), (0xf280f2d40b9f404d82280680fd8016043827ac00b801e0520002810c8270059e0bad0b0500003000,19), (0x1614b000000780007a20d808030000000000000000000000000000000000000000000000000d8000,20), (0x4001e038013010007000000000180090202000819000202800004413ebcfe9200000000a8011,21), (0x59374,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v179 : ℕ := Short.expand stream stride rawCell1412
def rawCell1413 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 840)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1233 : ℕ := Short.expand stream stride rawCell1413
def rawCell1414 : ℕ := by
  run_tac
    let w := short (thin 10 0x28a19bea0e3fd43288e84c25a0d175b5a2de6aad18d68c9da0b79b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1234 : ℕ := Short.expand stream stride rawCell1414
def rawCell1415 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5db4851805cf1ea839b4b1d4eb17b616b68a70d6238536b6bc66f4eec708c5858ee40d2d0000000,1), (0x800020,2), (0x411581800ec060135302004502a1c0000b6c2d9c6011765c2ac036680003c00000000000000000,3), (0x1238f215a3a00604f69d058a0003400680000000000a006600c834000003000a00100000260cc402,4), (0xaeb7c1eecfea84f7a08187bc9cd52ada3561f18765ec22ddfb5a7bcf3017700145445ec84aa02739,5), (0xdd802f50000c00ec20031c0000126b809612f6f0f5813ad2b5b5fa84775bf8f6712aed89e44f45d,6), (0xb1e4194997ac461d649900800ea81c011001e812d36f5da7a5,7), (0xd02a0c0000000020081303acc41800000000000000000,9), (0xf000000000000000000000000000000000000000000000000000000000000000000000,10), (0xb01a22561423ca39d300781a0002e005e4e0000000000,11), (0x300088000,13), (0x980000000000000000000000000000dac00000000000000000000000000000000000000000000000,18), (0x6b403be9d3f0811d01090780db000d07333f3c00c000806540038168826b00e00030c304c0002400,19), (0x4a75a0000007800027a008100d000000000000000000000000000000000000000000000000060000,20), (0x341700300a001400400c000000000d140204ea00401b003a05800003c037c3a5f3c0000000d8008,21), (0x706f05900,22)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v180 : ℕ := Short.expand stream stride rawCell1415
def wireM9R15S0 : ℕ × ℕ := by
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
    let x ← collect [804, 807, 809, 810, 817, 818, 819, 821, 822, 823, 824, 825]
    let y ← collect [1301, 1303, 1304, 1305, 1312, 1313, 1314, 1316, 1317, 1318, 1319, 1320]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM9R15S0 : Bundle.Follows s 33554432 wireM9R15S0.1 wireM9R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM9R15S1 : ℕ × ℕ := by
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
    let x ← collect [145, 1326, 147, 1328, 149, 1352, 796, 808]
    let y ← collect [1326, 1327, 1328, 1329, 1352, 1353, 1386, 1388]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM9R15S1 : Bundle.Follows s 33554432 wireM9R15S1.1 wireM9R15S1.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM9R12S0 : ℕ × ℕ := by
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
    let x ← collect [826, 825, 824, 823, 822, 821, 819, 818, 817]
    let y ← collect [1322, 1334, 1347, 1362, 1369, 1374, 1391, 1396, 1401]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM9R12S0 : Bundle.Follows s 1048576 wireM9R12S0.1 wireM9R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM9R24S0 : ℕ × ℕ := by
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
    let x ← collect [227, 244, 609]
    let y ← collect [1323, 1337, 1385]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM9R24S0 : Bundle.Follows s 1099511627776 wireM9R24S0.1 wireM9R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM9R9S0 : ℕ × ℕ := by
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
    let x ← collect [849, 847, 845, 843, 840, 837, 834]
    let y ← collect [1331, 1333, 1336, 1346, 1361, 1368, 1373]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM9R9S0 : Bundle.Follows s 32768 wireM9R9S0.1 wireM9R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM9R6S0 : ℕ × ℕ := by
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
    let x ← collect [851, 264, 267, 849, 847, 845, 843, 840, 837, 834]
    let y ← collect [1339, 1343, 1344, 1349, 1364, 1384, 1390, 1395, 1400, 1405]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM9R6S0 : Bundle.Follows s 1024 wireM9R6S0.1 wireM9R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM9R3S0 : ℕ × ℕ := by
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
    let x ← collect [851, 849, 847, 845, 843, 840]
    let y ← collect [1351, 1371, 1376, 1393, 1403, 1408]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM9R3S0 : Bundle.Follows s 32 wireM9R3S0.1 wireM9R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

def wireM9R0S0 : ℕ × ℕ := by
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
    let x ← collect [851, 849, 847, 845, 843, 840]
    let y ← collect [1366, 1379, 1381, 1398, 1411, 1413]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM9R0S0 : Bundle.Follows s 1 wireM9R0S0.1 wireM9R0S0.2 :=
  Bundle.follow readyGate0 (by decide +kernel) (by decide +kernel)

lemma q1148 : Good s t1148 := shift hs t1148 1099546263552 0xc110074e50002000fd70057e4001c000fe40057d70004000d460057fa001b000d3300583a0016000d5d00585e000d001a1d00349f001500157100323f000a0022e50031ac000a001efb00319200150022990031a60018001db20031db0005001e610031f900020023190032900013001e170031f40009001deb0032020018001e2a0032040011001df30032a9001400193300321e000200199e003248000c001e0f00333300060019b90032ea000b001e340033b6000b003b160016ab00070037cf0016fc00180037d0001a5b001b0035540015e200130037ec001a89001400350900139a001800352200139700110038040017b8000e00354d0013d1000b0038080017f6000b0034f50017f4001c0032c70013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1149 : Good s t1149 := Bundle.recover ready fiveMask_ok wiredM9R15S0 0 (by decide) t1149 q694 (by decide +kernel) (by decide +kernel)
lemma q1150 : Good s t1150 := shift hs t1150 1099546296320 0xfe40074e500030023190057d7000e001deb00583a0019001e2a00585e00130037df0031a5001a00384a003202001a0038690032040015003804003333001a00354d0032ea00010038080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1151 : Good s t1151 := Bundle.recover ready fiveMask_ok wiredM9R15S0 5 (by decide) t1151 q697 (by decide +kernel) (by decide +kernel)
lemma q1152 : Good s t1152 := Bundle.recover ready fiveMask_ok wiredM9R15S0 10 (by decide) t1152 q699 (by decide +kernel) (by decide +kernel)
lemma q1153 : Good s t1153 := Bundle.recover ready fiveMask_ok wiredM9R15S0 15 (by decide) t1153 q700 (by decide +kernel) (by decide +kernel)
lemma q1154 : Good s t1154 := shift hs t1154 1099547279361 0x10a60074e50003001e610057d7000e001e5800583a001900232c00585e00130038510031a5001a003554003202001a0037ec003204001500384e003333001a0038440032ea0001003bc50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1155 : Good s t1155 := shift hs t1155 1099547279392 0x104b0074e50003001db20057d7000e00225d00583a0019001e5800585e00130037e20031a5001a0037d0003202001a0035540032040015003b4e003333001a00384e0032ea00010038440033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1156 : Good s t1156 := shift hs t1156 1099547279360 0xde40074e50008000fd70057d700050010360057fa001c00104b00583a00090010a600585e00120019a700323f001500232e003192000a002299003290000f001d8f0031f40018001db2003202000d001e61003204001a0022930032a90007001de300321e0005001e3b003248000200225d0033330016001e580032ea000d00232c0033b6000d003cf10016ab00180037e20012d8001700385100130d000f0037d00017b800090035540013d100130037ec0017f600130037d40017f4001b0035510013bb00130037f90018260014003b4e00235e000500384e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1157 : Good s t1157 := shift hs t1157 1099547279360 0x152500587b0010000fd70057d7000a0010360057fa001800104b00583a00170010a600585e000a001f6700349f00070019a700323f001200274d0031ac001d0022e50031a8000300232e003192001200233c0031cd00090023b80031ba00120022590031a600180023280031a5000d0023120031db001900239f0031f90002002299003290001e001d8f0031f4000f001db20032020016001e6100320400100022930032a90003001de300321e000d001e3b003248001800225d0033330008001e580032ea000d00232c0033b6001d003cf10016ab00060037bb00127c00030037f00012fc00060037e20012d8001200385100130d0017003b60001a5b00090038660015e2001b003bb0001a8900020035540013d100020037ec0017f6000b0037d40017f400010035510013bb00030037f9001826000b003b4e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1158 : Good s t1158 := shift hs t1158 1099547280384 0x10360074e50003001d8f0057d7000e001de300583a0019001e3b00585e0013003b380031a5001a0034cc003202001a0034f300320400150037d4003333001a0035510032ea00010037f90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1159 : Good s t1159 := shift hs t1159 1099547279360 0xde40074e500020014820057e4001c000fd70057d700040010360057fa001b00104b00583a00160010a600585e000d001f6700349f00150019a700323f000a00274d0031ac000a00232e00319200150022590031a600180023120031db000500239f0031f900020022990032900013001d8f0031f40009001db20032020018001e6100320400110022930032a90014001de300321e0002001e3b003248000c00225d0033330006001e580032ea000b00232c0033b6000b003cf10016ab0007003b380016fc0018003b60001a5b001b0038660015e20013003bb0001a8900140034cc00139a00180034f300139700110037d00017b8000e0035540013d1000b0037ec0017f6000b0037d40017f4001c0035510013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1160 : Good s t1160 := Bundle.recover ready fiveMask_ok wiredM9R15S0 20 (by decide) t1160 q707 (by decide +kernel) (by decide +kernel)
lemma q1161 : Good s t1161 := Bundle.recover ready fiveMask_ok wiredM9R15S0 25 (by decide) t1161 q708 (by decide +kernel) (by decide +kernel)
lemma q1162 : Good s t1162 := Bundle.recover ready fiveMask_ok wiredM9R15S0 30 (by decide) t1162 q709 (by decide +kernel) (by decide +kernel)
lemma q1163 : Good s t1163 := shift hs t1163 1099547312128 0xfd70074e500030022990057d7000e001db200583a0019001e6100585e00130037920031a5001a0037db003202001a00380e00320400150037d0003333001a0035540032ea00010037ec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1164 : Good s t1164 := Bundle.recover ready fiveMask_ok wiredM9R15S0 35 (by decide) t1164 q711 (by decide +kernel) (by decide +kernel)
lemma q1165 : Good s t1165 := Bundle.recover ready fiveMask_ok wiredM9R15S0 40 (by decide) t1165 q712 (by decide +kernel) (by decide +kernel)
lemma q1166 : Good s t1166 := Bundle.recover ready fiveMask_ok wiredM9R15S0 45 (by decide) t1166 q713 (by decide +kernel) (by decide +kernel)
lemma q1167 : Good s t1167 := Bundle.recover ready fiveMask_ok wiredM9R15S0 50 (by decide) t1167 q714 (by decide +kernel) (by decide +kernel)
lemma q1168 : Good s t1168 := Bundle.recover ready fiveMask_ok wiredM9R15S0 55 (by decide) t1168 q715 (by decide +kernel) (by decide +kernel)
lemma p152 : Good s v152 := Short.verify (d:=stride) hs stream_ok v152 [(0x245ee91413816c8357d196e69499a1e867ba8000000000000000000000000000000000,packedGroup1), (0x1200000,packedGroup2), (0xc80000000000000000002800000000000000000000000,group11), (0x8ab1378bba35bcf51511af95a49405a591086c413760c5981ee5c0200000000000000003c0088000,group13), (0x1f427b806eb4c27606544910613d601b3c51aece18f4c6b7aea1191209faaab1c003a2640d6c108f,group14), (0xaab044bbcba25758c7cf80e082b1152f39a348b5a02b35d2f23dc80c00090700006c000032000000,group15), (0x7400028000100000140181e00001b2871a8a1a560731826f0816181a52d6a5f83e25eb7077cde16,group16), (0xa309b458b8eca1b275ee8b530ba0cba74ab185a73a4bad779e1ab493800031800003200000000140,group17), (0x3c006801000060012a004133e28000002dccc431511a9597988c51f7b90f04a905925548a056426,group18), (0x4400b800001c00000000000000000000000000001400680000026004dba0010200080,group19)] (Packet.join (Packet.add 15 q1128 (Packet.add 16 q1129 (Packet.add 30 q1130 (Packet.add 12 q1131 (Packet.add 3 q1132 (Packet.add 19 q1133 (Packet.add 15 q1134 (Packet.add 29 q1135 (Packet.add 9 q1136 (Packet.add 14 q1137 (Packet.add 23 q1138 (Packet.add 4 q1139 (Packet.add 13 q1140 (Packet.add 1 q1141 (Packet.add 22 q1142 (Packet.add 21 q1143 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 15 q1144 (Packet.add 13 q1145 (Packet.add 9 q1146 (Packet.add 3 q1147 (Packet.add 3 q1148 (Packet.add 12 q1149 (Packet.add 20 q1150 (Packet.add 16 q1151 (Packet.add 6 q1152 (Packet.add 18 q1153 (Packet.add 20 q1154 (Packet.add 4 q1155 (Packet.add 3 q1156 (Packet.add 1 q1157 (Packet.add 25 q1158 (Packet.add 18 q1159 (partial_zero s))))))))))))))))) (Packet.add 6 q1160 (Packet.add 4 q1161 (Packet.add 25 q1162 (Packet.add 14 q1163 (Packet.add 18 q1164 (Packet.add 26 q1165 (Packet.add 24 q1166 (Packet.add 25 q1167 (Packet.add 26 q1168 (partial_zero s)))))))))))) (by decide +kernel)
lemma q1169 : Good s t1169 := Bundle.recover ready fiveMask_ok wiredM9R12S0 0 (by decide) t1169 p110 (by decide +kernel) (by decide +kernel)
lemma q1170 : Good s t1170 := Bundle.recover ready fiveMask_ok wiredM9R24S0 0 (by decide) t1170 p39 (by decide +kernel) (by decide +kernel)
lemma q1171 : Good s t1171 := shift hs t1171 67141632 0x160b0074e500030019c50057d7000e00155000583a001900156c00585e00130019440031a5001a001ea5003202001a001f090032040015001eba003333001a001abb0032ea0001001f640033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1172 : Good s t1172 := shift hs t1172 67174400 0x19c50074e500030023520057d7000e001ea500583a0019001f0900585e0013002d160031a5001a002fc4003202001a002fbc0032040015002fa1003333001a002dc80032ea0001002fbb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1173 : Good s t1173 := Bundle.recover ready fiveMask_ok wiredM9R15S1 0 (by decide) t1173 p23 (by decide +kernel) (by decide +kernel)
lemma q1174 : Good s t1174 := Bundle.recover ready fiveMask_ok wiredM9R15S1 5 (by decide) t1174 q1173 (by decide +kernel) (by decide +kernel)
lemma q1175 : Good s t1175 := Bundle.recover ready fiveMask_ok wiredM9R15S1 10 (by decide) t1175 p24 (by decide +kernel) (by decide +kernel)
lemma q1176 : Good s t1176 := Bundle.recover ready fiveMask_ok wiredM9R15S1 15 (by decide) t1176 q1175 (by decide +kernel) (by decide +kernel)
lemma p153 : Good s v153 := Short.verify (d:=stride) hs stream_ok v153 [(0x401d80007041206fd605c092838940000ed375113608fadec12f2cc00005400000000000000000,packedGroup3), (0xd0e690b1b6a81a0a71aa06e60001c002000000000006001720083800001800260058000006044009,group4), (0x729d25beb0642565aa55bc54e28e0db2e1d8c541b9f00d2228c5987aec12a8009b26a06bd1103ab4,group5), (0xd5aa007a0002c00d0000828000018ad015aeb774f734bd1993062d3e70d67433e50abc243d50a7d6,group6), (0x95ed7b6f01868e4ddd83038008c80b0706031c01795d902e56,group7), (0x28140000000001601c0e0003500000000000000000000,group9), (0xe800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x14a024b3ab6c896a800000000000014000000000000,group11), (0xd8000000000000000000000000000000000000000000000000000000000000000000000000000000,group18), (0xac003ab66d4ac04b81350440ae80040399638800a801902c0005003081af03d407278f00c0007000,group19)] (Packet.add 3 q1169 (Packet.add 28 q1170 (Packet.add 28 q1131 (Packet.add 8 q1172 (Packet.add 1 q1174 (Packet.add 18 q1176 (partial_zero s))))))) (by decide +kernel)
lemma q1177 : Good s t1177 := Bundle.recover ready fiveMask_ok wiredM9R9S0 0 (by decide) t1177 p117 (by decide +kernel) (by decide +kernel)
lemma p154 : Good s v154 := Short.verify (d:=stride) hs stream_ok v154 [(0xc634564e5870bf8edee4830000000000000000000000000000000000,packedGroup1), (0x1d227f1375637bea2a035f6959280a4b6010dc8266c38b301dcbc0400000000000000001800d8000,group13), (0x36c4e780dc69c4ec08a99220c27ac0363aa359bc31ab8d6b7c4a303413d55d23900364c058d8a11e,group14), (0x5d228973b64cacb18fbe098305620b567356154b48167b25e573d00880120640005c000026000000,group15), (0x6c00050000200000280303c00001750a351c34ac0a630c9e10a83134a5ad4bd1744bd6e4cf9bc2d,group16), (0x4e11783551d943746fdc1ea417c1964ed5630b4e74955aef3d352b27000063000002600000000280,group17), (0x7800d0001000c00216000647cd0000005a99c86226152b6d319883ef721e89520364aa1540a4c4c,group18), (0x6800a80000700000000000000000000000000000400078001000a0041030020400100,group19)] (Packet.join (Packet.add 27 q1177 (Packet.add 4 q1169 (Packet.add 16 q1129 (Packet.add 29 q1130 (Packet.add 16 q1131 (Packet.add 6 q1132 (Packet.add 7 q1133 (Packet.add 30 q1134 (Packet.add 27 q1135 (Packet.add 18 q1136 (Packet.add 28 q1137 (Packet.add 15 q1138 (Packet.add 8 q1139 (Packet.add 26 q1140 (Packet.add 2 q1141 (Packet.add 13 q1142 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 11 q1143 (Packet.add 30 q1144 (Packet.add 26 q1145 (Packet.add 18 q1146 (Packet.add 6 q1147 (Packet.add 6 q1148 (Packet.add 24 q1149 (Packet.add 9 q1150 (Packet.add 1 q1151 (Packet.add 12 q1152 (Packet.add 5 q1153 (Packet.add 9 q1154 (Packet.add 8 q1155 (Packet.add 6 q1156 (Packet.add 2 q1157 (Packet.add 19 q1158 (partial_zero s))))))))))))))))) (Packet.add 5 q1159 (Packet.add 12 q1160 (Packet.add 8 q1161 (Packet.add 19 q1162 (Packet.add 28 q1163 (Packet.add 5 q1164 (Packet.add 21 q1165 (Packet.add 17 q1166 (Packet.add 19 q1167 (Packet.add 21 q1168 (partial_zero s))))))))))))) (by decide +kernel)
lemma q1178 : Good s t1178 := Bundle.recover ready fiveMask_ok wiredM9R9S0 5 (by decide) t1178 p116 (by decide +kernel) (by decide +kernel)
lemma q1179 : Good s t1179 := Bundle.recover ready fiveMask_ok wiredM9R12S0 5 (by decide) t1179 q715 (by decide +kernel) (by decide +kernel)
lemma p155 : Good s v155 := Short.verify (d:=stride) hs stream_ok v155 [(0x585164860f1e49293d5bc54fde0d831876894ab01537a8000000000000000000000000000000000,packedGroup1), (0x1300000,packedGroup2), (0x900000000000000000001808000340000040000000000,group11), (0x8611b2ae9317145c31b03ab131b00c8f1bad2575153447080af480b0000000000000000440058000,group13), (0xd2b79002fe6eb7254d11d9a2595c00914c0bb8f08664ce68f8d890b2cb33e11e0028b2685c45ac5,group14), (0x3e1161bd4e88dc784145d074d611a767bd311987880fb74646bcac0400030780002400003a000000,group15), (0x5000060000580000300080a000009655138372c257b0d0e5ad334808c79c8ca8ba0cae7832ecb5c,group16), (0x892c96f188a1b49b50af8647a9344e8d18e0d737b8d939d3ca0e263b800010800003a00000000300,group17), (0x1400c801a00020058e00687bf6000002b9eed615c5b3371dd8057052bda555830706cc1980c76a2,group18), (0x6c00a8000018000000000000000000000000000038005000f0020007312001ab002c0,group19)] (Packet.join (Packet.add 16 q1178 (Packet.add 15 q1179 (Packet.add 7 q1170 (Packet.add 24 q1129 (Packet.add 10 q1130 (Packet.add 5 q1131 (Packet.add 1 q1132 (Packet.add 27 q1133 (Packet.add 5 q1134 (Packet.add 20 q1135 (Packet.add 3 q1136 (Packet.add 15 q1137 (Packet.add 18 q1138 (Packet.add 22 q1139 (Packet.add 25 q1140 (Packet.add 21 q1141 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 28 q1142 (Packet.add 7 q1143 (Packet.add 5 q1144 (Packet.add 25 q1145 (Packet.add 3 q1146 (Packet.add 1 q1147 (Packet.add 1 q1148 (Packet.add 4 q1149 (Packet.add 17 q1150 (Packet.add 26 q1151 (Packet.add 2 q1152 (Packet.add 6 q1153 (Packet.add 17 q1154 (Packet.add 22 q1155 (Packet.add 1 q1156 (Packet.add 21 q1157 (partial_zero s))))))))))))))))) (Packet.add 29 q1158 (Packet.add 6 q1159 (Packet.add 2 q1160 (Packet.add 22 q1161 (Packet.add 29 q1162 (Packet.add 15 q1163 (Packet.add 6 q1164 (Packet.add 19 q1165 (Packet.add 8 q1166 (Packet.add 29 q1167 (Packet.add 19 q1168 (Packet.add 13 p154 (Packet.add 16 p152 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q1180 : Good s t1180 := Bundle.recover ready fiveMask_ok wiredM9R9S0 10 (by decide) t1180 p115 (by decide +kernel) (by decide +kernel)
lemma q1181 : Good s t1181 := Bundle.recover ready fiveMask_ok wiredM9R24S0 5 (by decide) t1181 p45 (by decide +kernel) (by decide +kernel)
lemma p156 : Good s v156 := Short.verify (d:=stride) hs stream_ok v156 [(0x3cc0159c0a4cb859de75aa4c0864aae09b7cad8c731a10000000000000000000000000000000000,packedGroup1), (0x1900320,packedGroup2), (0x7800000000000000600005000000000000000000,group9), (0x58000000000000000000283a0003c0001050000000000,group11), (0x9b72323e09729046dbb3921a9ad816d2bbbd85f77437c2b808c080f00000000000000000800e0000,group13), (0x3c2e6100ec50ee6e5d7aafbae790a03f1163954c39d3ca520cd7b93f3c89937380020fe6dcacfbc4,group14), (0x9373eab105d54b29cd04d9f7db73b2b630972ed2d02432e84b30bc0c801506000004000022000000,group15), (0x40000340007800001a03808000001b5f299f696e5e33dd45bddb793d6b4a549936568560e288b6a,group16), (0xd73c1eaad982f61f408c9d2bb175c5d42c53de86356c94c3083b53530000738000022000000001a0,group17), (0x1000a001b000e007a4006ea3c3400002f488de77eba95a8b199df34231b45ed502ab66aec06c6ee,group18), (0x68007800000400000000000000000000000000000400e000a002e0074b2003af003c0,group19)] (Packet.join (Packet.add 21 q1180 (Packet.add 10 q1181 (Packet.add 4 q1179 (Packet.add 16 q1170 (Packet.add 18 q1129 (Packet.add 8 q1130 (Packet.add 5 q1131 (Packet.add 7 q1132 (Packet.add 3 q1133 (Packet.add 4 q1134 (Packet.add 16 q1135 (Packet.add 21 q1136 (Packet.add 12 q1137 (Packet.add 2 q1138 (Packet.add 30 q1139 (Packet.add 20 q1140 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 23 q1141 (Packet.add 10 q1142 (Packet.add 18 q1143 (Packet.add 4 q1144 (Packet.add 20 q1145 (Packet.add 21 q1146 (Packet.add 7 q1147 (Packet.add 7 q1148 (Packet.add 28 q1149 (Packet.add 26 q1150 (Packet.add 27 q1151 (Packet.add 14 q1152 (Packet.add 11 q1153 (Packet.add 26 q1154 (Packet.add 30 q1155 (Packet.add 7 q1156 (partial_zero s))))))))))))))))) (Packet.add 23 q1157 (Packet.add 17 q1158 (Packet.add 11 q1159 (Packet.add 14 q1160 (Packet.add 30 q1161 (Packet.add 17 q1162 (Packet.add 12 q1163 (Packet.add 11 q1164 (Packet.add 9 q1165 (Packet.add 25 q1166 (Packet.add 17 q1167 (Packet.add 9 q1168 (Packet.add 19 p154 (Packet.add 22 p152 (Packet.add 29 p155 (partial_zero s)))))))))))))))))) (by decide +kernel)
lemma q1182 : Good s t1182 := Bundle.recover ready fiveMask_ok wiredM9R6S0 0 (by decide) t1182 p118 (by decide +kernel) (by decide +kernel)
lemma q1183 : Good s t1183 := shift hs t1183 2050 0x1c030074e5000300214c0057d7000e0021d800583a00190025c900585e00130030860031a5001a002efd003202001a0030cc00320400150030f3003333001a0030f80032ea000100327a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1184 : Good s t1184 := shift hs t1184 2081 0x17910074e50003001cec0057d7000e0021d900583a00190021d800585e0013002eb50031a5001a002eec003202001a002efd00320400150030f4003333001a0030f30032ea00010030f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1185 : Good s t1185 := shift hs t1185 3073 0x1be20074e5000300213d0057d7000e0021b100583a001900261100585e001300307c0031a5001a002ef7003202001a0030c200320400150030eb003333001a0031060032ea00010032820033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1186 : Good s t1186 := Bundle.recover ready fiveMask_ok wiredM9R6S0 5 (by decide) t1186 p53 (by decide +kernel) (by decide +kernel)
def cells20 : List ℕ := [rawCell1280, rawCell1281, rawCell1282, rawCell1283, rawCell1284, rawCell1285, rawCell1286, rawCell1287, rawCell1288, rawCell1289, rawCell1290, rawCell1291, rawCell1292, rawCell1293, rawCell1294, rawCell1295, rawCell1296, rawCell1297, rawCell1298, rawCell1299, rawCell1300, rawCell1301, rawCell1302, rawCell1303, rawCell1304, rawCell1305, rawCell1306, rawCell1307, rawCell1308, rawCell1309, rawCell1310, rawCell1311, rawCell1312, rawCell1313, rawCell1314, rawCell1315, rawCell1316, rawCell1317, rawCell1318, rawCell1319, rawCell1320, rawCell1321, rawCell1322, rawCell1323, rawCell1324, rawCell1325, rawCell1326, rawCell1327, rawCell1328, rawCell1329, rawCell1330, rawCell1331, rawCell1332, rawCell1333, rawCell1334, rawCell1335, rawCell1336, rawCell1337, rawCell1338, rawCell1339, rawCell1340, rawCell1341, rawCell1342, rawCell1343]
def group20 : Short.Bucket s stream stride := ⟨cells20,by decide +kernel,directPush (x:=rawCell1280) (by decide +kernel) q1128 (directPush (x:=rawCell1281) (by decide +kernel) q1129 (directPush (x:=rawCell1282) (by decide +kernel) q1130 (directPush (x:=rawCell1283) (by decide +kernel) q1131 (directPush (x:=rawCell1284) (by decide +kernel) q1132 (directPush (x:=rawCell1285) (by decide +kernel) q1133 (directPush (x:=rawCell1286) (by decide +kernel) q1134 (directPush (x:=rawCell1287) (by decide +kernel) q1135 (directPush (x:=rawCell1288) (by decide +kernel) q1136 (directPush (x:=rawCell1289) (by decide +kernel) q1137 (directPush (x:=rawCell1290) (by decide +kernel) q1138 (directPush (x:=rawCell1291) (by decide +kernel) q1139 (directPush (x:=rawCell1292) (by decide +kernel) q1140 (directPush (x:=rawCell1293) (by decide +kernel) q1141 (directPush (x:=rawCell1294) (by decide +kernel) q1142 (directPush (x:=rawCell1295) (by decide +kernel) q1143 (directPush (x:=rawCell1296) (by decide +kernel) q1144 (directPush (x:=rawCell1297) (by decide +kernel) q1145 (directPush (x:=rawCell1298) (by decide +kernel) q1146 (directPush (x:=rawCell1299) (by decide +kernel) q1147 (directPush (x:=rawCell1300) (by decide +kernel) q1148 (directPush (x:=rawCell1301) (by decide +kernel) q1149 (directPush (x:=rawCell1302) (by decide +kernel) q1150 (directPush (x:=rawCell1303) (by decide +kernel) q1151 (directPush (x:=rawCell1304) (by decide +kernel) q1152 (directPush (x:=rawCell1305) (by decide +kernel) q1153 (directPush (x:=rawCell1306) (by decide +kernel) q1154 (directPush (x:=rawCell1307) (by decide +kernel) q1155 (directPush (x:=rawCell1308) (by decide +kernel) q1156 (directPush (x:=rawCell1309) (by decide +kernel) q1157 (directPush (x:=rawCell1310) (by decide +kernel) q1158 (directPush (x:=rawCell1311) (by decide +kernel) q1159 (directPush (x:=rawCell1312) (by decide +kernel) q1160 (directPush (x:=rawCell1313) (by decide +kernel) q1161 (directPush (x:=rawCell1314) (by decide +kernel) q1162 (directPush (x:=rawCell1315) (by decide +kernel) q1163 (directPush (x:=rawCell1316) (by decide +kernel) q1164 (directPush (x:=rawCell1317) (by decide +kernel) q1165 (directPush (x:=rawCell1318) (by decide +kernel) q1166 (directPush (x:=rawCell1319) (by decide +kernel) q1167 (directPush (x:=rawCell1320) (by decide +kernel) q1168 (directPush (x:=rawCell1321) (by decide +kernel) p152 (directPush (x:=rawCell1322) (by decide +kernel) q1169 (directPush (x:=rawCell1323) (by decide +kernel) q1170 (directPush (x:=rawCell1324) (by decide +kernel) q1171 (directPush (x:=rawCell1325) (by decide +kernel) q1172 (directPush (x:=rawCell1326) (by decide +kernel) q1173 (directPush (x:=rawCell1327) (by decide +kernel) q1174 (directPush (x:=rawCell1328) (by decide +kernel) q1175 (directPush (x:=rawCell1329) (by decide +kernel) q1176 (directPush (x:=rawCell1330) (by decide +kernel) p153 (directPush (x:=rawCell1331) (by decide +kernel) q1177 (directPush (x:=rawCell1332) (by decide +kernel) p154 (directPush (x:=rawCell1333) (by decide +kernel) q1178 (directPush (x:=rawCell1334) (by decide +kernel) q1179 (directPush (x:=rawCell1335) (by decide +kernel) p155 (directPush (x:=rawCell1336) (by decide +kernel) q1180 (directPush (x:=rawCell1337) (by decide +kernel) q1181 (directPush (x:=rawCell1338) (by decide +kernel) p156 (directPush (x:=rawCell1339) (by decide +kernel) q1182 (directPush (x:=rawCell1340) (by decide +kernel) q1183 (directPush (x:=rawCell1341) (by decide +kernel) q1184 (directPush (x:=rawCell1342) (by decide +kernel) q1185 (directPush (x:=rawCell1343) (by decide +kernel) q1186 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1187 : Good s t1187 := Bundle.recover ready fiveMask_ok wiredM9R6S0 10 (by decide) t1187 p54 (by decide +kernel) (by decide +kernel)
lemma p157 : Good s v157 := Short.verify (d:=stride) hs stream_ok v157 [(0x11b6d168015caa8ef5ddf67443872b988d6fa92956448907a7e139a521e867ba000000000000000,packedGroup1), (0x1400260,packedGroup2), (0xc00000000000000000000000000000,group7), (0x5800000000000000440056800000000000000000,group9), (0xe0000000000000000000480e000060000550000000000,group11), (0xe2dd80ec8a9c8415d5fca096a6d415b49fef237d993c74cc023401b00000000000000004400f0000,group13), (0xc93b180323963b13f7566ddf3d8520c9c55ca643ce54729483b5cfcbec2aa2dc60009b3fa7275ee1,group14), (0xa2dd768c49b3534e7041f67cfa9df4a98ca9eab4b02984da1a8c2e07000d01800020000018000000,group15), (0x100002c0005c0000160c802000008af5cae3cb53f59cf361ef57cecb5a52b42e8bb4291b30643d2,group16), (0xb1ee87caae26bc8b9023e15be83e69b12a9cf4b18b6aa510c2cad4d880009cc00001800000000160,group17), (0x4002801e0032005e80079b832c00003a566379dd9ead492ce677c108de176ad049b55eaa05b3b3,group18), (0x140068000070000000000000000000000000000060004001a003c006255001fb002e0,group19), (0xbf476be8087ac0600000000006836a6395a1b2f3d33b9bdb53f58f9cb4a1a4ba5bc06d20719108e0,group20)] (Packet.add 4 q1187 (partial_zero s)) (by decide +kernel)
lemma q1188 : Good s t1188 := Bundle.recover ready fiveMask_ok wiredM9R9S0 15 (by decide) t1188 p114 (by decide +kernel) (by decide +kernel)
lemma q1189 : Good s t1189 := Bundle.recover ready fiveMask_ok wiredM9R12S0 10 (by decide) t1189 q714 (by decide +kernel) (by decide +kernel)
lemma p158 : Good s v158 := Short.verify (d:=stride) hs stream_ok v158 [(0x20bd7da40176c84eaddd67de005c87849603a10ba0d070000000000000000000000000000000000,packedGroup1), (0x1400080,packedGroup2), (0x200000000000000000000000000000,group7), (0x9800000000000000180041800000000000000000,group9), (0xa0000000000000000000b8040001200006b0000000000,group11), (0xbcf626aaa6f474d9e53766a66764193c53292d45f565dc781a8580a00000000000000001400d8000,group13), (0x7d4a4b01e8888a4e97877513e537007f7597e2287bcdd18ea83d3b7a29a664f70002aaecbd1dd28d,group14), (0x64f74723583bb0cbdf4d93e49cf52ccc206f732c38182c1edc25a80d800e0400002c000002000000,group15), (0x540004c000500000260781a00000bc9766ba479e943793ad29665b7b9c31b9bb26f9a8c1f60da51,group16), (0x3f68b4c73baf24ba55a8b8dd2b27d83d7387946423b263561a7ccce20000f7800000200000000260,group17), (0x340018012001e005180049c284c00000a30894f51d26e4701bbd57d6a12d172e045d99f320984be,group18), (0x30000000005400000000000000000000000000005000d000300080024c60012a00280,group19), (0x840c38030000000000300660ecdc4069ee04afa1f9e91faf7b86d644a3a590eab44f3e8e0,group20)] (Packet.add 1 q1188 (Packet.add 30 q1189 (Packet.add 13 p157 (partial_zero s)))) (by decide +kernel)
lemma q1190 : Good s t1190 := Bundle.recover ready fiveMask_ok wiredM9R6S0 15 (by decide) t1190 p117 (by decide +kernel) (by decide +kernel)
lemma p159 : Good s v159 := Short.verify (d:=stride) hs stream_ok v159 [(0x318d1592c385dbdc906000000000000000,packedGroup1), (0xd21a963a3b5fb0c4133abe11b0900487b3398dc75c6767ac185180e0000000000000000000000000,group13), (0xac4f2302a5f24f2b1c500f32b731e0adb04abfc5ad776ef625872dae399bba1aa0022eb4d7e6f38c,group14), (0xba1bc0970f805f7d6b0c9d67925b372295b58897802e97c0c291b80680010280000c000028000000,group15), (0x4400020000700000100a81800000321dbbd67a4b1e9a984d39926da843de858d93458f2aa6a1a7e,group16), (0x85b83cf88d88a63e4585d74333656f8448fa9fb29049bdc558aa361900005ac00002800000000100,group17), (0x3000e8013002a0072e004c2952000000fda25d57433b179f4d55dac6153c1c810782440880450eb,group18), (0x7800d8000008000000000000000000000000000060007801b0004001b100032e00380,group19), (0x365fc003000140000000000008801ba37622d38b150f5e404b9c2d5a87acbf8fde18a18b1357e1c0,group20)] (Packet.add 27 q1190 (Packet.add 4 q1188 (Packet.add 11 q1187 (partial_zero s)))) (by decide +kernel)
lemma q1191 : Good s t1191 := Bundle.recover ready fiveMask_ok wiredM9R3S0 0 (by decide) t1191 p118 (by decide +kernel) (by decide +kernel)
lemma q1192 : Good s t1192 := Bundle.recover ready fiveMask_ok wiredM9R15S1 20 (by decide) t1192 p25 (by decide +kernel) (by decide +kernel)
lemma q1193 : Good s t1193 := Bundle.recover ready fiveMask_ok wiredM9R15S1 25 (by decide) t1193 q1192 (by decide +kernel) (by decide +kernel)
lemma q1194 : Good s t1194 := shift hs t1194 68157441 0x14f50074e500030019b80057d7000e001a1c00583a0019001ed800585e0013002d590031a5001a002aeb003202001a002d610032040015002d8d003333001a002d9f0032ea0001002f8d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1195 : Good s t1195 := shift hs t1195 68157472 0x15210074e500030019810057d7000e001e6d00583a0019001a1c00585e0013002d5a0031a5001a002d14003202001a002aeb0032040015002f78003333001a002d8d0032ea0001002d9f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1196 : Good s t1196 := shift hs t1196 68157440 0x15920074e5000800148b0057d700050014e40057fa001c00152100583a00090014f500585e001200158100323f0015001f27003192000a001df4003290000f0019440031f40018001981003202000d0019b8003204001a001e0d0032a9000700196a00321e00050019b70032480002001e6d0033330016001a1c0032ea000d001ed80033b6000d002f660016ab0018002d5a0012d80017002d5900130d000f002d140017b80009002aeb0013d10013002d610017f60013002d430017f4001b002a6a0013bb0013002d600018260014002f7800235e0005002d8d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1197 : Good s t1197 := shift hs t1197 68157440 0x1a0300587b001000148b0057d7000a0014e40057fa001800152100583a00170014f500585e000a0011a900349f000700158100323f00120023490031ac001d001ef60031a80003001f270031920012001f510031cd0009001f650031ba0012001dfb0031a60018001e390031a5000d001e850031db0019001e3a0031f90002001df4003290001e0019440031f4000f00198100320200160019b80032040010001e0d0032a9000300196a00321e000d0019b70032480018001e6d0033330008001a1c0032ea000d001ed80033b6001d002f660016ab0006002d3000127c0003002d650012fc0006002d5a0012d80012002d5900130d0017002fc6001a5b0009002d8e0015e2001b002f95001a890002002aeb0013d10002002d610017f6000b002d430017f40001002a6a0013bb0003002d60001826000b002f7800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1198 : Good s t1198 := shift hs t1198 68158464 0x14e40074e500030019440057d7000e00196a00583a00190019b700585e0013002f610031a5001a002a0a003202001a0029fa0032040015002d43003333001a002a6a0032ea0001002d600033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1199 : Good s t1199 := shift hs t1199 68157440 0x15920074e500020018f50057e4001c00148b0057d700040014e40057fa001b00152100583a00160014f500585e000d0011a900349f001500158100323f000a0023490031ac000a001f270031920015001dfb0031a60018001e850031db0005001e3a0031f90002001df400329000130019440031f4000900198100320200180019b80032040011001e0d0032a9001400196a00321e00020019b7003248000c001e6d0033330006001a1c0032ea000b001ed80033b6000b002f660016ab0007002f610016fc0018002fc6001a5b001b002d8e0015e20013002f95001a890014002a0a00139a00180029fa0013970011002d140017b8000e002aeb0013d1000b002d610017f6000b002d430017f4001c002a6a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p160 : Good s v160 := Short.verify (d:=stride) hs stream_ok v160 [(0x1ca611980d2fb0c0640e111b49d3bd09c09db7b4577062875c2ae9ae06318b2c785e61140000000,packedGroup1), (0x200360,packedGroup2), (0x341820020ca00600aa20640888240200008e3a10a7098931496553c100005800000000000000000,packedGroup3), (0x7be3acfb00482a02688602d200022003000000000002006780c0260000050022006400000009ec1a,group4), (0x32053370d3bc19960a528d36a07759973d7aa52ccc1b2c0578281a2c01998019135693aeb8059dd,group5), (0x4f1208b80000800c2c00ecc00002fb600928116e83792c6a4436d28bf4a23302b81c94622fc0faef,group6), (0x5404512657f66c532ee02e8008c40a021604300385b20b4faa,group7), (0x1012020000000090480900835a9c00000000000000000,group9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x1671fb7e17014edce0b83a000220009e90000000000,group11), (0xbcf626aaa6f474d9e53766a66764193c53292d45f565dc781a8580a0000000000000000580088000,group13), (0x7d4a4b01e8888a4e97877513e537007f7597e2287bcdd18ea83d3b7a29a664f70002aaecbd1dd28d,group14), (0x64f74723583bb0cbdf4d93e49cf52ccc206f732c38182c1edc25a80d800e0400002c000002000000,group15), (0x540004c000500000260781a00000bc9766ba479e943793ad29665b7b9c31b9bb26f9a8c1f60da51,group16), (0x3f68b4c73baf24ba55a8b8dd2b27d83d7387946423b263561a7ccce20000f7800000200000000260,group17), (0x3340018012001e005180049c284c00800a30894f51d26e4701bbd57d6a12d172e045d99f320984be,group18), (0x3d00d224aedc417f03b10281c5800103b3ed1c002001602f2001c112805503f20020890512a02e80,group19), (0x64c3903c20c84070366058220380e60ecdc4069ee04afa1f9e91faf7b86d644a3a590eab44f6e860,group20)] (Packet.add 8 q1191 (Packet.add 23 q1190 (Packet.add 22 q1187 (Packet.add 29 p159 (Packet.add 20 p157 (Packet.add 8 p158 (Packet.add 25 q1193 (Packet.add 10 q1194 (Packet.add 14 q1195 (Packet.add 16 q1196 (Packet.add 21 q1197 (Packet.add 12 q1198 (Packet.add 13 q1199 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q1200 : Good s t1200 := Bundle.recover ready fiveMask_ok wiredM9R9S0 20 (by decide) t1200 p113 (by decide +kernel) (by decide +kernel)
lemma q1201 : Good s t1201 := Bundle.recover ready fiveMask_ok wiredM9R12S0 15 (by decide) t1201 q713 (by decide +kernel) (by decide +kernel)
lemma p161 : Good s v161 := Short.verify (d:=stride) hs stream_ok v161 [(0xbbaa2d202f6ca4140d430154bb5a31b5a87737e00d848000000000000000000000000000000000,packedGroup1), (0x200300,packedGroup2), (0x2c16001e06ec1a04b9c0041e101a9b000088fae5ebad7b7aed01f96d00004000000000000000000,packedGroup3), (0x6f6b271e31010082b5000020002600480000000003a002c80983000000a0028005800003803580b,group4), (0x828de88c2839b660bc94d1bd55cabe32d2feda392a08a40276f31e1d500dc80046e61190a0f0204c,group5), (0x1c5a0ace80028000800018c0000339400d9a170bc8f271f33ad7afa30587be13c8b7ddd588561bcd,group6), (0x7875eacfc63359d1132e8c400e900b007a04ec01a13a9b3a22,group7), (0x682e0d800000018074060543833800000000000000000,group9), (0x800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x3830d06402c25607af20b0220003c00643b0000000000,group11), (0xe2dd80ec8a9c8415d5fca096a6d415b49fef237d993c74cc023401b0000000000000000000058000,group13), (0xc93b180323963b13f7566ddf3d8520c9c55ca643ce54729483b5cfcbec2aa2dc60009b3fa7275ee1,group14), (0xa2dd768c49b3534e7041f67cfa9df4a98ca9eab4b02984da1a8c2e07000d01800020000018000000,group15), (0x100002c0005c0000160c802000008af5cae3cb53f59cf361ef57cecb5a52b42e8bb4291b30643d2,group16), (0xb1ee87caae26bc8b9023e15be83e69b12a9cf4b18b6aa510c2cad4d880009cc00001800000000160,group17), (0x9040f280de03f20b5e806f9b832c0a727a566379dd9ead492ce677c108de176ad049b55eaa05b3b3,group18), (0x1c0c8af1ab9405a80d80780520005031f4ea40008015026600001b4012300ce00065a06dfb04ee0,group19), (0x800a040e0000000000b000a6395a1b2f3d33b9bdb53f58f9cb4a1a4ba5bc06d2071998800,group20)] (Packet.add 15 q1200 (Packet.add 16 q1201 (Packet.add 27 q1189 (Packet.add 26 p157 (Packet.add 27 p158 (partial_zero s)))))) (by decide +kernel)
lemma q1202 : Good s t1202 := Bundle.recover ready fiveMask_ok wiredM9R6S0 20 (by decide) t1202 p116 (by decide +kernel) (by decide +kernel)
lemma p162 : Good s v162 := Short.verify (d:=stride) hs stream_ok v162 [(0x78c669b804d6dc5fac61424f2939878bd50d34aed42e1f5e3c0f0cd19a0a17d6000000000000000,packedGroup1), (0x6001c0,packedGroup2), (0x7407082005301c02a690001a58153c0000ed2052b6f87407eb170ec5c0004400000000000000000,packedGroup3), (0x7a856942d8382408f0b702660001e003800000000010000600200a0000130014002000002600e801,group4), (0x765b9138c77a85799fc2bf9e870dada78525f365464b7b6c1d79af041017d0005d61799150a040b3,group5), (0x5dce0378a005400b0000e4800000ae6003b50aaa6ebc9524b38cc490548269a3e76d8b69d31ee090,group6), (0x7b9547217a1d637440f9aec00c84030182063c010d6741e541,group7), (0x581e098000000170440101b66ed000000000000000000,group9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x50086208081d76173ea028040000c0030f70000000000,group11), (0xac352c7077b7638822757c617120080f66739b8eb0cedf5811a301c0000000000000000580090000,group13), (0x58dc56016aec9c56b88116676e63c05b6285fbaa5aeeddec6a0e5b5cf3177c3540007c69eddd6738,group14), (0x7c35912a3e08bcfad6383acf34366f45297b110f081f2f05842b320d000205000018000012000000,group15), (0xc00040000640000200583000000643b57acf686b935389873a0fa5885bd8b1a2e891ed16c4b0fd,group16), (0xb7269f51a190e6c8f0aaec4764ede08d1e5bb6528917b8e915c2e228000b5800001200000000200,group17), (0x3e012d81c704d60d65e079c52a4012135db4cb8be0677277c9aaf958c6878b9020744881100825d6,group18), (0x80c10d11b470415881270001b98007045f04d000a801e0146005c0d280b502120976fa0667c01320,group19), (0x3629403c6013c000000000000a82974eae452736225cbc8496385ab58b787f5dbcb1421e24bd47c0,group20)] (Packet.add 2 q1202 (Packet.add 29 q1200 (Packet.add 26 q1189 (Packet.add 28 q1187 (Packet.add 21 p159 (Packet.add 25 p157 (Packet.add 1 p158 (Packet.add 16 p161 (partial_zero s))))))))) (by decide +kernel)
lemma q1203 : Good s t1203 := Bundle.recover ready fiveMask_ok wiredM9R0S0 0 (by decide) t1203 p118 (by decide +kernel) (by decide +kernel)
lemma p163 : Good s v163 := Short.verify (d:=stride) hs stream_ok v163 [(0x32fd56ee050b3d699cf33dcf1921bde2930470f03c8096e178588a6b3cdb77296ab23d4c2000000,packedGroup1), (0x1d00200,packedGroup2), (0x581ea0320e3c0f00f5601819e8353400006ad7d19a238dea20fb42cb80005800000000000000000,packedGroup3), (0xb313b18e2a00380526f104320000e006c0000000002a0021605824000011002e005c000022001c17,group4), (0x796dbea89c7f5e49304644a8c65a501be410d2f4bf972bf18f39fcd1640b100075f7c8887c601d77,group5), (0x83800e5a200440032ee014000001de782ea9e0098438ff658bed5b375d2f5bbba599d801c532698c,group6), (0x9dacb2b71e56519987712d0002f00a062803a01b972f14f86b,group7), (0x980a0800000000906407019b74a800000000000000000,group9), (0x18154ac642301e705ae01834000240025130000000000,group11), (0x8ab1378bba35bcf51511af95a49405a591086c413760c5981ee5c0200000000000000004c00c0000,group13), (0x1f427b806eb4c27606544910613d601b3c51aece18f4c6b7aea1191209faaab1c003a2640d6c108f,group14), (0xaab044bbcba25758c7cf80e082b1152f39a348b5a02b35d2f23dc80c00090700006c000032000000,group15), (0x7400028000100000140181e00001b2871a8a1a560731826f0816181a52d6a5f83e25eb7077cde16,group16), (0xa309b458b8eca1b275ee8b530ba0cba74ab185a73a4bad779e1ab493800031800003200000000140,group17), (0xb3c0f6811002060012a05c133e281ec0c2dccc431511a9597988c51f7b90f04a905925548a056426,group18), (0x8dc1e0ab99a2810a03060381a380030742a51400000090176003c169802304d2094afe0610204c80,group19), (0xa3b630354099014022e090200081face352764869642325246851831a5afad82d25dc9ebe63178e0,group20)] (Packet.join (Packet.add 14 q1203 (Packet.add 17 q1202 (Packet.add 9 q1189 (Packet.add 21 q1187 (Packet.add 8 p159 (Packet.add 26 p157 (Packet.add 5 p158 (Packet.add 15 p161 (Packet.add 7 p162 (Packet.add 22 q1193 (Packet.add 2 q1194 (Packet.add 18 q1195 (Packet.add 16 q1196 (Packet.add 13 q1197 (Packet.add 7 q1198 (Packet.add 21 q1199 (partial_zero s))))))))))))))))) (Packet.add 13 p160 (partial_zero s))) (by decide +kernel)
lemma q1204 : Good s t1204 := Bundle.recover ready fiveMask_ok wiredM9R9S0 25 (by decide) t1204 p112 (by decide +kernel) (by decide +kernel)
lemma q1205 : Good s t1205 := Bundle.recover ready fiveMask_ok wiredM9R12S0 20 (by decide) t1205 q712 (by decide +kernel) (by decide +kernel)
lemma p164 : Good s v164 := Short.verify (d:=stride) hs stream_ok v164 [(0x71bb88f603e4a6005fbdf1565bafc2c2abb17c98d16c10000000000000000000000000000000000,packedGroup1), (0xf00100,packedGroup2), (0x340990000950090762803c0428066080000a8b5881bda71f62bfc9a280004c00000000000000000,packedGroup3), (0xc46af35805e82a098897071000002006c00000000006007340e81000000000360070000028018c0c,group4), (0xe8af0b14ce8165de0450d898390ea2867a5b3bd5874a5b34ba6fad29a80a8801b312cc61b20019ce,group5), (0xae8c045f4000000700007dc0000302b012721199f7aafeb799202cb5a5cde5e700c866190590a7c7,group6), (0x10d59f2528e60de08b87e58003101a031e0f7413c10bca8886,group7), (0x360e0000000180680302bb7a8c00000000000000000,group9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xd8327b819d50fab40480b036000100076bd0000000000,group11), (0x5400c0000,group13), (0x801b0006000c0018000d000000006e4800000000000000000000000000000000000000000000000,group18), (0xaec03c78181841b2003904c0b4000c043a135c00d800a03fa00141c3827c025c05119b0500006c00,group19), (0x46e02c41e0018010260580e000000000000000000000000000000000000000000000070080,group20)] (Packet.add 19 q1204 (Packet.add 12 q1205 (Packet.add 23 q1201 (Packet.add 15 q1189 (Packet.add 13 p157 (Packet.add 26 p158 (Packet.add 21 p161 (Packet.add 6 q1193 (partial_zero s))))))))) (by decide +kernel)
lemma q1206 : Good s t1206 := Bundle.recover ready fiveMask_ok wiredM9R3S0 5 (by decide) t1206 p117 (by decide +kernel) (by decide +kernel)
lemma p165 : Good s v165 := Short.verify (d:=stride) hs stream_ok v165 [(0x32750ab80c71f81e35cb11b38633b18afb2cc7ad676c7aeb1f24510f92dc4ea0d739d3500000000,packedGroup1), (0x300060,packedGroup2), (0x80c882e091c130283e01c144005338000d4973ae2dd218f098ee710c0001800000000000000000,packedGroup3), (0x479add1485703c05625303d60000000100000000003a004940b02e000010000e00380000320c440a,group4), (0x49b26478da26b633f6642b502b72de65651f1110cf20cc91c00c921a10155800133fa9f11d206096,group5), (0xe3400f6000028004580029c00001ec683815d24a507d6bad3379a48997719860b9af6042b85e5c48,group6), (0x8362798eb06353c89b66df800ec40d059e053c130d07ad49ef,group7), (0x88120b00000000507014025a876800000000000000000,group9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x4018de4a480c2150d560e0160001600278e0000000000,group11), (0x4c0030000,group13), (0x78001000e001c0038000480000000e32c00000000000000000000000000000000000000000000000,group18), (0x3c135f220474015807702c1ec801d069eec9800380090220000810383da03040d8d550300005000,group19), (0x16004c40b3c0800ba068220280c0000000000000000000000000000000000000000000000c03c0,group20)] (Packet.join (Packet.add 28 q1206 (Packet.add 3 q1204 (Packet.add 30 q1201 (Packet.add 22 q1189 (Packet.add 7 q1187 (Packet.add 20 p157 (Packet.add 9 p158 (Packet.add 18 p161 (Packet.add 10 q1193 (Packet.add 8 p164 (Packet.add 30 q1194 (Packet.add 8 q1195 (Packet.add 17 q1196 (Packet.add 18 q1197 (Packet.add 6 q1198 (Packet.add 4 q1199 (partial_zero s))))))))))))))))) (Packet.add 10 p160 (Packet.add 19 p163 (partial_zero s)))) (by decide +kernel)
lemma q1207 : Good s t1207 := Bundle.recover ready fiveMask_ok wiredM9R9S0 30 (by decide) t1207 p111 (by decide +kernel) (by decide +kernel)
lemma q1208 : Good s t1208 := Bundle.recover ready fiveMask_ok wiredM9R12S0 25 (by decide) t1208 q711 (by decide +kernel) (by decide +kernel)
lemma p166 : Good s v166 := Short.verify (d:=stride) hs stream_ok v166 [(0x710d66680aba4ca3bcd4693620406d817b79751375b170000000000000000000000000000000000,packedGroup1), (0xf00100,packedGroup2), (0x4403900605b4010207b0601db80dd300001176b56d6dca8065b76a2840007400000000000000000,packedGroup3), (0xad30454fbd58000b526e008400020000c0000000001e002420281e00001800120064000028099c18,group4), (0xf253904bd39656ca133742520563402ce5e058e5ad2240b7dbdc7a4bac168801bd9b18cce4c05ec3,group5), (0xbc160e55c000800e00009000000385d009c182b38431259cf09b14c9903d930760d8d38752bb4fc7,group6), (0xb52511cfa22f04aaafd75d400c181b00d200b402a2244e769a,group7), (0x68280c00000000c0581c06e7e43c00000000000000000,group9), (0xa000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x81c2326e194f918c04014000040043ab0000000000,group11), (0x648dcdc1f68d6fb9244c6de56524092d44427a088bc83d44173f41000000000000000005800b8000,group13), (0xc3d19e8313af1191a2855045186f40c0ee9c6ab3c62c35adf32846c0c3766c8c7001f0192353043b,group14), (0x6c8c154efa2ab4d632fb2608248c4d49cf68d12d281bcd17b4cf4203000a01c0007800001c000000,group15), (0x3c00048000040000240c03600001e4a0d6609691a1cc22ba422486c294b5ab66c9a97a9f1d77495,group16), (0x28c3e155267d09e0bf7362d44e8a3a2bd3ac2179ca936b3cf7c4acac80008c400001c00000000240,group17), (0x7ec0b583a404300785a03915c3c803eb10b7721881456a574e6620cbdce4ba12a055499512093911,group18), (0xb480489a959501a602860501d9000903d2dc4c0010011074e00680730314005e08e3b60305007820,group19), (0x14804a40d001e0202e0a03d671ad49b831a39180969121478c297b6d50b0f66a7ef983dca0,group20)] (Packet.add 30 q1207 (Packet.add 1 q1208 (Packet.add 16 q1205 (Packet.add 28 q1201 (Packet.add 24 q1189 (Packet.add 20 p157 (Packet.add 26 p158 (Packet.add 2 p161 (Packet.add 6 p162 (Packet.add 10 q1193 (Packet.add 21 p164 (partial_zero s)))))))))))) (by decide +kernel)
lemma q1209 : Good s t1209 := Bundle.recover ready fiveMask_ok wiredM9R3S0 10 (by decide) t1209 p116 (by decide +kernel) (by decide +kernel)
lemma q1210 : Good s t1210 := shift hs t1210 68190208 0x148b0074e50003001df40057d7000e00198100583a00190019b800585e0013002cf50031a5001a002d50003202001a002d340032040015002d14003333001a002aeb0032ea0001002d610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p167 : Good s v167 := Short.verify (d:=stride) hs stream_ok v167 [(0x3a3766ca00368d26ce08166a7a29748dc6a57617e8f814f684d7afebef8df380603875980000000,packedGroup1), (0xe00040,packedGroup2), (0x2414d808087811072a005c0b902eec0000a640440c61049138f593e540004000000000000000000,packedGroup3), (0x1b88b8c0b48812068d74012a00018006c00000000020000fc0583400000c002a001000002405ac0f,group4), (0x40b27f6c45440e98b81c9908b7da84d661173f78b2b50e3ae83110361c16c800b9af93f7b6a06f63,group5), (0x9af204c540034002880099c00001e15821bf31126cb0e46b8543dd0ca87a8b8f197105e9021c6051,group6), (0x2f23ac904450695be455dac008141a014c0b8012f062c802ea,group7), (0x281c04000000000020040502b06400000000000000000,group9), (0x2000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x3014c04b193b6cac04a0300c000300051260000000000,group11), (0x79ee4d516ce8eba3ce4fc54ece4c1370e452da8aeacbb8f4150b4140000000000000000540058000,group13), (0xf2d48683d019148dab2ee265da6a20f6eb3f4470f799b319707276f4d34cc1ee100174d97a3ba53a,group14), (0xc1ee9e42b1772387beba2f8b29ee589842cee678703048b9b943520b801c00400058000004000000,group15), (0x2c0001c0002400000e0f0340000169aaec7c8d3da84f2f1a52ccb7f73863735745f35187cd134a3,group16), (0x76d3690e775e4b64af5079b856cbb172e71f28c84726c62c35f1d9c40000ef4000004000000000e0,group17), (0x2e806301a5053c05a7000978409c1b83d461129ea3a4cc8e227fa8fad425aaa7c00f933e6603895d,group18), (0x920176175293c02a821a01c08c00110148faa0007800c00b6005000b024107220994e30225402120,group19), (0x1e0038a098c180710010000a82cc15d998093dc895e4bb3d2bb7ef70dac0d464b61c5e89e6d5c0,group20)] (Packet.join (Packet.add 9 q1209 (Packet.add 22 q1207 (Packet.add 24 q1205 (Packet.add 30 q1201 (Packet.add 25 q1189 (Packet.add 17 q1187 (Packet.add 25 p157 (Packet.add 17 p158 (Packet.add 18 p161 (Packet.add 23 p162 (Packet.add 13 q1193 (Packet.add 3 p164 (Packet.add 22 p166 (Packet.add 1 q1194 (Packet.add 26 q1195 (Packet.add 2 q1196 (partial_zero s))))))))))))))))) (Packet.add 20 q1198 (Packet.add 8 q1199 (Packet.add 9 p160 (Packet.add 22 p163 (Packet.add 5 p165 (Packet.add 29 q1210 (partial_zero s)))))))) (by decide +kernel)
lemma q1211 : Good s t1211 := Bundle.recover ready fiveMask_ok wiredM9R0S0 5 (by decide) t1211 p117 (by decide +kernel) (by decide +kernel)
lemma p168 : Good s v168 := Short.verify (d:=stride) hs stream_ok v168 [(0x3d5a3c1205a3aebb7d9ae6bd7555211904d9c19c85a5bea65d93ba187d09c13a31faa3114000000,packedGroup1), (0x1600020,packedGroup2), (0x5412480205a40206c3103005e017d2800003f483041ab4e34d2c73e500005400000000000000000,packedGroup3), (0xb3b471be514018022d1903640000a00040000000000a001f80d0220000150002005c00002600ec1e,group4), (0x6db8c91ecfe1d8952ab8c2e2316b07504bec9a5253d193cbc8886323b807000112d9c794d8f02784,group5), (0x60b20db2c007800756e0b1800000f8981dec7b4688c2faa816f6cfcb5384afbc249dce92df038f62,group6), (0xa05f1ed7a1bbda3556515d800ba0160606079c0a57553b874e,group7), (0x603a0480000001607809018a543000000000000000000,group9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x702cada2855ca08aaaa0f01e00028004f0b0000000000,group11), (0x1000c0000,group13), (0xe0000000000000000000000000000045800000000000000000000000000000000000000000000000,group18), (0x34c0fe0f2679c1b6807a04c1e80006006a918c00f001403bc004411a802602580080f70380001800,group19), (0x9ed750000001c00024a0000201800000000000000000000000000000000000000000000000040000,group20)] (Packet.join (Packet.add 14 q1211 (Packet.add 17 q1209 (Packet.add 9 q1205 (Packet.add 28 q1201 (Packet.add 18 q1187 (Packet.add 19 q1193 (Packet.add 6 q1194 (Packet.add 28 q1195 (Packet.add 15 q1196 (Packet.add 24 q1197 (Packet.add 30 q1198 (Packet.add 21 q1199 (Packet.add 14 p160 (Packet.add 4 p163 (Packet.add 13 p165 (Packet.add 5 q1210 (partial_zero s))))))))))))))))) (Packet.add 22 p167 (partial_zero s))) (by decide +kernel)
lemma q1212 : Good s t1212 := Bundle.recover ready fiveMask_ok wiredM9R0S0 10 (by decide) t1212 p116 (by decide +kernel) (by decide +kernel)
lemma q1213 : Good s t1213 := shift hs t1213 1099514806272 0x14fc0074e500030027710057d7000e0023f800583a00190024d600585e0013003c470031a5001a003c88003202001a003cd60032040015003c99003333001a00391d0032ea0001003d250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p169 : Good s v169 := Short.verify (d:=stride) hs stream_ok v169 [(0x328a70ce032defce9fdcf2f8eb154587088bd88991de3dace0e9d2605757b7bdb201d7f08000000,packedGroup1), (0x1500300,packedGroup2), (0x3815782e0a500a052150780ae00f61800031fb368f01e113e3b21b63c0000000000000000000000,packedGroup3), (0xbbef683848b03000b35d044a00030000c000000000360035207020000018000600640000100c6419,group4), (0xcfa32c5a69e8ede876d03863ba86564cee765887ecc74c81758bb35de01ae8003e5b4fb5b1501794,group5), (0x547c089e000580075000d40000036fe018ac82b679a5d9f57478f0c39c12ea78891370282bd07b21,group6), (0x350394d69df3faf8cefcec400b3c05017204e416df65714a45,group7), (0xc8000580000000806400029ef6d000000000000000000,group9), (0xa800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x1023b1904a9e49e4a080780c000300003a10000000000,group11), (0x6800b0000,group13), (0xf0000000000000000000000000000098800000000000000000000000000000000000000000000000,group18), (0xeec0f2242a03c1ee81f001c12e001d054a9ce4000801806e0001c07e020f046207123b0140005800,group19), (0xd1aa0000007000014c05028030000000000000000000000000000000000000000000000000c0000,group20)] (Packet.join (Packet.add 6 q1212 (Packet.add 25 q1213 (Packet.add 11 q1208 (Packet.add 7 q1205 (Packet.add 17 q1201 (Packet.add 13 q1189 (Packet.add 25 q1187 (Packet.add 29 q1193 (Packet.add 1 q1195 (Packet.add 13 q1196 (Packet.add 27 q1197 (Packet.add 14 q1198 (Packet.add 24 q1199 (Packet.add 27 p160 (Packet.add 4 p163 (Packet.add 8 p165 (partial_zero s))))))))))))))))) (Packet.add 10 q1210 (Packet.add 15 p167 (Packet.add 24 p168 (partial_zero s))))) (by decide +kernel)
lemma q1214 : Good s t1214 := Bundle.recover ready fiveMask_ok wiredM9R6S0 25 (by decide) t1214 p115 (by decide +kernel) (by decide +kernel)
lemma q1215 : Good s t1215 := Bundle.recover ready fiveMask_ok wiredM9R24S0 10 (by decide) t1215 q511 (by decide +kernel) (by decide +kernel)
lemma q1216 : Good s t1216 := Bundle.recover ready fiveMask_ok wiredM9R15S1 30 (by decide) t1216 q686 (by decide +kernel) (by decide +kernel)
lemma q1217 : Good s t1217 := shift hs t1217 1099546263553 0xd5d0074e50003001e2a0057d7000e0019b900583a0019001e3400585e00130034f30031a5001a00354d003202001a003808003204001500354c003333001a0035400032ea00010038300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1218 : Good s t1218 := Bundle.recover ready fiveMask_ok wiredM9R15S1 35 (by decide) t1218 q698 (by decide +kernel) (by decide +kernel)
lemma p170 : Good s v170 := Short.verify (d:=stride) hs stream_ok v170 [(0x4d5dcc0805b2fdebc18445e3ab8d72a444b9caec1daea60422d168bfa31cc6a4000000000000000,packedGroup1), (0x400340,packedGroup2), (0x140ba02e04e0190448e0240d1815c700007b5e962dfc056ec97bbd16c0003c00000000000000000,packedGroup3), (0xba53b7cef4e81c0176a800340003000500000000002e005d40e01800000000060028000038054004,group4), (0xac13b156ec432f25b867598aad3414b60549d0e2dc29ce85f5f31e10100af00100629bb22dd06d1b,group5), (0xed7800916006400500002b80000060781eb75c2f46e98492606f5dc762ce89af622a0e3e1b7aeea7,group6), (0xf6f55d34d1c404aaafd7a10009c00f06bc0cdc021b2927b9a3,group7), (0x824070000000160541004c5515400000000000000000,group9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x2fbc082dd9ad40420683a0001c004c7c0000000000,group11), (0xb9af9f24238d1d70b4394a9539b20ec70956c9c89d318f2804ecc0d0000000000000000680010000,group13), (0xa422d6002b06027ae928100b2c09e89531d70237212a5849b129b283d1a8afa20a148a84e9e2bcea,group14), (0x139a4f48eaa309514837b08d4c180f2d5baf110a9ba8925c0874c805000c0140005400001c000000,group15), (0x3c000500006000001e0e80400000f07af6f40a9807d5cee7d9de6fc7408ab87ad6234bdd9b38f17,group16), (0xcd91be061c281981b9434e8972ec68d18a5e6cbccd7d0841ac587a98800030c00000a00000000120,group17), (0x88013b002e0530059380933d2a641c13f035407ec8237af414784693d235231e4615693e207f300c,group18), (0x654036b121f1400880ac004082001e0408ad1c002000a01d8004c180839c0738078b6a050fc01d60,group19), (0x244ad04a605e404003c0b01a0c830044f2c30afb680d879ed2c4b28adf53984aa048dc2901669960,group20)] (Packet.join (Packet.add 11 q1214 (Packet.add 20 q1215 (Packet.add 10 q1213 (Packet.add 20 q1208 (Packet.add 2 q1205 (Packet.add 28 q1201 (Packet.add 29 q1189 (Packet.add 12 q1216 (Packet.add 27 q1217 (Packet.add 13 q1218 (Packet.add 4 q1187 (Packet.add 7 p159 (Packet.add 25 p157 (Packet.add 25 p158 (Packet.add 28 p161 (Packet.add 12 p162 (partial_zero s))))))))))))))))) (Packet.add 15 q1193 (Packet.add 12 p164 (Packet.add 19 p166 (partial_zero s))))) (by decide +kernel)
lemma q1219 : Good s t1219 := Bundle.recover ready fiveMask_ok wiredM9R6S0 30 (by decide) t1219 p114 (by decide +kernel) (by decide +kernel)
lemma q1220 : Good s t1220 := Bundle.recover ready fiveMask_ok wiredM9R12S0 30 (by decide) t1220 q709 (by decide +kernel) (by decide +kernel)
lemma p171 : Good s v171 := Short.verify (d:=stride) hs stream_ok v171 [(0x7707492208504eedc9c8cf525e50540391c998b5550bee0072e59cf0266cae65000000000000000,packedGroup1), (0x1c000c0,packedGroup2), (0x1801001208780b024630101ac011080000cd987317dd5dbb3f3ab78dc0000000000000000000000,packedGroup3), (0x34b746060a40120cc7bb0466000240078000000000220035c018240000030004001c00000002a000,group4), (0xa83775866db33663f5c7b9df4b9c93440be92681e28dc9b0b5a214b454155000686bb376e4002845,group5), (0xac560f15c007800080004e400000e67001abdc2b5e8e9bcacae3db43a20b015fb3da366ce63d2fc8,group6), (0xf56812968a6a71b2227ca9000a3c0504d40b78108c54a934cc,group7), (0x4832018000000100001a0181ab8000000000000000000,group9), (0x2800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x1f84fad925f7ab7600b80c0001c00174c0000000000,group11), (0xf20d52f919a95fca2e5391a3e684b565e29b5653531040b40846c0800000000000000004c0008000,group13), (0x88e0d981a0b2d6f2b5e7e9360c90d2e6ad09acdb6326091c9d409c4642ad7011c74ce98d28c67996,group14), (0x56bcdf20f21968e32d3c9ddd6e2910c5467deefcc4090a0ae5beda00000504000050000014000000,group15), (0x60000600006c00000a070080000162d8dd3b4228adea9037ba4a93d5120365c59c04d22bce15904,group16), (0xb3ed2485598c9931bacd7665d5f8bd0ef1e25c2848b4000c7aa50c6b000021400001a000000000e0,group17), (0x93c108016103f401b6c0ab3cd5b0141e70c0e038252e8589686342e3b58947012dab429294805422,group18), (0xcbc108f18cd2013d810600c0b1801d00c558540060007017c006c153009402ee00d0cb0360302aa0,group19), (0x21cb304c60be41906580a01605815a6738e63a3cc67daf72a0439d5ddb33c86942458a8e2667f020,group20)] (Packet.join (Packet.add 7 q1219 (Packet.add 24 q1220 (Packet.add 14 q1215 (Packet.add 3 q1213 (Packet.add 18 q1208 (Packet.add 11 q1205 (Packet.add 2 q1201 (Packet.add 14 q1189 (Packet.add 27 q1216 (Packet.add 22 q1217 (Packet.add 6 q1218 (Packet.add 13 q1187 (Packet.add 21 p159 (Packet.add 3 p157 (Packet.add 21 p158 (Packet.add 28 p161 (partial_zero s))))))))))))))))) (Packet.add 20 p162 (Packet.add 21 p164 (Packet.add 16 p166 (Packet.add 30 p170 (partial_zero s)))))) (by decide +kernel)
lemma q1221 : Good s t1221 := Bundle.recover ready fiveMask_ok wiredM9R3S0 15 (by decide) t1221 p115 (by decide +kernel) (by decide +kernel)
lemma p172 : Good s v172 := Short.verify (d:=stride) hs stream_ok v172 [(0x3257a1ee0f14867d696f445c426774492868fc08619e39dfe6c6105275abf61de719ca5c0000000,packedGroup1), (0x5001e0,packedGroup2), (0x741bb012056016017d204004c83b1500000c2a023af533c1c026e3aac0005c00000000000000000,packedGroup3), (0x3936fc4a6c100e0e5ba5048800006004c0000000000c005c00d03c00001600300074000030016004,group4), (0x840938c65e8a68549232d4c7d1946f3017ce1ef13756ad8cf4633ab4040b0000b2a0e502a5e05570,group5), (0x741806548004400ba800c680000296a82611bd03ed31a2e503b5275c9a95002b129d3d33f4a07359,group6), (0x39c2c0495d1fb7cf511a73c00c5802049408a00a1bbb004c46,group7), (0x602e0c80000001b074180051df2800000000000000000,group9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x10304c43a2a750534de0183000004000ad40000000000,group11), (0x98d44ecc752773aba3cbf2a530b3a4a724f813cbdd071604031b80300000000000000006c0020000,group13), (0x914c15802082119e87363c5c0ac55ed0a065a14ea5160f5a271e1b1a18816807a6aecf95ef4a4e90,group14), (0xd8a6198ede2f6ed521fa5f1b0d6c66490b673b9a49a26be39de38200001d0180005c000036000000,group15), (0x24000240003800003a06822000010ec147b05989233bf01cebfaeb15de0555bd59b018ee6dc4071,group16), (0x8661e7b37597a8b2b6016d7c744fa7639338f1837e040014a2bdd4a800008f4000002000000002c0,group17), (0x64063010c06440286002526145017dd534625898df8346103a058db068f1e81e76c58f6f6301198,group18), (0x32c16ee709a7403201e9000069800e02510c5000b000d064c001019202da04a6021864028c500880,group19), (0x8db4b02ca0e1015051207822098362a6b4da365a4d6629e8801b5a4742abab2f78ca9b9256a7e980,group20)] (Packet.join (Packet.add 9 q1221 (Packet.add 22 q1219 (Packet.add 13 q1215 (Packet.add 22 q1213 (Packet.add 6 q1208 (Packet.add 4 q1201 (Packet.add 7 q1189 (Packet.add 14 q1216 (Packet.add 16 q1217 (Packet.add 10 q1218 (Packet.add 18 q1187 (Packet.add 4 p159 (Packet.add 5 p157 (Packet.add 4 p158 (Packet.add 26 p161 (Packet.add 23 p162 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 15 q1193 (Packet.add 4 p164 (Packet.add 6 p166 (Packet.add 19 p170 (Packet.add 19 p171 (Packet.add 29 q1194 (Packet.add 23 q1195 (Packet.add 17 q1196 (Packet.add 4 q1197 (Packet.add 28 q1198 (Packet.add 15 q1199 (Packet.add 26 p160 (Packet.add 3 p163 (Packet.add 1 p165 (Packet.add 2 q1210 (Packet.add 19 p167 (partial_zero s))))))))))))))))) (Packet.add 28 p168 (Packet.add 14 p169 (partial_zero s))))) (by decide +kernel)
lemma q1222 : Good s t1222 := Bundle.recover ready fiveMask_ok wiredM9R6S0 35 (by decide) t1222 p113 (by decide +kernel) (by decide +kernel)
lemma q1223 : Good s t1223 := Bundle.recover ready fiveMask_ok wiredM9R12S0 35 (by decide) t1223 q708 (by decide +kernel) (by decide +kernel)
lemma p173 : Good s v173 := Short.verify (d:=stride) hs stream_ok v173 [(0x5848c3e60662478782e22cf087745ade6c218acc9a8cd2746a50f4a742c01f9a000000000000000,packedGroup1), (0x1200300,packedGroup2), (0x540d70180d9c0805c28004096816d6000098cf7115d92ab4d8f525dc40002c00000000000000000,packedGroup3), (0xad5ba32e2d983606b13d03220002e005800000000030005660d82e000006002a00280000340bdc0b,group4), (0x6656a03a35a5012a59b29b32395a999cba0cad4ef45588cd208b70e2640a30018709c965aab0617c,group5), (0xd63808df600480040000a18000037c081828b052c6afcccf3b21710759b070256225d8f0a88e1892,group6), (0x543c68544d9bdc8bbf06a2c007b01d05240b58115e805663cb,group7), (0x8240a80000000401813049a4f5800000000000000000,group9), (0x4800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x581f121207d3087168e008140002e001a450000000000,group11), (0xde7a1b17437e1b6cf29b337233f01c9e2894d4b27e93e63c0d42c050000000000000000180040000,group13), (0xbea42582e4c0642f49d33aa8f2d980bf9bcbb304bdc7e8c7449abdb516c3367a800345f25f8ea956,group14), (0x367aa391ac99d86dedb64dd34e7a86e21037bb86980c164d6e12d40e800702000054000020000000,group15), (0x6800064000280000320b82c000015e4ba3dd23cf4a1b49d694f13db9cf189edd175cdc22eb82d38,group16), (0x9f955a639dd393556ac4dc4e95d1ec9eb8cbca2211f831e90dbe467100007bc00002000000000320,group17), (0x4d812883c9062e0e28c09a4e146409dc251804b72ce8376190ddcbb6b5096cb87060fccbb80cc24f,group18), (0x3f0062d8dd2f005280360240b0000a04291f540050009014e006400b820005260f6e8005e8500140,group19), (0x1d1801400ea40a00780d01e0e82e38746e2414f7425754dcf4cfd7b9e363625152c87d58377b6e0,group20)] (Packet.join (Packet.add 2 q1222 (Packet.add 29 q1223 (Packet.add 3 q1220 (Packet.add 5 q1213 (Packet.add 2 q1208 (Packet.add 10 q1205 (Packet.add 25 q1201 (Packet.add 26 q1189 (Packet.add 18 q1187 (Packet.add 6 p159 (Packet.add 29 p157 (Packet.add 8 p158 (Packet.add 25 p161 (Packet.add 24 p162 (Packet.add 1 q1193 (Packet.add 3 p164 (partial_zero s))))))))))))))))) (Packet.add 16 p166 (Packet.add 28 p171 (partial_zero s)))) (by decide +kernel)
lemma q1224 : Good s t1224 := Bundle.recover ready fiveMask_ok wiredM9R0S0 15 (by decide) t1224 p115 (by decide +kernel) (by decide +kernel)
lemma p174 : Good s v174 := Short.verify (d:=stride) hs stream_ok v174 [(0x1a0063ce04312cbdac6b1f278d4c061a477f6ec093842d0bef7414ba6dd113c12dae1bb28000000,packedGroup1), (0x1400380,packedGroup2), (0x819683206881c05026040125013bb80006e1ea04e3b41fb4982479780000000000000000000000,packedGroup3), (0x8a98b96488481808cd6a00da00022002400000000032007b40a0120000110014004c0000160b7018,group4), (0xb4ee92da0682b8928a70c06af1f1e375c9bb02469658ae011ea2240728154800de1e63bd83c022a2,group5), (0xc0c090dc007800c2980ed800003ab083b14b48a0e4ea93a49a8b8428ae231a77d201eb728728e1a,group6), (0xd4b2ee092baef6e3134d1ac00ea41c06fc0d9417044963d33c,group7), (0xb8200300000000a0681c0416c40c00000000000000000,group9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x50269e57b1972a429320f01e000060020740000000000,group11), (0x8ab1378bba35bcf51511af95a49405a591086c413760c5981ee5c020000000000000000180048000,group13), (0x1f427b806eb4c27606544910613d601b3c51aece18f4c6b7aea1191209faaab1c003a2640d6c108f,group14), (0xaab044bbcba25758c7cf80e082b1152f39a348b5a02b35d2f23dc80c00090700006c000032000000,group15), (0x7400028000100000140181e00001b2871a8a1a560731826f0816181a52d6a5f83e25eb7077cde16,group16), (0xa309b458b8eca1b275ee8b530ba0cba74ab185a73a4bad779e1ab493800031800003200000000140,group17), (0x7bc016819005860292a0a4133e28103042dccc431511a9597988c51f7b90f04a905925548a056426,group18), (0xc5805d006104010c807601c14b000e02ca7ae400e801a021e00600ef036204540450d40310201080,group19), (0x2004e00800c540407960e82e06807ace352764869642325246851831a5afad82d25dc9ebe631f860,group20)] (Packet.join (Packet.add 24 q1224 (Packet.add 7 q1222 (Packet.add 13 q1220 (Packet.add 5 q1213 (Packet.add 19 q1208 (Packet.add 21 q1205 (Packet.add 26 q1201 (Packet.add 7 q1189 (Packet.add 8 q1187 (Packet.add 21 p159 (Packet.add 24 p157 (Packet.add 28 p158 (Packet.add 10 p161 (Packet.add 22 p162 (Packet.add 26 p164 (Packet.add 25 p166 (partial_zero s))))))))))))))))) (Packet.add 5 p171 (Packet.add 12 p173 (Packet.add 18 q1194 (Packet.add 5 q1195 (Packet.add 30 q1196 (Packet.add 23 q1197 (Packet.add 1 q1198 (Packet.add 26 q1199 (Packet.add 8 p160 (Packet.add 24 p163 (Packet.add 2 q1210 (Packet.add 29 p167 (Packet.add 24 p168 (Packet.add 18 p169 (Packet.add 8 p172 (partial_zero s))))))))))))))))) (by decide +kernel)
lemma q1225 : Good s t1225 := Bundle.recover ready fiveMask_ok wiredM9R6S0 40 (by decide) t1225 p112 (by decide +kernel) (by decide +kernel)
lemma q1226 : Good s t1226 := Bundle.recover ready fiveMask_ok wiredM9R12S0 40 (by decide) t1226 q707 (by decide +kernel) (by decide +kernel)
lemma p175 : Good s v175 := Short.verify (d:=stride) hs stream_ok v175 [(0x584806d002941d17004b224830150daf2b990f726f97c69b9f4e966e8a693628000000000000000,packedGroup1), (0xc001a0,packedGroup2), (0xc13200007881a0583a0301aa0039c80002ef310f1b6aabbcd732bcc80003c00000000000000000,packedGroup3), (0xc18f907840e82e0d18d6013600028005400000000004006740581c000007000c007800001c01e41d,group4), (0xc4114e32d38c95bea0c92aad744b4d75728277c22576ee2e019d32cb3c02a00023ef5ce778d02434,group5), (0x51e07d22001800e00001f40000022d80fdf02734cb47c3c4d289ab3e855bc588c3623e02b4ec2b3,group6), (0x4a5da1c49525425d55fb36c00868100516060c1548ad2cd656,group7), (0x6800008000000010580204f455e000000000000000000,group9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x10335cd0696349ae5740280c000060053b70000000000,group11), (0x95c7e21d0d3142902ed57eba63e71c1457a727c14d5fc8ac11f200d00000000000000002c0028000,group13), (0xe3fd4681e2334cb47229e4b977614ccda0498e142112f2a34ba6dcb6a32517322f5f9885f543e5a5,group14), (0xa1278470d2db12216b8960664604b8f48c156661556064c34032300f000c06400074000032000000,group15), (0x74000340005c00002a0d03000001438c7a6f48581a4f0cd07beaf61db38e3d57c53aacd614f3df9,group16), (0x9e7c785c1a74f923b0b5e501d97a0f283da4b89b3aab18bcddf02b7d00002c000003600000000180,group17), (0x554077034006460363808f1040940bafb21987ac071ec20c6333fbc3299a89dc0977454e01ae5a8e,group18), (0x5341a9644b64c041025a0700fe001b05c35354000800604080004027805903f000aac50381401260,group19), (0xb0a9b054c01c80b01820381e008098871e651cd5b93a3cdeb77e1ca73683f5d9b9594576d00452a0,group20)] (Packet.join (Packet.add 14 q1225 (Packet.add 17 q1226 (Packet.add 25 q1223 (Packet.add 23 q1220 (Packet.add 30 q1215 (Packet.add 12 q1213 (Packet.add 10 q1208 (Packet.add 24 q1205 (Packet.add 30 q1201 (Packet.add 9 q1189 (Packet.add 18 q1216 (Packet.add 25 q1217 (Packet.add 4 q1218 (Packet.add 27 q1187 (Packet.add 27 p159 (Packet.add 4 p157 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 29 p158 (Packet.add 16 p161 (Packet.add 2 p162 (Packet.add 3 q1193 (Packet.add 21 p164 (Packet.add 16 p166 (Packet.add 3 p170 (Packet.add 25 p171 (Packet.add 16 p173 (Packet.add 19 q1194 (Packet.add 11 q1195 (Packet.add 24 q1196 (Packet.add 28 q1197 (Packet.add 4 q1198 (Packet.add 5 q1199 (Packet.add 16 p160 (partial_zero s))))))))))))))))) (Packet.add 12 p163 (Packet.add 27 p165 (partial_zero s))))) (by decide +kernel)
lemma q1227 : Good s t1227 := Bundle.recover ready fiveMask_ok wiredM9R3S0 20 (by decide) t1227 p114 (by decide +kernel) (by decide +kernel)
lemma p176 : Good s v176 := Short.verify (d:=stride) hs stream_ok v176 [(0x5c45abc60a496ab4152bd692aabd515eeba4a366cb4a364d65f22374342a62423706a3340000000,packedGroup1), (0x1000380,packedGroup2), (0x6015401c00b80504ae406c199802188000b204c339e0361cab6d1b4e80001c00000000000000000,packedGroup3), (0xa08b5e993e08120b957d06ea0002c0010000000000180062c028380000130002001400001c0b2801,group4), (0xca9c40599703a21515c3414848420f9503644984dab27491207555c1f81d1801113ada8b9ec009aa,group5), (0x9e38087300064006ec00cc80000379f038caeaa15cfa08e6cfc13dc946211b5d9c2623f5cdae78f4,group6), (0xee4f7a06a0b5e1a701fe56c0086411020c0f2409a76e4c9e62,group7), (0xf01e01800000005014030469224800000000000000000,group9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xe805412418d8324c1d409814000340077990000000000,group11), (0xa77170e44b8a50a06aaddd9f1cb8c7833569aae8537676680cb880b0000000000000000280098000,group13), (0x3eee5583708ae3a11d8a3d0fd99a4375481e60850855b48ada2fa7a589c981dd0bf4e6276c5cb969,group14), (0x2878611e34f0d50858ea1a3811a126bd22893b8893491512c0888c0b80030380003c00001c000000,group15), (0x3c0002c0007400001a0b00c000005ce3165bc292469b47059edbb5c55c63ee5d315f273485bef6e,group16), (0xe3af9274169f0f4c8d2d3940fa5c9b482f654c3ecc9ac66e2fb81bdb000049000003c00000000060,group17), (0xb419982c003b00898e061c414241a3ddc8e21e301f630e3188ede78c87666660a3ec9518163d4b3,group18), (0xe40d819d336c16101c40240b2801302b3e004001000a016c005000e816106f001002400c0506f80,group19), (0xac23e03620c041a02640e02208802621f719662de85f8775bdd9a729acb8bf47ea56499f840a95a0,group20)] (Packet.join (Packet.add 12 q1227 (Packet.add 19 q1225 (Packet.add 4 q1223 (Packet.add 10 q1220 (Packet.add 23 q1215 (Packet.add 4 q1213 (Packet.add 6 q1208 (Packet.add 1 q1205 (Packet.add 1 q1201 (Packet.add 27 q1189 (Packet.add 20 q1216 (Packet.add 14 q1217 (Packet.add 1 q1218 (Packet.add 4 q1187 (Packet.add 30 p159 (Packet.add 1 p157 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 15 p158 (Packet.add 4 p161 (Packet.add 16 p162 (Packet.add 10 q1193 (Packet.add 13 p164 (Packet.add 4 p166 (Packet.add 24 p170 (Packet.add 14 p171 (Packet.add 4 p173 (Packet.add 26 q1194 (Packet.add 3 q1195 (Packet.add 26 q1196 (Packet.add 5 q1197 (Packet.add 8 q1199 (Packet.add 24 p160 (Packet.add 1 p163 (partial_zero s))))))))))))))))) (Packet.add 7 p165 (Packet.add 23 p175 (Packet.add 8 q1210 (Packet.add 30 p167 (Packet.add 29 p168 (Packet.add 13 p169 (Packet.add 14 p172 (Packet.add 15 p174 (partial_zero s))))))))))) (by decide +kernel)
lemma q1228 : Good s t1228 := Bundle.recover ready fiveMask_ok wiredM9R6S0 45 (by decide) t1228 p111 (by decide +kernel) (by decide +kernel)
lemma q1229 : Good s t1229 := shift hs t1229 1099514773504 0x12a80074e5000200261b0057e4001c0014fc0057d700040015a10057fa001b0015d800583a001600164100585e000d002b3e00349f001500202500323f000a0030a00031ac000a0023280031920015002a580031a600180030ac0031db00050030ab0031f9000200277100329000130023df0031f400090023f800320200180024d600320400110027e80032a9001400245f00321e00020024a9003248000c00281300333300060024c90032ea000b0028c80033b6000b00466c0016ab000700415a0016fc00180044c5001a5b001b00423f0015e20013004539001a8900140038e400139a00180038d70013970011003c990017b8000e00391d0013d1000b003d250017f6000b003c850017f4001c0039200013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p177 : Good s v177 := Short.verify (d:=stride) hs stream_ok v177 [(0x2ed8692403c8c160e08bdd1773d19a4b2b47984e8a249847805390e4cb4708ba000000000000000,packedGroup1), (0x700180,packedGroup2), (0x7805c00a03981503b640201ed83c3c0000819a7623b53aee53a8a7a6c0002400000000000000000,packedGroup3), (0xbdacdb7771c0200810b607ac0003200240000000003a002e40b00800001a000c002800000c080019,group4), (0x54fa073a226f4ed3e413b53cef43c8358dddad183b46bca7d62385b70c083800067048b254703e08,group5), (0xa10007388001000c80008a00000060c02482892973fb67636d81c895f1a42711d504b8b611e032b5,group6), (0x8cfb0ad79e73553663567e4001dc0001b40694106bdccdf450,group7), (0xa830080000000070540402757db800000000000000000,group9), (0x7800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x600c582b9ab4e353a6004006000100017ae0000000000,group11), (0xa2f807eacef1a8091fabf1f04a6eb2f0413c0e65abaac33c035140800000000000000003c0010000,group13), (0x1057ba814d1d2b7544099a56a2c77a5f8dcec49563354dcbd13b6eac5dc73ef011e3068f03784f0c,group14), (0x799768f0a3897c736c20f55352024363e9391dca37b6af4db4396c04800506400014000002000000,group15), (0x540002800064000022040220000019fb86223d98d6dd0bcaee638279b81a6f9e7a358418e08bea8,group16), (0x5548983935265a75a992ab54a3140cabd8ae73c622d021069ddcaa348000100000034000000001a0,group17), (0x3e80600344045e0ddac03b63020c1c63f489e6d383a7143225caad52e0531cbaa46f39b292fda946,group18), (0x5ec0192a27a840c2003d01808e8019077c10980060019076e000c0fd02f500e00aef1805052000c0,group19), (0x8364033404240001b4028200c800ce3d02a61d0689cf9f66aaeaf9689b2838774e69a22098ce6c0,group20)] (Packet.join (Packet.add 7 q1228 (Packet.add 24 q1229 (Packet.add 23 q1226 (Packet.add 3 q1223 (Packet.add 4 q1220 (Packet.add 3 q1215 (Packet.add 30 q1213 (Packet.add 7 q1208 (Packet.add 5 q1205 (Packet.add 19 q1201 (Packet.add 15 q1189 (Packet.add 8 q1216 (Packet.add 18 q1217 (Packet.add 19 q1218 (Packet.add 12 q1187 (Packet.add 2 p159 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 20 p157 (Packet.add 10 p158 (Packet.add 30 p161 (Packet.add 10 p162 (Packet.add 7 q1193 (Packet.add 3 p164 (Packet.add 19 p166 (Packet.add 22 p170 (Packet.add 15 p171 (Packet.add 16 p173 (Packet.add 15 q1194 (Packet.add 8 q1195 (Packet.add 16 q1196 (Packet.add 9 q1197 (Packet.add 24 q1198 (Packet.add 20 q1199 (partial_zero s))))))))))))))))) (Packet.add 22 p160 (Packet.add 13 p163 (Packet.add 8 p175 (Packet.add 30 q1210 (Packet.add 1 p167 (Packet.add 13 p168 (Packet.add 19 p169 (Packet.add 22 p172 (partial_zero s))))))))))) (by decide +kernel)
def cells21 : List ℕ := [rawCell1344, rawCell1345, rawCell1346, rawCell1347, rawCell1348, rawCell1349, rawCell1350, rawCell1351, rawCell1352, rawCell1353, rawCell1354, rawCell1355, rawCell1356, rawCell1357, rawCell1358, rawCell1359, rawCell1360, rawCell1361, rawCell1362, rawCell1363, rawCell1364, rawCell1365, rawCell1366, rawCell1367, rawCell1368, rawCell1369, rawCell1370, rawCell1371, rawCell1372, rawCell1373, rawCell1374, rawCell1375, rawCell1376, rawCell1377, rawCell1378, rawCell1379, rawCell1380, rawCell1381, rawCell1382, rawCell1383, rawCell1384, rawCell1385, rawCell1386, rawCell1387, rawCell1388, rawCell1389, rawCell1390, rawCell1391, rawCell1392, rawCell1393, rawCell1394, rawCell1395, rawCell1396, rawCell1397, rawCell1398, rawCell1399, rawCell1400, rawCell1401, rawCell1402, rawCell1403, rawCell1404, rawCell1405, rawCell1406, rawCell1407]
def group21 : Short.Bucket s stream stride := ⟨cells21,by decide +kernel,directPush (x:=rawCell1344) (by decide +kernel) q1187 (directPush (x:=rawCell1345) (by decide +kernel) p157 (directPush (x:=rawCell1346) (by decide +kernel) q1188 (directPush (x:=rawCell1347) (by decide +kernel) q1189 (directPush (x:=rawCell1348) (by decide +kernel) p158 (directPush (x:=rawCell1349) (by decide +kernel) q1190 (directPush (x:=rawCell1350) (by decide +kernel) p159 (directPush (x:=rawCell1351) (by decide +kernel) q1191 (directPush (x:=rawCell1352) (by decide +kernel) q1192 (directPush (x:=rawCell1353) (by decide +kernel) q1193 (directPush (x:=rawCell1354) (by decide +kernel) q1194 (directPush (x:=rawCell1355) (by decide +kernel) q1195 (directPush (x:=rawCell1356) (by decide +kernel) q1196 (directPush (x:=rawCell1357) (by decide +kernel) q1197 (directPush (x:=rawCell1358) (by decide +kernel) q1198 (directPush (x:=rawCell1359) (by decide +kernel) q1199 (directPush (x:=rawCell1360) (by decide +kernel) p160 (directPush (x:=rawCell1361) (by decide +kernel) q1200 (directPush (x:=rawCell1362) (by decide +kernel) q1201 (directPush (x:=rawCell1363) (by decide +kernel) p161 (directPush (x:=rawCell1364) (by decide +kernel) q1202 (directPush (x:=rawCell1365) (by decide +kernel) p162 (directPush (x:=rawCell1366) (by decide +kernel) q1203 (directPush (x:=rawCell1367) (by decide +kernel) p163 (directPush (x:=rawCell1368) (by decide +kernel) q1204 (directPush (x:=rawCell1369) (by decide +kernel) q1205 (directPush (x:=rawCell1370) (by decide +kernel) p164 (directPush (x:=rawCell1371) (by decide +kernel) q1206 (directPush (x:=rawCell1372) (by decide +kernel) p165 (directPush (x:=rawCell1373) (by decide +kernel) q1207 (directPush (x:=rawCell1374) (by decide +kernel) q1208 (directPush (x:=rawCell1375) (by decide +kernel) p166 (directPush (x:=rawCell1376) (by decide +kernel) q1209 (directPush (x:=rawCell1377) (by decide +kernel) q1210 (directPush (x:=rawCell1378) (by decide +kernel) p167 (directPush (x:=rawCell1379) (by decide +kernel) q1211 (directPush (x:=rawCell1380) (by decide +kernel) p168 (directPush (x:=rawCell1381) (by decide +kernel) q1212 (directPush (x:=rawCell1382) (by decide +kernel) q1213 (directPush (x:=rawCell1383) (by decide +kernel) p169 (directPush (x:=rawCell1384) (by decide +kernel) q1214 (directPush (x:=rawCell1385) (by decide +kernel) q1215 (directPush (x:=rawCell1386) (by decide +kernel) q1216 (directPush (x:=rawCell1387) (by decide +kernel) q1217 (directPush (x:=rawCell1388) (by decide +kernel) q1218 (directPush (x:=rawCell1389) (by decide +kernel) p170 (directPush (x:=rawCell1390) (by decide +kernel) q1219 (directPush (x:=rawCell1391) (by decide +kernel) q1220 (directPush (x:=rawCell1392) (by decide +kernel) p171 (directPush (x:=rawCell1393) (by decide +kernel) q1221 (directPush (x:=rawCell1394) (by decide +kernel) p172 (directPush (x:=rawCell1395) (by decide +kernel) q1222 (directPush (x:=rawCell1396) (by decide +kernel) q1223 (directPush (x:=rawCell1397) (by decide +kernel) p173 (directPush (x:=rawCell1398) (by decide +kernel) q1224 (directPush (x:=rawCell1399) (by decide +kernel) p174 (directPush (x:=rawCell1400) (by decide +kernel) q1225 (directPush (x:=rawCell1401) (by decide +kernel) q1226 (directPush (x:=rawCell1402) (by decide +kernel) p175 (directPush (x:=rawCell1403) (by decide +kernel) q1227 (directPush (x:=rawCell1404) (by decide +kernel) p176 (directPush (x:=rawCell1405) (by decide +kernel) q1228 (directPush (x:=rawCell1406) (by decide +kernel) q1229 (directPush (x:=rawCell1407) (by decide +kernel) p177 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1230 : Good s t1230 := Bundle.recover ready fiveMask_ok wiredM9R3S0 25 (by decide) t1230 p113 (by decide +kernel) (by decide +kernel)
lemma q1231 : Good s t1231 := shift hs t1231 69206016 0x18f50074e50003001dfb0057d7000e001e8500583a0019001e3a00585e0013002f4e0031a5001a002d30003202001a002d650032040015002fc6003333001a002d8e0032ea0001002f950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p178 : Good s v178 := Short.verify (d:=stride) hs stream_ok v178 [(0x405c417c010159f7bbcbd4877c724845d580baa131bacc1cd7ae64515c6d48ed3280b6840000000,packedGroup1), (0x300200,packedGroup2), (0x401a082c04ec03003a70041c7001be80009e769c3dd4dea09b805c3b00002400000000000000000,packedGroup3), (0xbd0faebaec300a0a660d01cc00010001c0000000003c004ee0683c0000170032001400001c00601a,group4), (0x5778bee88cb650325f4eaf532a3e6abe1eba791542ae00992180a429841b80010644c74e6e304f71,group5), (0x45ec0189c0000009200032400000a148222eaded383c2256d4b4060bdb1eb70442d5513e217ba68f,group6), (0x3b8de685eacdab60f28bac800ae011066005100d1ea523473c,group7), (0xc81804000000015054030226e8bc00000000000000000,group9), (0x8000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x3393b62f1201cd6580b032000100005590000000000,group11), (0x555c0bb56778d404cfd57cd82577497c01964732d1f461dc112c8040000000000000000540090000,group13), (0xc2bdd00b68ab5b2e014cd2a5963adabc6ef605a319aaea5f89db6566cf39f5908b183c3a1b46586,group14), (0xb8eabc3a51c49f31f6007ea9a1013135d594cce51bfa57e6ca9c960a001207000048000020000000,group15), (0x68000140007000003002030000010cbdc3111fcc697e85e47731c1b8dd0575cfb91ac20e60c5f44,group16), (0x2e85441e9a172d3a94c9d58a51c806d5cc5739e3154810c15eea751a000008000001a000000002c0,group17), (0x83403001a2062e0ead609db081440e9dda4cf17941f3821b12e157a930398a7c52779c59697e94a3,group18), (0x73003444045000f6009601006280190265aca4005000c06d40078148813c06e8049b1b0042904c60,group19), (0x80122019a02180004e60203c04800675c81530e8b04f7cfb25d377cb06c941e3ba714d1104c07160,group20), (0x78268010009810a02c1730179492202ac1b079a0c9c0d04480b80a07cc0c90746c5b8000405d014b,group21)] (Packet.add 12 q1230 (Packet.add 8 q1231 (partial_zero s))) (by decide +kernel)
lemma q1232 : Good s t1232 := Bundle.recover ready fiveMask_ok wiredM9R0S0 20 (by decide) t1232 p114 (by decide +kernel) (by decide +kernel)
lemma p179 : Good s v179 := Short.verify (d:=stride) hs stream_ok v179 [(0x38a3cda80d0881a32ecc3a99218a70c28c7b89dc239d5cc923f6114b8de022d5818a328bc000000,packedGroup1), (0x300300,packedGroup2), (0x401a68360c600506a690181d10397b0000cb7d471f2330aa5aaa78dd00006800000000000000000,packedGroup3), (0x399de48b269022098c1302b200012000800000000030002b80b0020000010020005c0000160a601b,group4), (0x119705f4a491473b469d240a74cafc0697de08a369fd4bba66cc2eb6bc14b001462c902eefe02762,group5), (0x6caa04f88003000ba56084c00000cdd83221a68bd278a247204fb56db113e6fd3e530d101869dfb9,group6), (0x7c7097fba11e3900d2f41dc006081001d408d4167d33defbca,group7), (0x80600000000010020000002bbe000000000000000000,group9), (0xc800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xf00a5e082710f7ca2b20b02a00000002c2f0000000000,group11), (0x800d8000,group13), (0x7000000000000000000000000000001a800000000000000000000000000000000000000000000000,group18), (0xf280f2d40b9f404d82280680fd8016043827ac00b801e0520002810c8270059e0bad0b0500003000,group19), (0x1614b000000780007a20d808030000000000000000000000000000000000000000000000000d8000,group20), (0x4001e038013010007000000000180090202000819000202800004413ebcfe9200000000a8011,group21)] (Packet.add 11 q1232 (Packet.add 20 q1230 (Packet.add 27 q1231 (Packet.add 4 p178 (partial_zero s))))) (by decide +kernel)
lemma q1233 : Good s t1233 := Bundle.recover ready fiveMask_ok wiredM9R0S0 25 (by decide) t1233 p113 (by decide +kernel) (by decide +kernel)
lemma q1234 : Good s t1234 := shift hs t1234 1099514774528 0x15a10074e500030023df0057d7000e00245f00583a00190024a900585e001300415a0031a5001a0038e4003202001a0038d70032040015003c85003333001a0039200032ea0001003cec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p180 : Good s v180 := Short.verify (d:=stride) hs stream_ok v180 [(0x5db4851805cf1ea839b4b1d4eb17b616b68a70d6238536b6bc66f4eec708c5858ee40d2d0000000,packedGroup1), (0x800020,packedGroup2), (0x411581800ec060135302004502a1c0000b6c2d9c6011765c2ac036680003c00000000000000000,packedGroup3), (0x1238f215a3a00604f69d058a0003400680000000000a006600c834000003000a00100000260cc402,group4), (0xaeb7c1eecfea84f7a08187bc9cd52ada3561f18765ec22ddfb5a7bcf3017700145445ec84aa02739,group5), (0xdd802f50000c00ec20031c0000126b809612f6f0f5813ad2b5b5fa84775bf8f6712aed89e44f45d,group6), (0xb1e4194997ac461d649900800ea81c011001e812d36f5da7a5,group7), (0xd02a0c0000000020081303acc41800000000000000000,group9), (0xf000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xb01a22561423ca39d300781a0002e005e4e0000000000,group11), (0x300088000,group13), (0x980000000000000000000000000000dac00000000000000000000000000000000000000000000000,group18), (0x6b403be9d3f0811d01090780db000d07333f3c00c000806540038168826b00e00030c304c0002400,group19), (0x4a75a0000007800027a008100d000000000000000000000000000000000000000000000000060000,group20), (0x341700300a001400400c000000000d140204ea00401b003a05800003c037c3a5f3c0000000d8008,group21)] (Packet.add 3 q1233 (Packet.add 28 q1234 (Packet.add 8 q1231 (Packet.add 22 p178 (Packet.add 15 p179 (partial_zero s)))))) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
