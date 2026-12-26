module
public import FirstSliceBulk019M00007
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell1139 : ℕ := by
  run_tac
    let w := short (thin 28 0x24995104f2952625e2604a94ce96487e55630ca52f0a0f1ee4303b28347fd0d0ca2077ca28afb65085810b3fc94d11c41a8a0d623f75bc9d6af4d7692304d4d3cda989035b94fd6634ad51265a28b9341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1004 : ℕ := Short.expand stream stride rawCell1139
def rawCell1140 : ℕ := by
  run_tac
    let w := short (thin 40 0x42d96104f2a92625c2604b74ce9550fe51d0fca933c15d280407186549aa8a4b9b15210e430e86535bbcacb9e9425e143c3dc83c7650b0ffa10194406f94535f6cac0b02087f929a238875141a30a1b4315e68d1fbaca4eb5b86cb49913d76178d08609a1279b4b12068329fa8c695a5a4cb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1005 : ℕ := Short.expand stream stride rawCell1140
def rawCell1141 : ℕ := by
  run_tac
    let w := short (thin 10 0x1262518f720e7ca2b2fb654c3f1ad0d4b5a1ba6aa240d6a53f508d2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1006 : ℕ := Short.expand stream stride rawCell1141
def rawCell1142 : ℕ := by
  run_tac
    let w := short (thin 35 0x4932891725e413ca44989769812d933a56c3f95543f294cf052a30caa8872186ef28ae7a509785098f72091d94303fe8446510a3e51427db2982c0819fe4a588e20b45068e1f8d60365adc89eb30bc6a8352d606e9a8a6bb4e1826969e6d2c481ae4a7ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1007 : ℕ := Short.expand stream stride rawCell1142
def rawCell1143 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 778)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1008 : ℕ := Short.expand stream stride rawCell1143
def rawCell1144 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 779)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1009 : ℕ := Short.expand stream stride rawCell1144
def rawCell1145 : ℕ := by
  run_tac
    let w := short (thin 10 0x209e51af0a0e1d94323fe84c41dad29c35a52a6aa9aed68609a0a79b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1010 : ℕ := Short.expand stream stride rawCell1145
def rawCell1146 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 781)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1011 : ℕ := Short.expand stream stride rawCell1146
def rawCell1147 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1012 : ℕ := Short.expand stream stride rawCell1147
def rawCell1148 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1013 : ℕ := Short.expand stream stride rawCell1148
def rawCell1149 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1014 : ℕ := Short.expand stream stride rawCell1149
def rawCell1150 : ℕ := by
  run_tac
    let w := short (thin 10 0x125651b6e94e76c2b21ec84c2bdad48eeba0bf6aa250d68405a0a3d341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1015 : ℕ := Short.expand stream stride rawCell1150
def rawCell1151 : ℕ := by
  run_tac
    let w := short (thin 10 0x9ce5196114e7c12b2ed854e4635d4846ba91dd6a2c6d684a1a0880b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1016 : ℕ := Short.expand stream stride rawCell1151
def rawCell1152 : ℕ := by
  run_tac
    let w := short (thin 10 0x15c651b9914e13b432f8254c2f9ad06a35a908d6a898d6858da0894341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1017 : ℕ := Short.expand stream stride rawCell1152
def rawCell1153 : ℕ := by
  run_tac
    let w := short (thin 28 0x12d95044b2948065e2b8ca92739647c65546a4a537794f2912b0e64534b08ad3851476f628a5f25084ed0b3e094d76c29a100d602f9abc8c6af0d4693211ace4775986135b8f5d671bdad1131a28b1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1018 : ℕ := Short.expand stream stride rawCell1153
def rawCell1154 : ℕ := by
  run_tac
    let w := short (thin 40 0x23f96044b2a88065c2b8cb72739553ca51cf8ca936d15d1d9286352549a2ca494615277d2b0e1e5345710cbfd1426ef2bc52253dcc8ab16115070a286dec534be4ac09da087c129aed8574201a308434392bd4c17cd4a4635ba0f34910e6b61eed0a4235148eeab0c26831eba8e37b55a26341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1019 : ℕ := Short.expand stream stride rawCell1154
def rawCell1155 : ℕ := by
  run_tac
    let w := short (thin 10 0x77e5193594e2f92b2dfe54c5adad37beba8c8d6b1ebaea37b5084f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1020 : ℕ := Short.expand stream stride rawCell1155
def rawCell1156 : ℕ := by
  run_tac
    let w := short (thin 10 0x8065194894e6f62b25f254c225ad46a6ba6f7d6a184d6a3d750c6f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1021 : ℕ := Short.expand stream stride rawCell1156
def rawCell1157 : ℕ := by
  run_tac
    let w := short (thin 40 0x1b39603212a8fba5c100cb71df95496851e6925933b95d194286c425486a4a49329526912b013c835c3cacbd31427432bce0053ca44ab1359500ed406e145360dcac37b1482f929adfe574105a34596a38d7d4c112d485adab85f349918d7615ed09bdf514646ab0b5683207a8c379a5861341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1022 : ℕ := Short.expand stream stride rawCell1157
def rawCell1158 : ℕ := by
  run_tac
    let w := short (thin 10 0xfba51b8014e70a2b306e54d10dad45aeba956d6a16ad6a40f5086f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1023 : ℕ := Short.expand stream stride rawCell1158
def rawCell1159 : ℕ := by
  run_tac
    let w := short (thin 35 0x1df28915a5e0c84a43ee9764032d877e56a5a1559a4954cee529884aab4895870f28af4c509d0ca9b801492912b04d65443b50a385142837298dec518be4a5b7f94b04168e886d602f9adc8c6b30af6a916bae255b58c6a6ae6f7d57191aac2d5ae481ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1024 : ℕ := Short.expand stream stride rawCell1159
def rawCell1160 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 796)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1025 : ℕ := Short.expand stream stride rawCell1160
def rawCell1161 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 797)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1026 : ℕ := Short.expand stream stride rawCell1161
def rawCell1162 : ℕ := by
  run_tac
    let w := short (thin 10 0x84e51b9e94e2c22b2dba54e35f5d489eba0bc6ab211aea4775085fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1027 : ℕ := Short.expand stream stride rawCell1162
def rawCell1163 : ℕ := by
  run_tac
    let w := short (thin 10 0x89651b7794e7322b258454e2cb5d06cb5a913d6a1a8d6a42350c8eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1028 : ℕ := Short.expand stream stride rawCell1163
def rawCell1164 : ℕ := by
  run_tac
    let w := short (thin 28 0xf99508b92946425e112ca92139654112d4650a508720f7432b0dde535cf4ad38014729128a4d6509cc8ab16114d6dd29a70ad622cb5bc6beaf0d9693227acc2f1a9c6a6bb6f7d67191ad0351a2c846a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1029 : ℕ := Short.expand stream stride rawCell1164
def rawCell1165 : ℕ := by
  run_tac
    let w := short (thin 40 0x1f09608b92a86425c112cb721395492251e822592fa95d678286328548764a493015209a430d22535df4acc0594210e43ce8653dbbcab39e9507002865225349acac3991482c229adba574e15a304d3430c068d165aca35f5b88434992bd76160d0a44f5105e34b8d4d42defa8e3235586a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1030 : ℕ := Short.expand stream stride rawCell1165
def rawCell1166 : ℕ := by
  run_tac
    let w := short (thin 10 0x64251ba194e2912b24d654c2a5ad47eeba93ad6b1a9ae9bdf50c646a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1031 : ℕ := Short.expand stream stride rawCell1166
def rawCell1167 : ℕ := by
  run_tac
    let w := short (thin 35 0x1f32891265e22e4a419097644b2d884e56a48955a08954bea528650aa84d21877d28b01650843909ba19496ef2b0e7a545c00aa14894226b298e64518b08a5b6e94b38568e152d60421adc95eb30b06a91fbae24eb5886cb4e913d56178d2e3535e37bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1032 : ℕ := Short.expand stream stride rawCell1167
def rawCell1168 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 804)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1033 : ℕ := Short.expand stream stride rawCell1168
def rawCell1169 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 805)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1034 : ℕ := Short.expand stream stride rawCell1169
def rawCell1170 : ℕ := by
  run_tac
    let w := short (thin 10 0x11725188720e6ef2b2e7a54c329ad0a1b5a15e6aa1b2d6a44f5085e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1035 : ℕ := Short.expand stream stride rawCell1170
def rawCell1171 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 807)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1036 : ℕ := Short.expand stream stride rawCell1171
def rawCell1172 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 808)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1037 : ℕ := Short.expand stream stride rawCell1172
def rawCell1173 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 809)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1038 : ℕ := Short.expand stream stride rawCell1173
def rawCell1174 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 810)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1039 : ℕ := Short.expand stream stride rawCell1174
def rawCell1175 : ℕ := by
  run_tac
    let w := short (thin 10 0x145251c0594e7fa2b228884c4b1ad495eba0b06aa21cd683dda0a43341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1040 : ℕ := Short.expand stream stride rawCell1175
def rawCell1176 : ℕ := by
  run_tac
    let w := short (thin 10 0x164e51bbe94e15c432ff454c241ad08435a92bd6a83cd68439a087bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1041 : ℕ := Short.expand stream stride rawCell1176
def rawCell1177 : ℕ := by
  run_tac
    let w := short (thin 28 0x2a395089329515a5e2c9ca95149649205559dca504d20f6912b0efa53602cad04f20770f28af4c5085710b3fd14d14441ab80d60241ab89634f108693257acc2c1a985f35b918d6615ed51079a2887341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1042 : ℕ := Short.expand stream stride rawCell1177
def rawCell1178 : ℕ := by
  run_tac
    let w := short (thin 40 0x4c59608932a915a5c2c9cb75149541fc81d240a908da1d5f5286cee549b68a4b9c95209f4304768349550c93720209a43cd2253ddf4ab40595009e406e1e535e98ac0ae2087fa29a288875701a304034309468c120d484b1aba403491a16b69bed0a4af5105834b0be683231a8c2bda5a0f341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1043 : ℕ := Short.expand stream stride rawCell1178
def rawCell1179 : ℕ := by
  run_tac
    let w := short (thin 10 0x115a51b4894e70f2b2f4c54d069ad4596ba8d7d6a17cd6a46350857b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1044 : ℕ := Short.expand stream stride rawCell1179
def rawCell1180 : ℕ := by
  run_tac
    let w := short (thin 35 0x54728a4125e224ca4456976b272d94525687f2154902942368299dcaa84fa1825540a4dc80826909b4894977d2b10165442790a3879427a62982b8819fe8a58a220b5c068e834d61201ad8d0b534df6a9165ae235f5888434e92bd56160d2c2f9ae48c6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1045 : ℕ := Short.expand stream stride rawCell1180
def rawCell1181 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 817)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1046 : ℕ := Short.expand stream stride rawCell1181
def rawCell1182 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 818)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1047 : ℕ := Short.expand stream stride rawCell1182
def rawCell1183 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1048 : ℕ := Short.expand stream stride rawCell1183
def rawCell1184 : ℕ := by
  run_tac
    let w := short (thin 10 0x11265184d20e77d2b301654c105ad04d35a0c06aa210d6a4af50858341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1049 : ℕ := Short.expand stream stride rawCell1184
def rawCell1185 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 821)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1050 : ℕ := Short.expand stream stride rawCell1185
def rawCell1186 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 822)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1051 : ℕ := Short.expand stream stride rawCell1186
def rawCell1187 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 823)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1052 : ℕ := Short.expand stream stride rawCell1187
def rawCell1188 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1053 : ℕ := Short.expand stream stride rawCell1188
def rawCell1189 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1054 : ℕ := Short.expand stream stride rawCell1189
def rawCell1190 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1055 : ℕ := Short.expand stream stride rawCell1190
def rawCell1191 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1056 : ℕ := Short.expand stream stride rawCell1191
def rawCell1192 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xb796aaf8e20cc4741abe8cb734a4cd0f67b0000000000000000000000000,5), (0x6a0000000000000000000000000000000000000000000000000000000000000,6), (0x48000000000000000000000000000,11), (0x65c3001d6338ba3bd0ec9bdc5269b9a322732044643061880e2f0080000000000000000000000000,13), (0x653cc30008eedefa98c6e0b483150006b97e1b74b8234aa24525592160cd7aef243d10035c54ef00,14), (0x4ad77a3afa5051837b8d2a8dcae32d99642ac24bedef9a2d3542a0c000c0100005c000004000000,15), (0xc00008000480000100902a00001cf4f4992755045ee0b9b5bec5d19e212021d3cf606d6a858399,16), (0x1adb1656b22cdaf0b8c2220a9748e671b51cbca592ac49231941ef083c006dc000028000000003a0,17), (0x43dd1f42d6e4026d3bb7ef150ac85466a0a666252d1c3a1ec6,18)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v135 : ℕ := Short.expand stream stride rawCell1192
def rawCell1193 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 849)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1057 : ℕ := Short.expand stream stride rawCell1193
def rawCell1194 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 459)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1058 : ℕ := Short.expand stream stride rawCell1194
def rawCell1195 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 464)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1059 : ℕ := Short.expand stream stride rawCell1195
def rawCell1196 : ℕ := by
  run_tac
    let w := short (thin 10 0x86651be514e76f2b263254e2d75d09035a94fd6a27cd6a59350caa6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1060 : ℕ := Short.expand stream stride rawCell1196
def rawCell1197 : ℕ := by
  run_tac
    let w := short (thin 10 0x133a518ffa0e7f92b223884e4eb5d0c135a4f36aa2e4d684c5a0a5ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1061 : ℕ := Short.expand stream stride rawCell1197
def rawCell1198 : ℕ := by
  run_tac
    let w := short (thin 28 0xef950321294fba5e100ca91df9653492d5884a53a194f7002b05225349acad076a0770a28b06e509bd8ab17c94d6ff29a082d60225ab8b5b4f8d4d52deface3235985ab5b903d661bcd50309a2c7aea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1062 : ℕ := Short.expand stream stride rawCell1198
def rawCell1199 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x631a2b272c385fc76e480000000000000000000000000,5), (0x6cc0000000000000000000000000000000000000000000000000000000000000,6), (0xa2fccb45bc3efc9b9a954b21821d48d5cd05a9808a4e877411b181d0000000000000000000000000,13), (0x1dc62c808295b6ba20b4c12f6ca7ca7edbde09e67818121668649cebf476e3c1b2190a2f2e483955,14), (0x4d3ad3d68be4c479591beed946deb030cf9a5a8994adda0110b2f600000603400014000034000000,15), (0x640004c0000000001a0080e000006f55b917aad06efde789e9e2038ba223b8e849238f7611419b7,16), (0x3c5af346812130de96b4164cbc358ab584962eb386047dc558b4dec580003f000001400000000180,17), (0xd56b936059ab44f7920246c944909e8d2022448ebacd05a703e849bcef,18)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v136 : ℕ := Short.expand stream stride rawCell1199
def rawCell1200 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1063 : ℕ := Short.expand stream stride rawCell1200
def rawCell1201 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 456)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1064 : ℕ := Short.expand stream stride rawCell1201
def rawCell1202 : ℕ := by
  run_tac
    let w := short (thin 28 0x1129509812948665e2724a924c9647aa554830a50eca0f7ca2b02c0835fe4ad3e794776f28a6325086150b46114d7da29a134d623535bb7beaf4996922e4d4c4c5a989f35b964d672a9ad1255a28c8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1065 : ℕ := Short.expand stream stride rawCell1202
def rawCell1203 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x330fb59e0dd839cec286adee27ef06c18c3b44a5581370000000000000000000000000,5), (0x16a0000000000000000000000000000000000000000000000000000000000000,6), (0x681200000000000000000000000000,11), (0xefb5eb50cde4836bfa182bf2f741565cde56509609a77aa815df8090000000000000000000000000,13), (0x532db5834c495171db1752c2c83ae02e2afc4a84292dd604433b8a1aaef47a9d67bc1d65ef1025e9,14), (0xc01062e2c53114f61dece662b43a0112bbdd725995e99ae21a33b20980080700002800002c000000,15), (0x1c000140002c0000080e0040000062c816ccc55a3b4bd4d35ea20921d745cfbcb2b209f3a2c7852,16), (0x1ba13d9977768d148fd974244879698ddce25b45ae93bde6551a32298000cc800002800000000000,17), (0x19f06a5ba9e0103c720dc97472b3b9cb711b012e3d12c1c4dd478b7fa5b0106e,18)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v137 : ℕ := Short.expand stream stride rawCell1203
def rawCell1204 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1066 : ℕ := Short.expand stream stride rawCell1204
def rawCell1205 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 442)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1067 : ℕ := Short.expand stream stride rawCell1205
def rawCell1206 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x49a02b30b015b06b18464c726d2b6043255704dbe56c631a0000000000000000000000000,5), (0x70400000000000a8000000000000000000000000000000000000000000000000,6), (0x4c68a00000000000000000000000000,11), (0xa4ce298a91d7a082e69645e3e80504e065ee70372bd5984404414060000000000000000000000000,13), (0xc838f302c25ef6db43dba4104b82366435456592991f66b1a15d208b72eced62192f848415402890,14), (0x1e253cd5a6929f1e32936539c0f7c13f698bf1ae0bb3de9975d28403801503c00010000028000000,15), (0x5c00054000340000040a81600000a664016b9b10f84188c88784fda79ccdb309661bd765786d107,16), (0xdf18b725e0dce7850ba1f2925b28d87f4d0cf4f82d22273afa978eaa000087000002000000000280,17), (0x155edbc0987a13c4161081b94d78dc661caf54bb9794bf4f9e4ae462bda477aa6db5,18)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v138 : ℕ := Short.expand stream stride rawCell1206
def rawCell1207 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1068 : ℕ := Short.expand stream stride rawCell1207
def rawCell1208 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 438)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1069 : ℕ := Short.expand stream stride rawCell1208
def rawCell1209 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x110900ddd6579c4a5625be681f709060272e1a6e78259c8eb90000000000000000000000000,5), (0x72400000000000d0000000000000000000000000000000000000000000000000,6), (0xae874200000000000000000000000000,11), (0xeba45c3a7ee8f66bfb9dea4c2c753a234bae71623d83cd381ae800b0000000000000000000000000,13), (0xe267c601c66b79bc2f8d308dca30b8cd9b5240f349c18026550079397092f1d688cb6fed53009000,14), (0x4ce99a8a8d07b9c0a35ca9f27bd7b1c4147b5f5b09858bd7462dac05801d03800000000016000000,15), (0x38000180007800000e0081200001461f7685db9dd2dba9fa114eda05ccf8a504104443432e14940,16), (0xb410a0de28ba18f198b6019f7bad14cb5c6db1ebbc44fd2516859889800025800002000000000240,17), (0xc99da0b5d00d54255381ab0a1a00aa940d2fb62d6ece888f4142e2e5e739782e33df97a,18)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v139 : ℕ := Short.expand stream stride rawCell1209
def rawCell1210 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 840)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1070 : ℕ := Short.expand stream stride rawCell1210
def rawCell1211 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 435)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1071 : ℕ := Short.expand stream stride rawCell1211
def rawCell1212 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x107b085276cef34d756025c9d93e5cd50ed68c6d6a3dcdb86c0000000000000000000000000,5), (0x280000000000040000000000000000000000000000000000000000000000000,6), (0x2f31cac00000000000000000000000000,11), (0xebf571e1a741c1042e9e42a39c991b6c5d1a8301e5bcbd8c067b4040000000000000000000000000,13), (0x1d89630025d667dd2df64923d34b1011e79814a04ca2d182554dbd5adda57e19a8d256c9419dc8ca,14), (0xbace6ceb1b9bdd350709169e84eebc4c896e354e5bd7e6b6fe45240800120740006000002a000000,15), (0x14000400002800001008034000013c7250b9da9ba1e87e371b1947aa357ca48096823f20c79335e,16), (0x1d4182c88d1f868b86293acc9f4224de9c4cbe77dceaf995e4162c86800092000002200000000300,17), (0x45dbe005405428038b824f800a82665d26cac70c6b4b0f3dc0953450459bc971b60a2f7866a,18)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v140 : ℕ := Short.expand stream stride rawCell1212
def rawCell1213 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1072 : ℕ := Short.expand stream stride rawCell1213
def rawCell1214 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 431)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1073 : ℕ := Short.expand stream stride rawCell1214
def rawCell1215 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x92b7e55609a0eab210a46f4af712d61923a6185523a83331d69f4cf0000000000000000000000000,5), (0x66400000000000a80000000000000000000001a5c91262d85c36b4326ee9500d,6), (0x471b1de152f9600000000000000000000000000,11), (0x52e84a0a801b3917e97806df03bd6a68405aa5c6018a05e013e440b0000000000000000000000000,13), (0x3c052c0067d12d96c69a6a65289e490796e9aa3e2db3846b642866c6154c5d91c182a3a2d8f73507,14), (0x75347b2aa6d60b752a1d732cecedd62919a69543a507d75d9a20e20a001b01c0004800001a000000,15), (0x800070000240000160900a0000026c1255854c2af163f115e12233576fb1f684fb1ddb7d702fb4,16), (0xcc47684a150345de5224a85f112f569ae4c464f2cc298c3b2e21f97c8000428000016000000002a0,17), (0x3e1a1031b07560776a0b64af91001b0ce7b431de42adb61b57989451b968842721a52aba8b6cbd4,18)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v141 : ℕ := Short.expand stream stride rawCell1215
def rawCell1216 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1074 : ℕ := Short.expand stream stride rawCell1216
def rawCell1217 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 425)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1075 : ℕ := Short.expand stream stride rawCell1217
def rawCell1218 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xe1eafe98335976e6d1e90470b41ea755e97f70e058c0f1b09bd2fba0000000000000000000000000,5), (0x44a00000000000200000000000000000000031a30a0e1a0eb3d36ba43a1f77b9,6), (0xc9178c0c50cf3200000000000000000000000000,11), (0xd02b7c59cbbeef9ad67e733266e7d722db37b122265020ec0df00040000000000000000000000000,13), (0x89958d827b6ddcbf37391f5d6e0fd805263f12a1039d1c86ca178ad9338dd3e27125be34d51389d9,14), (0x3f1622338b378702aecc68e96a1ef09a20c2d8814414a831da028804801905c0006000003c000000,15), (0x300004c000300000260e0180000181de433efce1a543ae91095b4d6f955b72443a9fd60106100d4,16), (0x9c77272cf22083de62e88df5006251edf023f548332fda3e6df4cfa00000dac00000e00000000320,17), (0x69802e0202013c00c3a0ea33e2a0189f9cd90b201e64461e09e9a8438ca6a9b247bc8f65cb0b6193,18), (0xf8,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v142 : ℕ := Short.expand stream stride rawCell1218
def rawCell1219 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1076 : ℕ := Short.expand stream stride rawCell1219
def rawCell1220 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 420)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1077 : ℕ := Short.expand stream stride rawCell1220
def rawCell1221 : ℕ := by
  run_tac
    let w := short (thin 10 0x26da518fba0e2b043267a84dfd1ad0e135a1f76aaaced689b5a0adbb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1078 : ℕ := Short.expand stream stride rawCell1221
def rawCell1222 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x43b2faae077f831e915d2b6321c6c2ed002ef721c8792c218468f290000000000000000000000000,5), (0x71400000000011080096bab9161e8123598ecabb69f862c735154eb48a9923c9,6), (0xa257147ef436422800000000000000000000000000,11), (0xa7924a604dcb9caa494fca1c43ed07f29c330724030b054c0dbcc070000000000000000000000000,13), (0xbcae8d009cee654d097bf3b052126bd563554cfd3eb9e3e21e1bed0f0efc94a23bcb8cf41a035074,14), (0x54e5b648feb4a9cdc60c7a842adfb564573a25d48362ac25440c280c800f06800064000032000000,15), (0x2000044000400000180902600001b428486588b00879d5d2d10e8048a8db4a9144803659aae34d9,16), (0x7e4ad9a4855ea814adee64734eb4cc6a1729a454b3f00a2dfe12407300007d000002000000000320,17), (0xb5c114835105e00c5480466b46b0116284de3c2a6ea15e4d0f814b76822f7c7a5693139a6e11ec95,18), (0x395544a0,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v143 : ℕ := Short.expand stream stride rawCell1222
def rawCell1223 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 851)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1079 : ℕ := Short.expand stream stride rawCell1223
def rawCell1224 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 256)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1080 : ℕ := Short.expand stream stride rawCell1224
def rawCell1225 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 259)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1081 : ℕ := Short.expand stream stride rawCell1225
def rawCell1226 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 261)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1082 : ℕ := Short.expand stream stride rawCell1226
def rawCell1227 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xe280e00780605f5a0440fb82c8f00000eb47b7299146ebad585ebc0006800000000000000000,3), (0xc0aaf628066800011261078800000001000000000000003a40702600000b002000140000080d2412,4), (0xb52842d53174dc7cb950a8a1b5ce6ef32d5f22eee8f89ecc983a67824c159001ebae537ac4905b5a,5), (0xde80e822000000000000000000000e0100000000000000000000074b682098a6f7a6895cf2cfaf9,6), (0xd74d686148d3f2ccab1d000000380000060020009b61b5815c,7), (0xc8160000000000400c020024800000000000000000000,9), (0x2800000000000000000000000000000000000000000000000000000000000000000000,10), (0xcf162a9898bc3a00000000000058000000000000,11), (0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0x783c1800000400,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v144 : ℕ := Short.expand stream stride rawCell1227
def rawCell1228 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 849)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1083 : ℕ := Short.expand stream stride rawCell1228
def rawCell1229 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 254)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1084 : ℕ := Short.expand stream stride rawCell1229
def rawCell1230 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x100f00100ea8030178802802c0198380002cb3710a8b6256a3e0c8c240004000000000000000000,3), (0x172c393992c824061254062c00028002000000000014003900682a0000090014003800002a02c414,4), (0x543a4603ac38a2191f8750b663e2d26c9bbedb4b46f800d60ac59870ec0200005978c8d024c012e6,5), (0xcab6028140000000000000000000071001495c50e3b8d98909195cb5c4e82ba9842285a7710bf1de,6), (0x3582ba70d3bb8fdea48300000018000006004c00b3384e61f4,7), (0xf0160000000001302007002f000000000000000000000,9), (0xb800000000000000000000000000000000000000000000000000000000000000000000,10), (0xc6e9424bbbd916e000000000000008000000000000,11), (0x98000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0x5d4081004c0005c00,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v145 : ℕ := Short.expand stream stride rawCell1230
def rawCell1231 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 847)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1085 : ℕ := Short.expand stream stride rawCell1231
def rawCell1232 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 252)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1086 : ℕ := Short.expand stream stride rawCell1232
def rawCell1233 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3c19882c05a80e0574e01013482bcf00007ceb68b2aa5d09b3ca3d08c0000c00000000000000000,3), (0x9e881c5513701607b9ea07020000a00680000000000e0050a0380a0000190010005c00000a09681a,4), (0xd533401a8b1c6810efabf2cc68299a22eea1dcf286dfadc767f31e19840d4001278829d6c4602a6a,5), (0x896809336000400a0000ac40000332180f3460c2b2c12bdd924807b24798df3cb008b81cc10ebf73,6), (0x50a028410718e601e299000000241e06480e6c1aa3d4467112,7), (0xc0260000000000203c08002c400000000000000000000,9), (0xb000000000000000000000000000000000000000000000000000000000000000000000,10), (0x11e6d7398caa2a58a00000000000034000000000000,11), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0x9b4f0004b750400004800,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v146 : ℕ := Short.expand stream stride rawCell1233
def rawCell1234 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1087 : ℕ := Short.expand stream stride rawCell1234
def rawCell1235 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 249)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1088 : ℕ := Short.expand stream stride rawCell1235
def rawCell1236 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc165036080c1b000eb05419e80686800064ddc62503115a93a54dec80004800000000000000000,3), (0x59e9e2a6ab10380c05440010000100000000000000220010a0b020000003001e00400000180d7804,4), (0x1dd24614db4df1b5e4dcbb7c2ca1c4eab439f2a4a919198dd762cd3a4c0a8801bbb649418040184c,5), (0x36560f700000000a800038c00002843829a7542dad803e1912b19b6d98153cd6548da57c845248ce,6), (0x949d937555763bd47465000000780b044a03e80aaf4feb1463,7), (0x58160000000001605c01002b600000000000000000000,9), (0xb000000000000000000000000000000000000000000000000000000000000000000000,10), (0x215881a4bd44cda3c0000000000004c000000000000,11), (0xc8000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0xc9ba7008606cbb50380004400,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v147 : ℕ := Short.expand stream stride rawCell1236
def rawCell1237 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 843)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1089 : ℕ := Short.expand stream stride rawCell1237
def rawCell1238 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 241)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1090 : ℕ := Short.expand stream stride rawCell1238
def rawCell1239 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c835183a14e0ca2b214054e8625d5424baaa096a99656ab0e509fe141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1091 : ℕ := Short.expand stream stride rawCell1239
def rawCell1240 : ℕ := by
  run_tac
    let w := short (thin 10 0x280a1d504aeac39727f854d080ad29215a9cd2ab3b856a74ca0978a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1092 : ℕ := Short.expand stream stride rawCell1240
def rawCell1241 : ℕ := by
  run_tac
    let w := short (thin 10 0xff0a1ce694e9d32b25e284c8cb5d15ceba49dd6a975ae93eb50b296a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1093 : ℕ := Short.expand stream stride rawCell1241
def rawCell1242 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b0e51a9214e9dc2b33a654e8210d1576ba2b9d6a9b9ae92eb50a7d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1094 : ℕ := Short.expand stream stride rawCell1242
def rawCell1243 : ℕ := by
  run_tac
    let w := short (thin 10 0x328a1d424ae4cb2b35872ccf4cad49195a5242aa5b086a770a0ce9941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1095 : ℕ := Short.expand stream stride rawCell1243
def rawCell1244 : ℕ := by
  run_tac
    let w := short (thin 10 0x132ca1c9194e2d84333b854c8575d2446ba2aed6ac23ae937350a5d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1096 : ℕ := Short.expand stream stride rawCell1244
def rawCell1245 : ℕ := by
  run_tac
    let w := short (thin 28 0x220a90cf5a959935e34fea968cd6488f2d4194a554acaf6c6970de92b5b325d0429476bb94adc7288074ab3a64ad04529b1b72e160e5bada4af9b5952c792ce83a59d1b4bb6579674dd2d0f84a2d4a4a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1097 : ℕ := Short.expand stream stride rawCell1245
def rawCell1246 : ℕ := by
  run_tac
    let w := short (thin 28 0x720d500e8514194ae0651490a02a4eef2d542ca521714f0572b15092b6a825d1eb94702828b56f28932cab561cad3fc29b0c8560f4caba1014f923292a4854e734a9c8915b5182a7350550b6102cee141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1098 : ℕ := Short.expand stream stride rawCell1246
def rawCell1247 : ℕ := by
  run_tac
    let w := short (thin 28 0xca2915092940a0ae265949ac39649645567e4a548714f48e2b1246535490ad48114791228aa30508b610b4ee14d9d329a405ae08575bd0420f488d5255daccae759a3febb2bfd6657dad184752a6e6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1099 : ℕ := Short.expand stream stride rawCell1247
def rawCell1248 : ℕ := by
  run_tac
    let w := short (thin 40 0x720d60cf5aa99935c34feb768cd5444129d11e595634bd0742860ca548328a4850152622970c872b5af25cb464a2a9597cd8d2bdbd25b3664b0085286d772b5b8e5c00e94874c95a08a57636e532b2ca358f94cb072c96d25bcb8ca960797741f2898f2515074aba36942caf28e9ba559f0941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1100 : ℕ := Short.expand stream stride rawCell1248
def rawCell1249 : ℕ := by
  run_tac
    let w := short (thin 40 0x6022a00e8528194ac0651570a0294a3b29ddde5923615d4b9286a165494e8a4aee9529bf9714312b69565cd14ca242e2bc0ae53ea125b5504b03d7286050536ade5c265948ac395a7f8576190a31f514342128c7a6549080abc6b1494852b7282509490a14e694b912282a3050e6a0a596c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1101 : ℕ := Short.expand stream stride rawCell1249
def rawCell1250 : ℕ := by
  run_tac
    let w := short (thin 40 0x53a2a15092a80a0ac265957ac395406c51d2c8a94dd15d9f32873f2548d9904d3c9523ea2b07a6536358aca4294290e2bc91c53e48cab292150902287224535460ac16c2089dc29b3a657480b530f36a3a8940c42baca8210ba256a925fd764e3a88abb5115ceab47fd4257fa8cafb55b08ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1102 : ℕ := Short.expand stream stride rawCell1250
def rawCell1251 : ℕ := by
  run_tac
    let w := short (thin 10 0x2ade51a7394e5182b335054c8ab5d52aa1a28ed6a57fae8afb50a586a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1103 : ℕ := Short.expand stream stride rawCell1251
def rawCell1252 : ℕ := by
  run_tac
    let w := short (thin 10 0xa0a1a4714e9122b2a3054c85b5d137ebaa5542a8ffae8aff5095f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1104 : ℕ := Short.expand stream stride rawCell1252
def rawCell1253 : ℕ := by
  run_tac
    let w := short (thin 28 0x652900ae514f5cae014149ab79640dc554db5054ac94f91f2b091c53539cad17ba0790228b2fe50a448ab28c14d9a829a38fae085b5b9156af26fd534aa84ca3b59a50ebb2a6d66925ad11ff5295fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1105 : ℕ := Short.expand stream stride rawCell1253
def rawCell1254 : ℕ := by
  run_tac
    let w := short (thin 40 0x50b2a00ae528f5cac014157ab7954e5129c1b8a94c815d9c02866da84a7e4a4cfe1523ad2b10ec534f4caca101429592bd23e53d238ab2739502f74072045365fcac48914851829b35057471f534d420399840c42dac88ab5b90aea9a08436465a8a955011476ab4a1d4254da8d24b55a3fea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1106 : ℕ := Short.expand stream stride rawCell1254
def rawCell1255 : ℕ := by
  run_tac
    let w := short (thin 10 0x194a182b94e0282b356f2ce1d8ad24715a4e72ab224569460a0cd4141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1107 : ℕ := Short.expand stream stride rawCell1255
def rawCell1256 : ℕ := by
  run_tac
    let w := short (thin 10 0xf5ca1c8f94e9022b32fe54d0f35d1386ba24ad6a943ae8a9b50a496a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1108 : ℕ := Short.expand stream stride rawCell1256
def rawCell1257 : ℕ := by
  run_tac
    let w := short (thin 35 0x4415099fb5e33d6a4664d76d3fad9a33569104b544795558d2a8194aab114b86bc94ad1928aa5659b634a96f4970d992c4214aa35dca26e395803a519d325582294b8db94f26d2e25c65db03cb3a0f968bab2e18c658cdacae63c95741d2ae8da5e32bca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1109 : ℕ := Short.expand stream stride rawCell1257
def rawCell1258 : ℕ := by
  run_tac
    let w := short (thin 35 0xe41a8ab1a5e03a1440652b6194558280a6a8ecb57779548d852942caacdfcb8a5594b4532890b8a982b949a849715412c4f5caa014142ab795899651ab0e559fe14b86428f0ec562358ada429539412a891c56139ca8c9194e52429739a52e448ae28c141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1110 : ℕ := Short.expand stream stride rawCell1258
def rawCell1259 : ℕ := by
  run_tac
    let w := short (thin 35 0xca50a8625e02b9443d72b605055aade56b944b506e295320528db50a9d69583d328a84050a564a9c8f94948e2b09ce544bdd0a48114297f299224519460a5cd414b1c7d4e879ae08575dd04213232d684e1ae092b58937eaea5541651daad2875e1536a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1111 : ℕ := Short.expand stream stride rawCell1259
def rawCell1260 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4c18a01a03e800047cc06c0fc0091c0000886fa5ee18c9de0047af4280004c00000000000000000,3), (0x9c4aa2b5035006078f4d03c40000a0078000000000160056405814000017000400500000220b9c08,4), (0xc744a18c952936398f86bb525cd911930919b0d47aabebfb4f3a678cb414b000a8864a6a42b07a96,5), (0x7c28048e4001c0018000aa400002ba1820e919ea6e2c223939e909ea8f070dba5565185eeb074b15,6), (0x40e4bc04b3a11b20d0705c00cbc1e0624033c15a30e33060f,7), (0xa81200000000012020000026000000000000000000000,9), (0x6000000000000000000000000000000000000000000000000000000000000000000000,10), (0x32b6dd2cd9675c38c00000000000034000000000000,11), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0xe800e02913a7400180160086003e17c01ec030c06edd805c0006800,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v148 : ℕ := Short.expand stream stride rawCell1260
def rawCell1261 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 840)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1112 : ℕ := Short.expand stream stride rawCell1261
def rawCell1262 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 238)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1113 : ℕ := Short.expand stream stride rawCell1262
def rawCell1263 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 29)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1114 : ℕ := Short.expand stream stride rawCell1263
def rawCell1264 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1263)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1115 : ℕ := Short.expand stream stride rawCell1264
def rawCell1265 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x41c280e02d01a0651503818481b6d0000392baaf6d57d7c57236ad8c0006400000000000000000,3), (0x26d3e80772c020046a2c0390000100054000000000380001602020000004002e003000002205ec10,4), (0xd04b713fcef47bd48d1ddabc1ba9f67ea0272e644a819ba61c8b70e41c14d80050195e877a703b3d,5), (0x7cae09aa4004800780004300000003b011d5b90b6169ecd6895510c7bb491044b12a12de130b27cd,6), (0xc6f9c8439c2be970405801c00de417024006ac1a86b4d79950,7), (0x88300000000000b0380c0035600000000000000000000,9), (0xe000000000000000000000000000000000000000000000000000000000000000000000,10), (0xaaa02c4c7a4fd2ac0000000000003c000000000000,11), (0x18000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0xe05939e800802aca6a000380030370005c0ec824c02ba008a2e0680000400,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v149 : ℕ := Short.expand stream stride rawCell1265
def rawCell1266 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1116 : ℕ := Short.expand stream stride rawCell1266
def rawCell1267 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 236)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1117 : ℕ := Short.expand stream stride rawCell1267
def rawCell1268 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6c0b58000f5414005360401d700e8880006d03abb9134cf0c203d512c0001800000000000000000,3), (0x7b6e98090930020a8084016a000080064000000000060025e0000a000000000e002c00003a07540d,4), (0xc671271e5637a6be9d41130ec90db0605dadeebdbe79c903ad9052d1f402a800ff18af75cc901038,5), (0x96860c61e004000e8000a8400002fb90193809507a4cc3bccb5196695cbc0d4d6ce8a897979f3f7a,6), (0xc22d0cc998ce9d73e3aa018007c405011806a407d4d6d894d9,7), (0xb8360000000001801c020033100000000000000000000,9), (0x6000000000000000000000000000000000000000000000000000000000000000000000,10), (0x189d2ea13a38d34e20000000000004c000000000000,11), (0x48000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0xe8b210041d7801301f733b000e800a0150004c012032605dc08dda60780003800,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v150 : ℕ := Short.expand stream stride rawCell1268
def rawCell1269 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1118 : ℕ := Short.expand stream stride rawCell1269
def rawCell1270 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 233)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1119 : ℕ := Short.expand stream stride rawCell1270
def rawCell1271 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a8251cb914e5242b339a54e6610d14d6ba48dd6a55dae8ae750a4eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1120 : ℕ := Short.expand stream stride rawCell1271
def rawCell1272 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a1251c8714e9232b2a4854e6a10d239eba29ad6a911ae8abb5095cea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1121 : ℕ := Short.expand stream stride rawCell1272
def rawCell1273 : ℕ := by
  run_tac
    let w := short (thin 28 0x7429085c51415cae5424a9aa09640d0556700a517820f9592b121c5365c8ad48f94748e28a9ce50a48cab29214d9cd29a869ae26a10bccc20f473d52535acd23759937ebba5542651dad1223529576a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1122 : ℕ := Short.expand stream stride rawCell1273
def rawCell1274 : ℕ := by
  run_tac
    let w := short (thin 40 0x4b92a085c52815cac5424b7aa0954d5529c1a0a94af95d38f40738054a7cca4d0095285d2b075a534fa8aca109422f043d2b253e438ab4b915091f28691c53539cac49194852429b39a5750d3531116a3206d4d35084a6610b8f36a9a89436467a88a6b51246eab26fd434aa80ca3b55a446a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1123 : ℕ := Short.expand stream stride rawCell1274
def rawCell1275 : ℕ := by
  run_tac
    let w := short (thin 10 0x15ca1cac94e48e2b29ce54c7cb5d1356ba295d6a4dfaea955009476a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1124 : ℕ := Short.expand stream stride rawCell1275
def rawCell1276 : ℕ := by
  run_tac
    let w := short (thin 35 0xe850a6fe5e2171440572b75092daa8256b554b50682952be52a700aac2e9583ea28a842508bc109cac94990e2b12e454647caa2471424e7299246519490a5ce694b434d4e3e5ae079b5dd44a13233d684d5ae0a5758a39eae29ad5691baac9bf5e52aa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1125 : ℕ := Short.expand stream stride rawCell1276
def rawCell1277 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 142)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1126 : ℕ := Short.expand stream stride rawCell1277
def rawCell1278 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 1277)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1127 : ℕ := Short.expand stream stride rawCell1278
def rawCell1279 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5413e02c0b8c060287d01c0680179680000648dd77785b2b81b0410a00007000000000000000000,3), (0xd34f7e8905681006a4fb01600000200540000000001c001f60802e00000b0028006800000002a411,4), (0xc04125c69c8eeb14f8d5a50e85e0b47e3ccbefb723e9e80f5b79af0f1c1e50002552277afde06999,5), (0x1a9a0761e00500078000bc00000322901f2d230fea263d02f960d9aaf08d8bf4f8a501cc499e4309,6), (0xe1c0b181e326f4b8f74506c003781006fc06640c0d9db8ef6c,7), (0x500a0000000000c058150036c00000000000000000000,9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,10), (0x1af205415629e18e00000000000010000000000000,11), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000,18), (0x241b959ca79f0c88253028195000f00b363680048000054400041d9807c03a00a22f702c0001400,19)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v151 : ℕ := Short.expand stream stride rawCell1279
def rawCell1280 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 851)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1128 : ℕ := Short.expand stream stride rawCell1280
def rawCell1281 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 247)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1129 : ℕ := Short.expand stream stride rawCell1281
def rawCell1282 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 297)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1130 : ℕ := Short.expand stream stride rawCell1282
def rawCell1283 : ℕ := by
  run_tac
    let w := short (thin 10 0x16e501cfb20e57ed72afbacd8ae0d4bab5a9d96aa8030685ee00a3ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1131 : ℕ := Short.expand stream stride rawCell1283
def rawCell1284 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 301)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1132 : ℕ := Short.expand stream stride rawCell1284
def rawCell1285 : ℕ := by
  run_tac
    let w := short (thin 10 0x154e51c4e94e8e92b251284c801ad5096ba2376aa4a4d6899da0ac8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1133 : ℕ := Short.expand stream stride rawCell1285
def rawCell1286 : ℕ := by
  run_tac
    let w := short (thin 10 0xade51a1114e8da2b31d254e88f5d50f6baa12d6a494d68949a0933b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1134 : ℕ := Short.expand stream stride rawCell1286
def rawCell1287 : ℕ := by
  run_tac
    let w := short (thin 10 0x165a51c3c14e2784331b454c76dad108b5aa1ed6ab46d68929a0929341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1135 : ℕ := Short.expand stream stride rawCell1287
def rawCell1288 : ℕ := by
  run_tac
    let w := short (thin 28 0x1739504cf294a2e5e2cb4a92b79648d2556458a542a14f39c2b10f0535088ad42794783328a84a5089e10b46d14d8e929a384d6076dabd11eaf21169343dace84b598fab5ba07d67419ad168da2925341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1136 : ℕ := Short.expand stream stride rawCell1288
def rawCell1289 : ℕ := by
  run_tac
    let w := short (thin 40 0x6dd9604cf2a8a2e5c2cb4b72b795530451d1a4a916d21d92028722c548a8904cd095281b2b10985347ed0cc609428542bc73853e1e0ab21115084f287066535094ac13c2088da29b1d2574709a30ebb43a26d4c3b6d4a88f5baaab492556b6496d0a87b515096ab1f568340fa8e83355ad1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1137 : ℕ := Short.expand stream stride rawCell1289
def rawCell1290 : ℕ := by
  run_tac
    let w := short (thin 10 0xa1e51a0394e4252b312454c885ad3cceba9e4d6b40faea833508feb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1138 : ℕ := Short.expand stream stride rawCell1290
def rawCell1291 : ℕ := by
  run_tac
    let w := short (thin 10 0xa2e519ce14e8332b284a54c7bdad4e3eba799d6a3ead6a81f50d066a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1139 : ℕ := Short.expand stream stride rawCell1291
def rawCell1292 : ℕ := by
  run_tac
    let w := short (thin 28 0x1659504f52954aa5e145ca928796552f2d4af10544014f85c2b073853501cad12ca0784f28b15450a0ccab21294d89229a332d607bdab910b4f9c7d52f33ace7935990135ba1bd663e8d507d5a2d03ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1140 : ℕ := Short.expand stream stride rawCell1292
def rawCell1293 : ℕ := by
  run_tac
    let w := short (thin 40 0x6ad9604f52a94aa5c145cb72879549e651ea5e5916621d96428657884a458a4cc29527f82b0462836130acc521428802bd0b853ce70ab20395025940709e5362a8ac41994842529b124574665a34cf6a39c5d4c3ded48885ab8edb49a23d76400d09e67514f26ab202683437a8c7d1a58fab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1141 : ℕ := Short.expand stream stride rawCell1293
def rawCell1294 : ℕ := by
  run_tac
    let w := short (thin 10 0x14aa51c2e14e84f2b315454d5cdad4daebaa10d6a404d6a86f508fa341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1142 : ℕ := Short.expand stream stride rawCell1294
def rawCell1295 : ℕ := by
  run_tac
    let w := short (thin 35 0x2cb2895aa5e13d4a452a9765172d8a1e56a79955a97954598828af10abfc15884c28b14850a200a9c2e14939c2b080e5449650a4279428aa299066519094a5c4914b19968eae6d6076dadd11eb32006a936bae284358ce3eae799d573c9aac809ae50dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1143 : ℕ := Short.expand stream stride rawCell1295
def rawCell1296 : ℕ := by
  run_tac
    let w := short (thin 10 0x99e51c2a14e8782b284454e67b5d105b5aa1fd6a422d6a87b50d096a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1144 : ℕ := Short.expand stream stride rawCell1296
def rawCell1297 : ℕ := by
  run_tac
    let w := short (thin 28 0x145950a312949ea5e133ca929196554b2d6590a515ba0f8802b10a853624cad42e14739c28a80e50a1e0ab21114d89d29aa3ad6267b5bce2eaf20b69343facc83da9ce3ebb799d673c9ad0845a2d0f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1145 : ℕ := Short.expand stream stride rawCell1297
def rawCell1298 : ℕ := by
  run_tac
    let w := short (thin 40 0x6a6960a312a89ea5c133cb729195490c51ea9659141a1d32c4072c854a480a4d15952237430ff053606cacc651422b743d10053e150ab44995085c28673853501cac43c14842229b13a575475a30f134321568d33daca7175b8ebb49a26d763e6d0a87f51107b4b9c7d42f33a8e79355908b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1146 : ℕ := Short.expand stream stride rawCell1298
def rawCell1299 : ℕ := by
  run_tac
    let w := short (thin 10 0x9ea51c4014e39c2b280e54c759ad4edeba9f4d6b38fae9e6750cf26a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1147 : ℕ := Short.expand stream stride rawCell1299
def wireM8R18S0 : ℕ × ℕ := by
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
    let x ← collect [778, 779, 781, 782, 783, 784, 796, 797, 804, 805, 807, 808]
    let y ← collect [1143, 1144, 1146, 1147, 1148, 1149, 1160, 1161, 1168, 1169, 1171, 1172]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM8R18S0 : Bundle.Follows s 1073741824 wireM8R18S0.1 wireM8R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM8R18S1 : ℕ × ℕ := by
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
    let x ← collect [809, 810, 817, 818, 819, 821, 822, 823, 824, 825]
    let y ← collect [1173, 1174, 1181, 1182, 1183, 1185, 1186, 1187, 1188, 1189]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM8R18S1 : Bundle.Follows s 1073741824 wireM8R18S1.1 wireM8R18S1.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM8R15S0 : ℕ × ℕ := by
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
    let x ← collect [264, 267, 849, 847, 845, 843, 840, 837, 834, 826, 29, 1263]
    let y ← collect [1190, 1191, 1193, 1200, 1204, 1207, 1210, 1213, 1216, 1219, 1263, 1264]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM8R15S0 : Bundle.Follows s 33554432 wireM8R15S0.1 wireM8R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM8R15S1 : ℕ × ℕ := by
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
    let x ← collect [142, 1277]
    let y ← collect [1277, 1278]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM8R15S1 : Bundle.Follows s 33554432 wireM8R15S1.1 wireM8R15S1.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM8R24S0 : ℕ × ℕ := by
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
    let x ← collect [459, 464, 456, 442, 438, 435, 431, 425, 420, 256, 259, 261]
    let y ← collect [1194, 1195, 1201, 1205, 1208, 1211, 1214, 1217, 1220, 1224, 1225, 1226]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM8R24S0 : Bundle.Follows s 1099511627776 wireM8R24S0.1 wireM8R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM8R24S1 : ℕ × ℕ := by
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
    let x ← collect [254, 252, 249, 241, 238, 236, 233, 247, 297, 301]
    let y ← collect [1229, 1232, 1235, 1238, 1262, 1267, 1270, 1281, 1282, 1284]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM8R24S1 : Bundle.Follows s 1099511627776 wireM8R24S1.1 wireM8R24S1.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM8R12S0 : ℕ × ℕ := by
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
    let x ← collect [851, 849, 847, 845, 843, 840, 837, 834]
    let y ← collect [1223, 1228, 1231, 1234, 1237, 1261, 1266, 1269]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM8R12S0 : Bundle.Follows s 1048576 wireM8R12S0.1 wireM8R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

lemma q1004 : Good s t1004 := shift hs t1004 1100585435136 0xd150074e500080012f30057d70005000f640057fa001c000f8c00583a0009000f9a00585e00120019d600323f0015001e5a003192000a002643003290000f0022500031f4001800223b003202000d002261003204001a0021f60032a90007001d6100321e0005001d7200324800020021c20033330016001d900032ea000d00217e0033b6000d003a490016ab001800342b0012d8001700346800130d000f003ad00017b8000900377b0013d10013003aec0017f600130037190017f4001b00347d0013bb001300379e0018260014003a9200235e000500376b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1005 : Good s t1005 := shift hs t1005 1100585435136 0xef900587b00100012f30057d7000a000f640057fa0018000f8c00583a0017000f9a00585e000a001e1600349f00070019d600323f0012001c0f0031ac001d0022e20031a80003001e5a0031920012001c410031cd0009001ccd0031ba00120021700031a60018001cda0031a5000d001c860031db0019001cd40031f90002002643003290001e0022500031f4000f00223b003202001600226100320400100021f60032a90003001d6100321e000d001d7200324800180021c20033330008001d900032ea000d00217e0033b6001d003a490016ab000600373c00127c00030037570012fc000600342b0012d8001200346800130d00170036d2001a5b00090034410015e2001b0036b5001a89000200377b0013d10002003aec0017f6000b0037190017f4000100347d0013bb000300379e001826000b003a9200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1006 : Good s t1006 := shift hs t1006 1100585436160 0xf640074e500030022500057d7000e001d6100583a0019001d7200585e00130036f50031a5001a0037a2003202001a0037b30032040015003719003333001a00347d0032ea000100379e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1007 : Good s t1007 := shift hs t1007 1100585435136 0xd150074e50002000f280057e4001c0012f30057d70004000f640057fa001b000f8c00583a0016000f9a00585e000d001e1600349f00150019d600323f000a001c0f0031ac000a001e5a00319200150021700031a60018001c860031db0005001cd40031f9000200264300329000130022500031f4000900223b003202001800226100320400110021f60032a90014001d6100321e0002001d72003248000c0021c20033330006001d900032ea000b00217e0033b6000b003a490016ab00070036f50016fc00180036d2001a5b001b0034410015e200130036b5001a8900140037a200139a00180037b30013970011003ad00017b8000e00377b0013d1000b003aec0017f6000b0037190017f4001c00347d0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1008 : Good s t1008 := Bundle.recover ready fiveMask_ok wiredM8R18S0 0 (by decide) t1008 q668 (by decide +kernel) (by decide +kernel)
lemma q1009 : Good s t1009 := Bundle.recover ready fiveMask_ok wiredM8R18S0 5 (by decide) t1009 q669 (by decide +kernel) (by decide +kernel)
lemma q1010 : Good s t1010 := shift hs t1010 1100585467904 0x12f30074e500030026430057d7000e00223b00583a001900226100585e00130037000031a5001a003b31003202001a003b230032040015003ad0003333001a00377b0032ea0001003aec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1011 : Good s t1011 := Bundle.recover ready fiveMask_ok wiredM8R18S0 10 (by decide) t1011 q671 (by decide +kernel) (by decide +kernel)
lemma q1012 : Good s t1012 := Bundle.recover ready fiveMask_ok wiredM8R18S0 15 (by decide) t1012 q672 (by decide +kernel) (by decide +kernel)
lemma q1013 : Good s t1013 := Bundle.recover ready fiveMask_ok wiredM8R18S0 20 (by decide) t1013 q673 (by decide +kernel) (by decide +kernel)
lemma q1014 : Good s t1014 := Bundle.recover ready fiveMask_ok wiredM8R18S0 25 (by decide) t1014 q674 (by decide +kernel) (by decide +kernel)
lemma q1015 : Good s t1015 := shift hs t1015 1100586418178 0xf610074e50003001c740057d7000e001d0300583a001900215800585e00130036a80031a5001a00344b003202001a0036b80032040015003721003333001a0036fa0032ea0001003a730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1016 : Good s t1016 := shift hs t1016 1100586418209 0xd3f0074e500030018590057d7000e001d5800583a0019001d0300585e00130034460031a5001a003436003202001a00344b003204001500375c003333001a0037210032ea00010036fa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells17 : List ℕ := [rawCell1088, rawCell1089, rawCell1090, rawCell1091, rawCell1092, rawCell1093, rawCell1094, rawCell1095, rawCell1096, rawCell1097, rawCell1098, rawCell1099, rawCell1100, rawCell1101, rawCell1102, rawCell1103, rawCell1104, rawCell1105, rawCell1106, rawCell1107, rawCell1108, rawCell1109, rawCell1110, rawCell1111, rawCell1112, rawCell1113, rawCell1114, rawCell1115, rawCell1116, rawCell1117, rawCell1118, rawCell1119, rawCell1120, rawCell1121, rawCell1122, rawCell1123, rawCell1124, rawCell1125, rawCell1126, rawCell1127, rawCell1128, rawCell1129, rawCell1130, rawCell1131, rawCell1132, rawCell1133, rawCell1134, rawCell1135, rawCell1136, rawCell1137, rawCell1138, rawCell1139, rawCell1140, rawCell1141, rawCell1142, rawCell1143, rawCell1144, rawCell1145, rawCell1146, rawCell1147, rawCell1148, rawCell1149, rawCell1150, rawCell1151]
def group17 : Short.Bucket s stream stride := ⟨cells17,by decide +kernel,directPush (x:=rawCell1088) (by decide +kernel) p131 (directPush (x:=rawCell1089) (by decide +kernel) q957 (directPush (x:=rawCell1090) (by decide +kernel) q958 (directPush (x:=rawCell1091) (by decide +kernel) q959 (directPush (x:=rawCell1092) (by decide +kernel) q960 (directPush (x:=rawCell1093) (by decide +kernel) q961 (directPush (x:=rawCell1094) (by decide +kernel) q962 (directPush (x:=rawCell1095) (by decide +kernel) q963 (directPush (x:=rawCell1096) (by decide +kernel) p132 (directPush (x:=rawCell1097) (by decide +kernel) q964 (directPush (x:=rawCell1098) (by decide +kernel) q965 (directPush (x:=rawCell1099) (by decide +kernel) q966 (directPush (x:=rawCell1100) (by decide +kernel) p133 (directPush (x:=rawCell1101) (by decide +kernel) q967 (directPush (x:=rawCell1102) (by decide +kernel) q968 (directPush (x:=rawCell1103) (by decide +kernel) q969 (directPush (x:=rawCell1104) (by decide +kernel) q970 (directPush (x:=rawCell1105) (by decide +kernel) p134 (directPush (x:=rawCell1106) (by decide +kernel) q971 (directPush (x:=rawCell1107) (by decide +kernel) q972 (directPush (x:=rawCell1108) (by decide +kernel) q973 (directPush (x:=rawCell1109) (by decide +kernel) q974 (directPush (x:=rawCell1110) (by decide +kernel) q975 (directPush (x:=rawCell1111) (by decide +kernel) q976 (directPush (x:=rawCell1112) (by decide +kernel) q977 (directPush (x:=rawCell1113) (by decide +kernel) q978 (directPush (x:=rawCell1114) (by decide +kernel) q979 (directPush (x:=rawCell1115) (by decide +kernel) q980 (directPush (x:=rawCell1116) (by decide +kernel) q981 (directPush (x:=rawCell1117) (by decide +kernel) q982 (directPush (x:=rawCell1118) (by decide +kernel) q983 (directPush (x:=rawCell1119) (by decide +kernel) q984 (directPush (x:=rawCell1120) (by decide +kernel) q985 (directPush (x:=rawCell1121) (by decide +kernel) q986 (directPush (x:=rawCell1122) (by decide +kernel) q987 (directPush (x:=rawCell1123) (by decide +kernel) q988 (directPush (x:=rawCell1124) (by decide +kernel) q989 (directPush (x:=rawCell1125) (by decide +kernel) q990 (directPush (x:=rawCell1126) (by decide +kernel) q991 (directPush (x:=rawCell1127) (by decide +kernel) q992 (directPush (x:=rawCell1128) (by decide +kernel) q993 (directPush (x:=rawCell1129) (by decide +kernel) q994 (directPush (x:=rawCell1130) (by decide +kernel) q995 (directPush (x:=rawCell1131) (by decide +kernel) q996 (directPush (x:=rawCell1132) (by decide +kernel) q997 (directPush (x:=rawCell1133) (by decide +kernel) q998 (directPush (x:=rawCell1134) (by decide +kernel) q999 (directPush (x:=rawCell1135) (by decide +kernel) q1000 (directPush (x:=rawCell1136) (by decide +kernel) q1001 (directPush (x:=rawCell1137) (by decide +kernel) q1002 (directPush (x:=rawCell1138) (by decide +kernel) q1003 (directPush (x:=rawCell1139) (by decide +kernel) q1004 (directPush (x:=rawCell1140) (by decide +kernel) q1005 (directPush (x:=rawCell1141) (by decide +kernel) q1006 (directPush (x:=rawCell1142) (by decide +kernel) q1007 (directPush (x:=rawCell1143) (by decide +kernel) q1008 (directPush (x:=rawCell1144) (by decide +kernel) q1009 (directPush (x:=rawCell1145) (by decide +kernel) q1010 (directPush (x:=rawCell1146) (by decide +kernel) q1011 (directPush (x:=rawCell1147) (by decide +kernel) q1012 (directPush (x:=rawCell1148) (by decide +kernel) q1013 (directPush (x:=rawCell1149) (by decide +kernel) q1014 (directPush (x:=rawCell1150) (by decide +kernel) q1015 (directPush (x:=rawCell1151) (by decide +kernel) q1016 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1017 : Good s t1017 := shift hs t1017 1100586418240 0x103d0074e50003001cc90057d7000e00219d00583a0019001d5800585e00130036b70031a5001a0036cd003202001a0034360032040015003a45003333001a00375c0032ea00010037210033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1018 : Good s t1018 := shift hs t1018 1100586418208 0xbf90074e50008000cf10057d70005000ccd0057fa001c00103d00583a0009000d3f00585e001200197a00323f0015001740003192000a001c86003290000f0018280031f40018001cc9003202000d001859003204001a001ca10032a90007001c8d00321e0005001890003248000200219d0033330016001d580032ea000d001d030033b6000d0036790016ab00180036b70012d8001700344600130d000f0036cd0017b800090034360013d1001300344b0017f600130036bb0017f4001b0034230013bb001300340c0018260014003a4500235e000500375c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1019 : Good s t1019 := shift hs t1019 1100586418208 0xd0b00587b0010000cf10057d7000a000ccd0057fa001800103d00583a0017000d3f00585e000a001f7c00349f000700197a00323f0012001c710031ac001d0017700031a800030017400031920012001c220031cd00090018230031ba0012001d140031a60018001ca60031a5000d0021be0031db0019001d910031f90002001c86003290001e0018280031f4000f001cc900320200160018590032040010001ca10032a90003001c8d00321e000d001890003248001800219d0033330008001d580032ea000d001d030033b6001d0036790016ab000600370100127c00030034590012fc00060036b70012d8001200344600130d0017003a17001a5b00090037070015e2001b0036f0001a8900020034360013d1000200344b0017f6000b0036bb0017f400010034230013bb000300340c001826000b003a4500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1020 : Good s t1020 := shift hs t1020 1100586419201 0xcab0074e500030018020057d7000e00189000583a0019001c9600585e00130037640031a5001a003225003202001a0033f60032040015003423003333001a00340c0032ea00010036970033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1021 : Good s t1021 := shift hs t1021 1100586419232 0xccd0074e500030018280057d7000e001c8d00583a001900189000585e00130036820031a5001a003402003202001a00322500320400150036bb003333001a0034230032ea000100340c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1022 : Good s t1022 := shift hs t1022 1100586419200 0xc7f00587b0010000c5c0057d7000a000eba0057fa0018000ccd00583a0017000cab00585e000a001a4b00349f000700147000323f0012001c0e0031ac001d00172b0031a80003001bb800319200120017400031cd00090017fc0031ba0012001c280031a600180021000031a5000d001ca60031db0019001d3d0031f90002001cda003290001e001c970031f4000f0018280032020016001802003204001000214f0032a90003001ca100321e000d001dce0032480018001c8d00333300080018900032ea000d001c960033b6001d00363a0016ab00060033e000127c00030034050012fc00060036820012d8001200376400130d00170036b7001a5b00090034460015e2001b0036a8001a8900020032250013d100020033f60017f6000b0036ae0017f400010034310013bb00030036d7001826000b0036bb00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1023 : Good s t1023 := shift hs t1023 1100586420224 0xeba0074e50003001c970057d7000e001ca100583a0019001dce00585e0013003a3c0031a5001a0033e3003202001a00348400320400150036ae003333001a0034310032ea00010036d70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1024 : Good s t1024 := shift hs t1024 1100586419200 0xbbb0074e50002000f220057e4001c000c5c0057d70004000eba0057fa001b000ccd00583a0016000cab00585e000d001a4b00349f001500147000323f000a001c0e0031ac000a001bb80031920015001c280031a60018001ca60031db0005001d3d0031f90002001cda0032900013001c970031f400090018280032020018001802003204001100214f0032a90014001ca100321e0002001dce003248000c001c8d00333300060018900032ea000b001c960033b6000b00363a0016ab0007003a3c0016fc00180036b7001a5b001b0034460015e200130036a8001a8900140033e300139a001800348400139700110034020017b8000e0032250013d1000b0033f60017f6000b0036ae0017f4001c0034310013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1025 : Good s t1025 := Bundle.recover ready fiveMask_ok wiredM8R18S0 30 (by decide) t1025 q686 (by decide +kernel) (by decide +kernel)
lemma q1026 : Good s t1026 := Bundle.recover ready fiveMask_ok wiredM8R18S0 35 (by decide) t1026 q687 (by decide +kernel) (by decide +kernel)
lemma q1027 : Good s t1027 := shift hs t1027 1100586450945 0xcdf0074e50003001cd40057d7000e00185900583a0019001c7400585e00130034050031a5001a003441003202001a0036b50032040015003436003333001a00344b0032ea00010036b80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1028 : Good s t1028 := shift hs t1028 1100586450976 0xcf10074e50003001c860057d7000e001cc900583a001900185900585e00130033e00031a5001a0036d2003202001a00344100320400150036cd003333001a0034360032ea000100344b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1029 : Good s t1029 := shift hs t1029 1100586450944 0xbc50074e50008000f280057d70005000c5c0057fa001c000cf100583a0009000cdf00585e00120014d400323f001500172b003192000a002170003290000f001cda0031f40018001c86003202000d001cd4003204001a001c970032a9000700182800321e00050018020032480002001cc900333300160018590032ea000d001c740033b6000d00397e0016ab00180033e00012d8001700340500130d000f0036d20017b800090034410013d100130036b50017f600130034020017f4001b0032250013bb00130033f600182600140036cd00235e0005003436001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1030 : Good s t1030 := shift hs t1030 1100586450944 0xcbc00587b0010000f280057d7000a000c5c0057fa0018000cf100583a0017000cdf00585e000a001a2800349f00070014d400323f0012001b8c0031ac001d001c0f0031a8000300172b00319200120017700031cd00090017f70031ba00120020fc0031a60018001c280031a5000d001d140031db0019001da20031f90002002170003290001e001cda0031f4000f001c860032020016001cd40032040010001c970032a9000300182800321e000d0018020032480018001cc900333300080018590032ea000d001c740033b6001d00397e0016ab000600369300127c00030036b90012fc00060033e00012d8001200340500130d0017003701001a5b00090034590015e2001b0036a9001a8900020034410013d100020036b50017f6000b0034020017f400010032250013bb00030033f6001826000b0036cd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1031 : Good s t1031 := shift hs t1031 1100586451968 0xc5c0074e50003001cda0057d7000e00182800583a001900180200585e00130036a20031a5001a00342b003202001a0034680032040015003402003333001a0032250032ea00010033f60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1032 : Good s t1032 := shift hs t1032 1100586450944 0xbc50074e50002000f150057e4001c000f280057d70004000c5c0057fa001b000cf100583a0016000cdf00585e000d001a2800349f00150014d400323f000a001b8c0031ac000a00172b00319200150020fc0031a60018001d140031db0005001da20031f900020021700032900013001cda0031f40009001c860032020018001cd40032040011001c970032a9001400182800321e0002001802003248000c001cc900333300060018590032ea000b001c740033b6000b00397e0016ab00070036a20016fc0018003701001a5b001b0034590015e200130036a9001a89001400342b00139a001800346800139700110036d20017b8000e0034410013d1000b0036b50017f6000b0034020017f4001c0032250013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1033 : Good s t1033 := Bundle.recover ready fiveMask_ok wiredM8R18S0 40 (by decide) t1033 q694 (by decide +kernel) (by decide +kernel)
lemma q1034 : Good s t1034 := Bundle.recover ready fiveMask_ok wiredM8R18S0 45 (by decide) t1034 q695 (by decide +kernel) (by decide +kernel)
lemma q1035 : Good s t1035 := shift hs t1035 1100586483712 0xf280074e500030021700057d7000e001c8600583a0019001cd400585e00130036c30031a5001a00373c003202001a00375700320400150036d2003333001a0034410032ea00010036b50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1036 : Good s t1036 := Bundle.recover ready fiveMask_ok wiredM8R18S0 50 (by decide) t1036 q697 (by decide +kernel) (by decide +kernel)
lemma q1037 : Good s t1037 := Bundle.recover ready fiveMask_ok wiredM8R18S0 55 (by decide) t1037 q698 (by decide +kernel) (by decide +kernel)
lemma q1038 : Good s t1038 := Bundle.recover ready fiveMask_ok wiredM8R18S1 0 (by decide) t1038 q699 (by decide +kernel) (by decide +kernel)
lemma q1039 : Good s t1039 := Bundle.recover ready fiveMask_ok wiredM8R18S1 5 (by decide) t1039 q700 (by decide +kernel) (by decide +kernel)
lemma q1040 : Good s t1040 := shift hs t1040 1100587466753 0xfe00074e50003001da20057d7000e001d9100583a00190021a600585e00130037250031a5001a003459003202001a0036a90032040015003707003333001a0036f00032ea0001003a7f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1041 : Good s t1041 := shift hs t1041 1100587466784 0x105f0074e50003001d140057d7000e0021be00583a0019001d9100585e00130036890031a5001a003701003202001a0034590032040015003a17003333001a0037070032ea00010036f00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1042 : Good s t1042 := shift hs t1042 1100587466752 0xd6f0074e50008000f150057d70005000f220057fa001c00105f00583a0009000fe000585e0012001a2700323f0015001c0e003192000a0020fc003290000f001c280031f40018001d14003202000d001da2003204001a0021000032a90007001ca600321e0005001d3d00324800020021be0033330016001d910032ea000d0021a60033b6000d003bb90016ab00180036890012d8001700372500130d000f0037010017b800090034590013d100130036a90017f600130036b70017f4001b0034460013bb00130036a80018260014003a1700235e0005003707001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1043 : Good s t1043 := shift hs t1043 1100587466752 0xf9100587b0010000f150057d7000a000f220057fa001800105f00583a0017000fe000585e000a00216000349f0007001a2700323f001200217d0031ac001d001b8c0031a80003001c0e0031920012001c710031cd0009001cd00031ba00120021010031a6001800229d0031a5000d0022b70031db00190022d00031f900020020fc003290001e001c280031f4000f001d140032020016001da200320400100021000032a90003001ca600321e000d001d3d00324800180021be0033330008001d910032ea000d0021a60033b6001d003bb90016ab000600367900127c000300368d0012fc00060036890012d8001200372500130d0017003a79001a5b000900379a0015e2001b003ad8001a8900020034590013d100020036a90017f6000b0036b70017f400010034460013bb00030036a8001826000b003a1700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1044 : Good s t1044 := shift hs t1044 1100587467776 0xf220074e50003001c280057d7000e001ca600583a0019001d3d00585e0013003a130031a5001a0033e0003202001a00340500320400150036b7003333001a0034460032ea00010036a80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1045 : Good s t1045 := shift hs t1045 1100587466752 0xd6f0074e500020013d00057e4001c000f150057d70004000f220057fa001b00105f00583a0016000fe000585e000d00216000349f0015001a2700323f000a00217d0031ac000a001c0e00319200150021010031a600180022b70031db00050022d00031f900020020fc0032900013001c280031f40009001d140032020018001da200320400110021000032a90014001ca600321e0002001d3d003248000c0021be0033330006001d910032ea000b0021a60033b6000b003bb90016ab0007003a130016fc0018003a79001a5b001b00379a0015e20013003ad8001a8900140033e000139a001800340500139700110037010017b8000e0034590013d1000b0036a90017f6000b0036b70017f4001c0034460013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1046 : Good s t1046 := Bundle.recover ready fiveMask_ok wiredM8R18S1 10 (by decide) t1046 q707 (by decide +kernel) (by decide +kernel)
lemma q1047 : Good s t1047 := Bundle.recover ready fiveMask_ok wiredM8R18S1 15 (by decide) t1047 q708 (by decide +kernel) (by decide +kernel)
lemma q1048 : Good s t1048 := Bundle.recover ready fiveMask_ok wiredM8R18S1 20 (by decide) t1048 q709 (by decide +kernel) (by decide +kernel)
lemma q1049 : Good s t1049 := shift hs t1049 1100587499520 0xf150074e500030020fc0057d7000e001d1400583a0019001da200585e001300363a0031a5001a003693003202001a0036b90032040015003701003333001a0034590032ea00010036a90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1050 : Good s t1050 := Bundle.recover ready fiveMask_ok wiredM8R18S1 25 (by decide) t1050 q711 (by decide +kernel) (by decide +kernel)
lemma q1051 : Good s t1051 := Bundle.recover ready fiveMask_ok wiredM8R18S1 30 (by decide) t1051 q712 (by decide +kernel) (by decide +kernel)
lemma q1052 : Good s t1052 := Bundle.recover ready fiveMask_ok wiredM8R18S1 35 (by decide) t1052 q713 (by decide +kernel) (by decide +kernel)
lemma q1053 : Good s t1053 := Bundle.recover ready fiveMask_ok wiredM8R18S1 40 (by decide) t1053 q714 (by decide +kernel) (by decide +kernel)
lemma q1054 : Good s t1054 := Bundle.recover ready fiveMask_ok wiredM8R18S1 45 (by decide) t1054 q715 (by decide +kernel) (by decide +kernel)
lemma q1055 : Good s t1055 := Bundle.recover ready fiveMask_ok wiredM8R15S0 0 (by decide) t1055 p53 (by decide +kernel) (by decide +kernel)
lemma q1056 : Good s t1056 := Bundle.recover ready fiveMask_ok wiredM8R15S0 5 (by decide) t1056 p54 (by decide +kernel) (by decide +kernel)
lemma p135 : Good s v135 := Short.verify (d:=stride) hs stream_ok v135 [(0xb796aaf8e20cc4741abe8cb734a4cd0f67b0000000000000000000000000,group5), (0x6a0000000000000000000000000000000000000000000000000000000000000,group6), (0x48000000000000000000000000000,group11), (0x65c3001d6338ba3bd0ec9bdc5269b9a322732044643061880e2f0080000000000000000000000000,group13), (0x653cc30008eedefa98c6e0b483150006b97e1b74b8234aa24525592160cd7aef243d10035c54ef00,group14), (0x4ad77a3afa5051837b8d2a8dcae32d99642ac24bedef9a2d3542a0c000c0100005c000004000000,group15), (0xc00008000480000100902a00001cf4f4992755045ee0b9b5bec5d19e212021d3cf606d6a858399,group16), (0x1adb1656b22cdaf0b8c2220a9748e671b51cbca592ac49231941ef083c006dc000028000000003a0,group17)] (Packet.join (Packet.add 6 q1017 (Packet.add 22 q1018 (Packet.add 7 q1019 (Packet.add 20 q1020 (Packet.add 3 q1021 (Packet.add 14 q1022 (Packet.add 20 q1023 (Packet.add 5 q1024 (Packet.add 5 q1025 (Packet.add 17 q1026 (Packet.add 25 q1027 (Packet.add 12 q1028 (Packet.add 10 q1029 (Packet.add 16 q1030 (Packet.add 26 q1031 (Packet.add 12 q1032 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 20 q1033 (Packet.add 2 q1034 (Packet.add 18 q1035 (Packet.add 21 q1036 (Packet.add 16 q1037 (Packet.add 10 q1038 (Packet.add 28 q1039 (Packet.add 29 q1040 (Packet.add 23 q1041 (Packet.add 29 q1042 (Packet.add 14 q1043 (Packet.add 26 q1044 (Packet.add 6 q1045 (Packet.add 1 q1046 (Packet.add 16 q1047 (Packet.add 28 q1048 (partial_zero s))))))))))))))))) (Packet.add 22 q1049 (Packet.add 22 q1050 (Packet.add 16 q1051 (Packet.add 30 q1052 (Packet.add 17 q1053 (Packet.add 14 q1054 (Packet.add 15 q1055 (Packet.add 8 q1056 (partial_zero s))))))))))) (by decide +kernel)
lemma q1057 : Good s t1057 := Bundle.recover ready fiveMask_ok wiredM8R15S0 10 (by decide) t1057 p117 (by decide +kernel) (by decide +kernel)
lemma q1058 : Good s t1058 := Bundle.recover ready fiveMask_ok wiredM8R24S0 0 (by decide) t1058 p79 (by decide +kernel) (by decide +kernel)
lemma q1059 : Good s t1059 := Bundle.recover ready fiveMask_ok wiredM8R24S0 5 (by decide) t1059 p81 (by decide +kernel) (by decide +kernel)
lemma q1060 : Good s t1060 := shift hs t1060 1100585403424 0xce50074e50003001d610057d7000e001d0600583a00190018b000585e00130033e30031a5001a003719003202001a00347d0032040015003737003333001a0034920032ea00010034820033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1061 : Good s t1061 := shift hs t1061 1100585435137 0xf9a0074e500030022610057d7000e001d9000583a001900217e00585e00130034680031a5001a00377b003202001a003aec003204001500376b003333001a00372a0032ea0001003aae0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1062 : Good s t1062 := shift hs t1062 1100586419200 0xbbb0074e50008000c5c0057d70005000eba0057fa001c000ccd00583a0009000cab00585e001200147000323f0015001bb8003192000a001cda003290000f001c970031f40018001828003202000d001802003204001a00214f0032a90007001ca100321e0005001dce0032480002001c8d00333300160018900032ea000d001c960033b6000d00363a0016ab00180036820012d8001700376400130d000f0034020017b800090032250013d100130033f60017f600130036ae0017f4001b0034310013bb00130036d700182600140036bb00235e0005003423001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p136 : Good s v136 := Short.verify (d:=stride) hs stream_ok v136 [(0x631a2b272c385fc76e480000000000000000000000000,group5), (0x6cc0000000000000000000000000000000000000000000000000000000000000,group6), (0xa2fccb45bc3efc9b9a954b21821d48d5cd05a9808a4e877411b181d0000000000000000000000000,group13), (0x1dc62c808295b6ba20b4c12f6ca7ca7edbde09e67818121668649cebf476e3c1b2190a2f2e483955,group14), (0x4d3ad3d68be4c479591beed946deb030cf9a5a8994adda0110b2f600000603400014000034000000,group15), (0x640004c0000000001a0080e000006f55b917aad06efde789e9e2038ba223b8e849238f7611419b7,group16), (0x3c5af346812130de96b4164cbc358ab584962eb386047dc558b4dec580003f000001400000000180,group17)] (Packet.join (Packet.add 27 q1057 (Packet.add 4 q1058 (Packet.add 23 q1059 (Packet.add 22 q1060 (Packet.add 10 q1061 (Packet.add 15 q1017 (Packet.add 7 q1018 (Packet.add 15 q1019 (Packet.add 19 q1020 (Packet.add 4 q1021 (Packet.add 3 q1062 (Packet.add 20 q1022 (Packet.add 15 q1023 (Packet.add 7 q1025 (Packet.add 13 q1026 (Packet.add 1 q1027 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 26 q1028 (Packet.add 12 q1029 (Packet.add 29 q1030 (Packet.add 26 q1031 (Packet.add 17 q1032 (Packet.add 4 q1033 (Packet.add 18 q1034 (Packet.add 8 q1035 (Packet.add 18 q1037 (Packet.add 6 q1038 (Packet.add 26 q1039 (Packet.add 19 q1040 (Packet.add 16 q1041 (Packet.add 4 q1042 (Packet.add 17 q1043 (Packet.add 18 q1044 (partial_zero s))))))))))))))))) (Packet.add 12 q1045 (Packet.add 3 q1046 (Packet.add 9 q1047 (Packet.add 18 q1049 (Packet.add 28 q1050 (Packet.add 29 q1051 (Packet.add 9 q1052 (Packet.add 20 q1053 (Packet.add 21 q1054 (Packet.add 6 q1055 (Packet.add 11 q1056 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q1063 : Good s t1063 := Bundle.recover ready fiveMask_ok wiredM8R15S0 15 (by decide) t1063 p116 (by decide +kernel) (by decide +kernel)
lemma q1064 : Good s t1064 := Bundle.recover ready fiveMask_ok wiredM8R24S0 10 (by decide) t1064 p78 (by decide +kernel) (by decide +kernel)
lemma q1065 : Good s t1065 := shift hs t1065 1100585402400 0xbde0074e50008000f8c0057d70005000ce50057fa001c000fb000583a0009000d1800585e001200196c00323f00150017a3003192000a00223b003290000f001d610031f400180021c2003202000d001d90003204001a001d660032a90007001d0600321e00050018b000324800020021e70033330016001e590032ea000d001d710033b6000d0036930016ab00180034020012d8001700322500130d000f003a920017b8000900376b0013d1001300372a0017f600130037370017f4001b0034920013bb00130034820018260014003a8e00235e000500378a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p137 : Good s v137 := Short.verify (d:=stride) hs stream_ok v137 [(0x330fb59e0dd839cec286adee27ef06c18c3b44a5581370000000000000000000000000,group5), (0x16a0000000000000000000000000000000000000000000000000000000000000,group6), (0x681200000000000000000000000000,group11), (0xefb5eb50cde4836bfa182bf2f741565cde56509609a77aa815df8090000000000000000000000000,group13), (0x532db5834c495171db1752c2c83ae02e2afc4a84292dd604433b8a1aaef47a9d67bc1d65ef1025e9,group14), (0xc01062e2c53114f61dece662b43a0112bbdd725995e99ae21a33b20980080700002800002c000000,group15), (0x1c000140002c0000080e0040000062c816ccc55a3b4bd4d35ea20921d745cfbcb2b209f3a2c7852,group16), (0x1ba13d9977768d148fd974244879698ddce25b45ae93bde6551a32298000cc800002800000000000,group17)] (Packet.join (Packet.add 16 q1063 (Packet.add 15 q1064 (Packet.add 24 q1058 (Packet.add 19 q1059 (Packet.add 6 q1065 (Packet.add 26 q1060 (Packet.add 13 q1061 (Packet.add 14 q1017 (Packet.add 3 q1018 (Packet.add 4 q1019 (Packet.add 27 q1021 (Packet.add 9 q1062 (Packet.add 18 q1022 (Packet.add 30 q1023 (Packet.add 15 q1024 (Packet.add 11 q1025 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 28 q1026 (Packet.add 17 q1027 (Packet.add 26 q1028 (Packet.add 13 q1029 (Packet.add 2 q1030 (Packet.add 7 q1031 (Packet.add 24 q1032 (Packet.add 18 q1033 (Packet.add 8 q1034 (Packet.add 15 q1035 (Packet.add 28 q1036 (Packet.add 18 q1037 (Packet.add 12 q1039 (Packet.add 3 q1040 (Packet.add 17 q1041 (Packet.add 27 q1042 (partial_zero s))))))))))))))))) (Packet.add 18 q1043 (Packet.add 19 q1044 (Packet.add 27 q1045 (Packet.add 25 q1046 (Packet.add 10 q1047 (Packet.add 14 q1048 (Packet.add 20 q1049 (Packet.add 11 q1050 (Packet.add 18 q1051 (Packet.add 27 q1052 (Packet.add 25 q1054 (Packet.add 17 q1055 (Packet.add 7 q1056 (Packet.add 13 p136 (Packet.add 16 p135 (partial_zero s)))))))))))))))))) (by decide +kernel)
lemma q1066 : Good s t1066 := Bundle.recover ready fiveMask_ok wiredM8R15S0 20 (by decide) t1066 p115 (by decide +kernel) (by decide +kernel)
lemma q1067 : Good s t1067 := Bundle.recover ready fiveMask_ok wiredM8R24S0 15 (by decide) t1067 p77 (by decide +kernel) (by decide +kernel)
lemma p138 : Good s v138 := Short.verify (d:=stride) hs stream_ok v138 [(0x49a02b30b015b06b18464c726d2b6043255704dbe56c631a0000000000000000000000000,group5), (0x70400000000000a8000000000000000000000000000000000000000000000000,group6), (0x4c68a00000000000000000000000000,group11), (0xa4ce298a91d7a082e69645e3e80504e065ee70372bd5984404414060000000000000000000000000,group13), (0xc838f302c25ef6db43dba4104b82366435456592991f66b1a15d208b72eced62192f848415402890,group14), (0x1e253cd5a6929f1e32936539c0f7c13f698bf1ae0bb3de9975d28403801503c00010000028000000,group15), (0x5c00054000340000040a81600000a664016b9b10f84188c88784fda79ccdb309661bd765786d107,group16), (0xdf18b725e0dce7850ba1f2925b28d87f4d0cf4f82d22273afa978eaa000087000002000000000280,group17)] (Packet.join (Packet.join (Packet.add 21 q1066 (Packet.add 10 q1067 (Packet.add 30 q1064 (Packet.add 17 q1058 (Packet.add 7 q1059 (Packet.add 22 q1065 (Packet.add 1 q1060 (Packet.add 29 q1061 (Packet.add 21 q1017 (Packet.add 13 q1018 (Packet.add 27 q1019 (Packet.add 20 q1020 (Packet.add 26 q1021 (Packet.add 1 q1062 (Packet.add 27 q1022 (Packet.add 17 q1023 (partial_zero s))))))))))))))))) (Packet.add 20 q1024 (Packet.add 29 q1025 (Packet.add 21 q1026 (Packet.add 24 q1027 (Packet.add 8 q1028 (Packet.add 14 q1029 (Packet.add 5 q1030 (Packet.add 25 q1031 (Packet.add 19 q1032 (Packet.add 15 q1033 (Packet.add 26 q1034 (Packet.add 15 q1035 (Packet.add 9 q1036 (Packet.add 25 q1037 (Packet.add 11 q1038 (Packet.add 14 q1039 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 23 q1040 (Packet.add 20 q1041 (Packet.add 26 q1042 (Packet.add 11 q1043 (Packet.add 25 q1044 (Packet.add 1 q1045 (Packet.add 19 q1046 (Packet.add 17 q1047 (Packet.add 27 q1048 (Packet.add 24 q1049 (Packet.add 11 q1050 (Packet.add 19 q1051 (Packet.add 18 q1052 (Packet.add 27 q1053 (Packet.add 2 q1055 (Packet.add 2 q1056 (partial_zero s))))))))))))))))) (Packet.add 19 p136 (Packet.add 22 p135 (Packet.add 29 p137 (partial_zero s)))))) (by decide +kernel)
lemma q1068 : Good s t1068 := Bundle.recover ready fiveMask_ok wiredM8R15S0 25 (by decide) t1068 p114 (by decide +kernel) (by decide +kernel)
lemma q1069 : Good s t1069 := Bundle.recover ready fiveMask_ok wiredM8R24S0 20 (by decide) t1069 p76 (by decide +kernel) (by decide +kernel)
lemma p139 : Good s v139 := Short.verify (d:=stride) hs stream_ok v139 [(0x110900ddd6579c4a5625be681f709060272e1a6e78259c8eb90000000000000000000000000,group5), (0x72400000000000d0000000000000000000000000000000000000000000000000,group6), (0xae874200000000000000000000000000,group11), (0xeba45c3a7ee8f66bfb9dea4c2c753a234bae71623d83cd381ae800b0000000000000000000000000,group13), (0xe267c601c66b79bc2f8d308dca30b8cd9b5240f349c18026550079397092f1d688cb6fed53009000,group14), (0x4ce99a8a8d07b9c0a35ca9f27bd7b1c4147b5f5b09858bd7462dac05801d03800000000016000000,group15), (0x38000180007800000e0081200001461f7685db9dd2dba9fa114eda05ccf8a504104443432e14940,group16), (0xb410a0de28ba18f198b6019f7bad14cb5c6db1ebbc44fd2516859889800025800002000000000240,group17)] (Packet.join (Packet.join (Packet.add 19 q1068 (Packet.add 12 q1069 (Packet.add 13 q1067 (Packet.add 8 q1064 (Packet.add 14 q1058 (Packet.add 10 q1059 (Packet.add 23 q1065 (Packet.add 5 q1060 (Packet.add 1 q1061 (Packet.add 26 q1017 (Packet.add 11 q1018 (Packet.add 30 q1019 (Packet.add 27 q1020 (Packet.add 19 q1021 (Packet.add 21 q1062 (Packet.add 17 q1022 (partial_zero s))))))))))))))))) (Packet.add 11 q1023 (Packet.add 16 q1024 (Packet.add 23 q1025 (Packet.add 28 q1026 (Packet.add 28 q1027 (Packet.add 28 q1028 (Packet.add 5 q1029 (Packet.add 23 q1030 (Packet.add 24 q1031 (Packet.add 5 q1032 (Packet.add 20 q1033 (Packet.add 29 q1035 (Packet.add 17 q1036 (Packet.add 8 q1037 (Packet.add 20 q1038 (Packet.add 19 q1039 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 29 q1040 (Packet.add 22 q1041 (Packet.add 22 q1042 (Packet.add 24 q1043 (Packet.add 22 q1044 (Packet.add 15 q1045 (Packet.add 9 q1046 (Packet.add 3 q1047 (Packet.add 8 q1048 (Packet.add 9 q1049 (Packet.add 21 q1050 (Packet.add 2 q1051 (Packet.add 26 q1053 (Packet.add 16 q1054 (Packet.add 2 q1055 (Packet.add 22 q1056 (partial_zero s))))))))))))))))) (Packet.add 26 p136 (Packet.add 26 p135 (Packet.add 22 p137 (Packet.add 7 p138 (partial_zero s))))))) (by decide +kernel)
lemma q1070 : Good s t1070 := Bundle.recover ready fiveMask_ok wiredM8R15S0 30 (by decide) t1070 p113 (by decide +kernel) (by decide +kernel)
lemma q1071 : Good s t1071 := Bundle.recover ready fiveMask_ok wiredM8R24S0 25 (by decide) t1071 p75 (by decide +kernel) (by decide +kernel)
lemma p140 : Good s v140 := Short.verify (d:=stride) hs stream_ok v140 [(0x107b085276cef34d756025c9d93e5cd50ed68c6d6a3dcdb86c0000000000000000000000000,group5), (0x280000000000040000000000000000000000000000000000000000000000000,group6), (0x2f31cac00000000000000000000000000,group11), (0xebf571e1a741c1042e9e42a39c991b6c5d1a8301e5bcbd8c067b4040000000000000000000000000,group13), (0x1d89630025d667dd2df64923d34b1011e79814a04ca2d182554dbd5adda57e19a8d256c9419dc8ca,group14), (0xbace6ceb1b9bdd350709169e84eebc4c896e354e5bd7e6b6fe45240800120740006000002a000000,group15), (0x14000400002800001008034000013c7250b9da9ba1e87e371b1947aa357ca48096823f20c79335e,group16), (0x1d4182c88d1f868b86293acc9f4224de9c4cbe77dceaf995e4162c86800092000002200000000300,group17)] (Packet.join (Packet.join (Packet.add 23 q1070 (Packet.add 8 q1071 (Packet.add 30 q1069 (Packet.add 10 q1067 (Packet.add 20 q1064 (Packet.add 30 q1058 (Packet.add 9 q1059 (Packet.add 16 q1065 (Packet.add 2 q1060 (Packet.add 28 q1061 (Packet.add 10 q1017 (Packet.add 19 q1018 (Packet.add 1 q1019 (Packet.add 15 q1020 (Packet.add 15 q1021 (Packet.add 2 q1062 (partial_zero s))))))))))))))))) (Packet.add 17 q1022 (Packet.add 2 q1023 (Packet.add 12 q1024 (Packet.add 27 q1025 (Packet.add 24 q1026 (Packet.add 5 q1027 (Packet.add 25 q1028 (Packet.add 27 q1029 (Packet.add 12 q1030 (Packet.add 17 q1031 (Packet.add 5 q1033 (Packet.add 26 q1034 (Packet.add 20 q1035 (Packet.add 18 q1036 (Packet.add 14 q1038 (Packet.add 15 q1039 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 30 q1040 (Packet.add 16 q1041 (Packet.add 5 q1042 (Packet.add 13 q1043 (Packet.add 13 q1044 (Packet.add 12 q1045 (Packet.add 24 q1046 (Packet.add 17 q1047 (Packet.add 21 q1048 (Packet.add 12 q1049 (Packet.add 19 q1050 (Packet.add 20 q1051 (Packet.add 11 q1052 (Packet.add 6 q1053 (Packet.add 19 q1054 (Packet.add 21 q1056 (partial_zero s))))))))))))))))) (Packet.add 7 p136 (Packet.add 10 p137 (Packet.add 1 p138 (Packet.add 13 p139 (partial_zero s))))))) (by decide +kernel)
lemma q1072 : Good s t1072 := Bundle.recover ready fiveMask_ok wiredM8R15S0 35 (by decide) t1072 p112 (by decide +kernel) (by decide +kernel)
lemma q1073 : Good s t1073 := Bundle.recover ready fiveMask_ok wiredM8R24S0 30 (by decide) t1073 p74 (by decide +kernel) (by decide +kernel)
lemma p141 : Good s v141 := Short.verify (d:=stride) hs stream_ok v141 [(0x92b7e55609a0eab210a46f4af712d61923a6185523a83331d69f4cf0000000000000000000000000,group5), (0x66400000000000a80000000000000000000001a5c91262d85c36b4326ee9500d,group6), (0x471b1de152f9600000000000000000000000000,group11), (0x52e84a0a801b3917e97806df03bd6a68405aa5c6018a05e013e440b0000000000000000000000000,group13), (0x3c052c0067d12d96c69a6a65289e490796e9aa3e2db3846b642866c6154c5d91c182a3a2d8f73507,group14), (0x75347b2aa6d60b752a1d732cecedd62919a69543a507d75d9a20e20a001b01c0004800001a000000,group15), (0x800070000240000160900a0000026c1255854c2af163f115e12233576fb1f684fb1ddb7d702fb4,group16), (0xcc47684a150345de5224a85f112f569ae4c464f2cc298c3b2e21f97c8000428000016000000002a0,group17)] (Packet.join (Packet.join (Packet.add 16 q1072 (Packet.add 15 q1073 (Packet.add 2 q1071 (Packet.add 27 q1069 (Packet.add 11 q1067 (Packet.add 21 q1064 (Packet.add 4 q1058 (Packet.add 18 q1059 (Packet.add 29 q1065 (Packet.add 15 q1060 (Packet.add 5 q1061 (Packet.add 20 q1017 (Packet.add 30 q1018 (Packet.add 18 q1019 (Packet.add 13 q1020 (Packet.add 11 q1021 (partial_zero s))))))))))))))))) (Packet.add 25 q1062 (Packet.add 20 q1022 (Packet.add 14 q1023 (Packet.add 21 q1024 (Packet.add 18 q1025 (Packet.add 18 q1026 (Packet.add 6 q1027 (Packet.add 4 q1028 (Packet.add 7 q1029 (Packet.add 1 q1030 (Packet.add 1 q1031 (Packet.add 17 q1032 (Packet.add 22 q1033 (Packet.add 28 q1034 (Packet.add 6 q1035 (Packet.add 10 q1036 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 20 q1037 (Packet.add 4 q1038 (Packet.add 6 q1039 (Packet.add 15 q1040 (Packet.add 21 q1041 (Packet.add 13 q1042 (Packet.add 24 q1043 (Packet.add 22 q1044 (Packet.add 13 q1045 (Packet.add 21 q1046 (Packet.add 16 q1047 (Packet.add 28 q1048 (Packet.add 29 q1049 (Packet.add 24 q1050 (Packet.add 16 q1051 (Packet.add 22 q1052 (partial_zero s))))))))))))))))) (Packet.add 7 q1053 (Packet.add 7 q1054 (Packet.add 3 q1055 (Packet.add 22 q1056 (Packet.add 22 p136 (Packet.add 1 p135 (Packet.add 14 p137 (Packet.add 29 p138 (Packet.add 24 p139 (Packet.add 26 p140 (partial_zero s))))))))))))) (by decide +kernel)
def cells18 : List ℕ := [rawCell1152, rawCell1153, rawCell1154, rawCell1155, rawCell1156, rawCell1157, rawCell1158, rawCell1159, rawCell1160, rawCell1161, rawCell1162, rawCell1163, rawCell1164, rawCell1165, rawCell1166, rawCell1167, rawCell1168, rawCell1169, rawCell1170, rawCell1171, rawCell1172, rawCell1173, rawCell1174, rawCell1175, rawCell1176, rawCell1177, rawCell1178, rawCell1179, rawCell1180, rawCell1181, rawCell1182, rawCell1183, rawCell1184, rawCell1185, rawCell1186, rawCell1187, rawCell1188, rawCell1189, rawCell1190, rawCell1191, rawCell1192, rawCell1193, rawCell1194, rawCell1195, rawCell1196, rawCell1197, rawCell1198, rawCell1199, rawCell1200, rawCell1201, rawCell1202, rawCell1203, rawCell1204, rawCell1205, rawCell1206, rawCell1207, rawCell1208, rawCell1209, rawCell1210, rawCell1211, rawCell1212, rawCell1213, rawCell1214, rawCell1215]
def group18 : Short.Bucket s stream stride := ⟨cells18,by decide +kernel,directPush (x:=rawCell1152) (by decide +kernel) q1017 (directPush (x:=rawCell1153) (by decide +kernel) q1018 (directPush (x:=rawCell1154) (by decide +kernel) q1019 (directPush (x:=rawCell1155) (by decide +kernel) q1020 (directPush (x:=rawCell1156) (by decide +kernel) q1021 (directPush (x:=rawCell1157) (by decide +kernel) q1022 (directPush (x:=rawCell1158) (by decide +kernel) q1023 (directPush (x:=rawCell1159) (by decide +kernel) q1024 (directPush (x:=rawCell1160) (by decide +kernel) q1025 (directPush (x:=rawCell1161) (by decide +kernel) q1026 (directPush (x:=rawCell1162) (by decide +kernel) q1027 (directPush (x:=rawCell1163) (by decide +kernel) q1028 (directPush (x:=rawCell1164) (by decide +kernel) q1029 (directPush (x:=rawCell1165) (by decide +kernel) q1030 (directPush (x:=rawCell1166) (by decide +kernel) q1031 (directPush (x:=rawCell1167) (by decide +kernel) q1032 (directPush (x:=rawCell1168) (by decide +kernel) q1033 (directPush (x:=rawCell1169) (by decide +kernel) q1034 (directPush (x:=rawCell1170) (by decide +kernel) q1035 (directPush (x:=rawCell1171) (by decide +kernel) q1036 (directPush (x:=rawCell1172) (by decide +kernel) q1037 (directPush (x:=rawCell1173) (by decide +kernel) q1038 (directPush (x:=rawCell1174) (by decide +kernel) q1039 (directPush (x:=rawCell1175) (by decide +kernel) q1040 (directPush (x:=rawCell1176) (by decide +kernel) q1041 (directPush (x:=rawCell1177) (by decide +kernel) q1042 (directPush (x:=rawCell1178) (by decide +kernel) q1043 (directPush (x:=rawCell1179) (by decide +kernel) q1044 (directPush (x:=rawCell1180) (by decide +kernel) q1045 (directPush (x:=rawCell1181) (by decide +kernel) q1046 (directPush (x:=rawCell1182) (by decide +kernel) q1047 (directPush (x:=rawCell1183) (by decide +kernel) q1048 (directPush (x:=rawCell1184) (by decide +kernel) q1049 (directPush (x:=rawCell1185) (by decide +kernel) q1050 (directPush (x:=rawCell1186) (by decide +kernel) q1051 (directPush (x:=rawCell1187) (by decide +kernel) q1052 (directPush (x:=rawCell1188) (by decide +kernel) q1053 (directPush (x:=rawCell1189) (by decide +kernel) q1054 (directPush (x:=rawCell1190) (by decide +kernel) q1055 (directPush (x:=rawCell1191) (by decide +kernel) q1056 (directPush (x:=rawCell1192) (by decide +kernel) p135 (directPush (x:=rawCell1193) (by decide +kernel) q1057 (directPush (x:=rawCell1194) (by decide +kernel) q1058 (directPush (x:=rawCell1195) (by decide +kernel) q1059 (directPush (x:=rawCell1196) (by decide +kernel) q1060 (directPush (x:=rawCell1197) (by decide +kernel) q1061 (directPush (x:=rawCell1198) (by decide +kernel) q1062 (directPush (x:=rawCell1199) (by decide +kernel) p136 (directPush (x:=rawCell1200) (by decide +kernel) q1063 (directPush (x:=rawCell1201) (by decide +kernel) q1064 (directPush (x:=rawCell1202) (by decide +kernel) q1065 (directPush (x:=rawCell1203) (by decide +kernel) p137 (directPush (x:=rawCell1204) (by decide +kernel) q1066 (directPush (x:=rawCell1205) (by decide +kernel) q1067 (directPush (x:=rawCell1206) (by decide +kernel) p138 (directPush (x:=rawCell1207) (by decide +kernel) q1068 (directPush (x:=rawCell1208) (by decide +kernel) q1069 (directPush (x:=rawCell1209) (by decide +kernel) p139 (directPush (x:=rawCell1210) (by decide +kernel) q1070 (directPush (x:=rawCell1211) (by decide +kernel) q1071 (directPush (x:=rawCell1212) (by decide +kernel) p140 (directPush (x:=rawCell1213) (by decide +kernel) q1072 (directPush (x:=rawCell1214) (by decide +kernel) q1073 (directPush (x:=rawCell1215) (by decide +kernel) p141 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1074 : Good s t1074 := Bundle.recover ready fiveMask_ok wiredM8R15S0 40 (by decide) t1074 p111 (by decide +kernel) (by decide +kernel)
lemma q1075 : Good s t1075 := Bundle.recover ready fiveMask_ok wiredM8R24S0 35 (by decide) t1075 p73 (by decide +kernel) (by decide +kernel)
lemma p142 : Good s v142 := Short.verify (d:=stride) hs stream_ok v142 [(0xe1eafe98335976e6d1e90470b41ea755e97f70e058c0f1b09bd2fba0000000000000000000000000,group5), (0x44a00000000000200000000000000000000031a30a0e1a0eb3d36ba43a1f77b9,group6), (0xc9178c0c50cf3200000000000000000000000000,group11), (0xd02b7c59cbbeef9ad67e733266e7d722db37b122265020ec0df00040000000000000000000000000,group13), (0x89958d827b6ddcbf37391f5d6e0fd805263f12a1039d1c86ca178ad9338dd3e27125be34d51389d9,group14), (0x3f1622338b378702aecc68e96a1ef09a20c2d8814414a831da028804801905c0006000003c000000,group15), (0x300004c000300000260e0180000181de433efce1a543ae91095b4d6f955b72443a9fd60106100d4,group16), (0x9c77272cf22083de62e88df5006251edf023f548332fda3e6df4cfa00000dac00000e00000000320,group17), (0x69802e0202013c00c3a0ea33e2a0189f9cd90b201e64461e09e9a8438ca6a9b247bc8f65cb0b6193,group18)] (Packet.add 24 q1074 (Packet.add 7 q1075 (partial_zero s))) (by decide +kernel)
lemma q1076 : Good s t1076 := Bundle.recover ready fiveMask_ok wiredM8R15S0 45 (by decide) t1076 p110 (by decide +kernel) (by decide +kernel)
lemma q1077 : Good s t1077 := Bundle.recover ready fiveMask_ok wiredM8R24S0 40 (by decide) t1077 p72 (by decide +kernel) (by decide +kernel)
lemma q1078 : Good s t1078 := shift hs t1078 1099548327936 0x14820074e500030022590057d7000e00231200583a001900239f00585e0013003ded0031a5001a0037bb003202001a0037f00032040015003b60003333001a0038660032ea0001003bb00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p143 : Good s v143 := Short.verify (d:=stride) hs stream_ok v143 [(0x43b2faae077f831e915d2b6321c6c2ed002ef721c8792c218468f290000000000000000000000000,group5), (0x71400000000011080096bab9161e8123598ecabb69f862c735154eb48a9923c9,group6), (0xa257147ef436422800000000000000000000000000,group11), (0xa7924a604dcb9caa494fca1c43ed07f29c330724030b054c0dbcc070000000000000000000000000,group13), (0xbcae8d009cee654d097bf3b052126bd563554cfd3eb9e3e21e1bed0f0efc94a23bcb8cf41a035074,group14), (0x54e5b648feb4a9cdc60c7a842adfb564573a25d48362ac25440c280c800f06800064000032000000,group15), (0x2000044000400000180902600001b428486588b00879d5d2d10e8048a8db4a9144803659aae34d9,group16), (0x7e4ad9a4855ea814adee64734eb4cc6a1729a454b3f00a2dfe12407300007d000002000000000320,group17), (0xb5c114835105e00c5480466b46b0116284de3c2a6ea15e4d0f814b76822f7c7a5693139a6e11ec95,group18)] (Packet.add 10 q1076 (Packet.add 21 q1077 (Packet.add 28 q1078 (Packet.add 5 q1075 (Packet.add 17 p142 (partial_zero s)))))) (by decide +kernel)
lemma q1079 : Good s t1079 := Bundle.recover ready fiveMask_ok wiredM8R12S0 0 (by decide) t1079 p118 (by decide +kernel) (by decide +kernel)
lemma q1080 : Good s t1080 := Bundle.recover ready fiveMask_ok wiredM8R24S0 45 (by decide) t1080 p50 (by decide +kernel) (by decide +kernel)
lemma q1081 : Good s t1081 := Bundle.recover ready fiveMask_ok wiredM8R24S0 50 (by decide) t1081 p51 (by decide +kernel) (by decide +kernel)
lemma q1082 : Good s t1082 := Bundle.recover ready fiveMask_ok wiredM8R24S0 55 (by decide) t1082 p52 (by decide +kernel) (by decide +kernel)
lemma p144 : Good s v144 := Short.verify (d:=stride) hs stream_ok v144 [(0xe280e00780605f5a0440fb82c8f00000eb47b7299146ebad585ebc0006800000000000000000,packedGroup3), (0xc0aaf628066800011261078800000001000000000000003a40702600000b002000140000080d2412,group4), (0xb52842d53174dc7cb950a8a1b5ce6ef32d5f22eee8f89ecc983a67824c159001ebae537ac4905b5a,group5), (0xde80e822000000000000000000000e0100000000000000000000074b682098a6f7a6895cf2cfaf9,group6), (0xd74d686148d3f2ccab1d000000380000060020009b61b5815c,group7), (0xc8160000000000400c020024800000000000000000000,group9), (0x2800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xcf162a9898bc3a00000000000058000000000000,group11), (0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000,group18)] (Packet.add 3 q1079 (Packet.add 28 q1080 (Packet.add 1 q1081 (Packet.add 30 q1082 (Packet.add 1 p142 (partial_zero s)))))) (by decide +kernel)
lemma q1083 : Good s t1083 := Bundle.recover ready fiveMask_ok wiredM8R12S0 5 (by decide) t1083 p117 (by decide +kernel) (by decide +kernel)
lemma q1084 : Good s t1084 := Bundle.recover ready fiveMask_ok wiredM8R24S1 0 (by decide) t1084 p49 (by decide +kernel) (by decide +kernel)
lemma p145 : Good s v145 := Short.verify (d:=stride) hs stream_ok v145 [(0x100f00100ea8030178802802c0198380002cb3710a8b6256a3e0c8c240004000000000000000000,packedGroup3), (0x172c393992c824061254062c00028002000000000014003900682a0000090014003800002a02c414,group4), (0x543a4603ac38a2191f8750b663e2d26c9bbedb4b46f800d60ac59870ec0200005978c8d024c012e6,group5), (0xcab6028140000000000000000000071001495c50e3b8d98909195cb5c4e82ba9842285a7710bf1de,group6), (0x3582ba70d3bb8fdea48300000018000006004c00b3384e61f4,group7), (0xf0160000000001302007002f000000000000000000000,group9), (0xb800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xc6e9424bbbd916e000000000000008000000000000,group11), (0x98000000000000000000000000000000000000000000000000000000000000000000000000000000,group18)] (Packet.add 29 q1083 (Packet.add 2 q1084 (Packet.add 16 q1080 (Packet.add 2 q1082 (Packet.add 23 p142 (Packet.add 8 p144 (Packet.add 19 p143 (partial_zero s)))))))) (by decide +kernel)
lemma q1085 : Good s t1085 := Bundle.recover ready fiveMask_ok wiredM8R12S0 10 (by decide) t1085 p116 (by decide +kernel) (by decide +kernel)
lemma q1086 : Good s t1086 := Bundle.recover ready fiveMask_ok wiredM8R24S1 5 (by decide) t1086 p48 (by decide +kernel) (by decide +kernel)
lemma p146 : Good s v146 := Short.verify (d:=stride) hs stream_ok v146 [(0x3c19882c05a80e0574e01013482bcf00007ceb68b2aa5d09b3ca3d08c0000c00000000000000000,packedGroup3), (0x9e881c5513701607b9ea07020000a00680000000000e0050a0380a0000190010005c00000a09681a,group4), (0xd533401a8b1c6810efabf2cc68299a22eea1dcf286dfadc767f31e19840d4001278829d6c4602a6a,group5), (0x896809336000400a0000ac40000332180f3460c2b2c12bdd924807b24798df3cb008b81cc10ebf73,group6), (0x50a028410718e601e299000000241e06480e6c1aa3d4467112,group7), (0xc0260000000000203c08002c400000000000000000000,group9), (0xb000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x11e6d7398caa2a58a00000000000034000000000000,group11), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000,group18)] (Packet.add 22 q1085 (Packet.add 9 q1086 (Packet.add 24 q1084 (Packet.add 21 q1080 (Packet.add 27 q1081 (Packet.add 18 q1082 (Packet.add 18 p142 (Packet.add 16 p143 (Packet.add 19 p145 (partial_zero s)))))))))) (by decide +kernel)
lemma q1087 : Good s t1087 := Bundle.recover ready fiveMask_ok wiredM8R12S0 15 (by decide) t1087 p115 (by decide +kernel) (by decide +kernel)
lemma q1088 : Good s t1088 := Bundle.recover ready fiveMask_ok wiredM8R24S1 10 (by decide) t1088 p47 (by decide +kernel) (by decide +kernel)
lemma p147 : Good s v147 := Short.verify (d:=stride) hs stream_ok v147 [(0xc165036080c1b000eb05419e80686800064ddc62503115a93a54dec80004800000000000000000,packedGroup3), (0x59e9e2a6ab10380c05440010000100000000000000220010a0b020000003001e00400000180d7804,group4), (0x1dd24614db4df1b5e4dcbb7c2ca1c4eab439f2a4a919198dd762cd3a4c0a8801bbb649418040184c,group5), (0x36560f700000000a800038c00002843829a7542dad803e1912b19b6d98153cd6548da57c845248ce,group6), (0x949d937555763bd47465000000780b044a03e80aaf4feb1463,group7), (0x58160000000001605c01002b600000000000000000000,group9), (0xb000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x215881a4bd44cda3c0000000000004c000000000000,group11), (0xc8000000000000000000000000000000000000000000000000000000000000000000000000000000,group18)] (Packet.add 6 q1087 (Packet.add 25 q1088 (Packet.add 7 q1086 (Packet.add 3 q1084 (Packet.add 21 q1080 (Packet.add 29 q1081 (Packet.add 18 q1082 (Packet.add 17 p142 (Packet.add 13 p144 (Packet.add 14 p143 (Packet.add 2 p145 (Packet.add 29 p146 (partial_zero s))))))))))))) (by decide +kernel)
lemma q1089 : Good s t1089 := Bundle.recover ready fiveMask_ok wiredM8R12S0 20 (by decide) t1089 p114 (by decide +kernel) (by decide +kernel)
lemma q1090 : Good s t1090 := Bundle.recover ready fiveMask_ok wiredM8R24S1 15 (by decide) t1090 p44 (by decide +kernel) (by decide +kernel)
lemma q1091 : Good s t1091 := shift hs t1091 67108864 0x324e0074e5000300160b0057d7000e00166100583a001900163700585e00130014e40031a5001a001550003202001a00156c0032040015001a62003333001a00158f0032ea00010019930033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1092 : Good s t1092 := shift hs t1092 67108865 0x16370074e5000300156c0057d7000e00158f00583a001900199300585e00130019b70031a5001a001abb003202001a001f640032040015001f73003333001a001f6a0032ea00010023530033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1093 : Good s t1093 := shift hs t1093 67108866 0x19930074e50003001f640057d7000e001f6a00583a001900235300585e0013002d600031a5001a002de7003202001a002fcb0032040015002fe8003333001a0030280032ea00010031800033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1094 : Good s t1094 := shift hs t1094 67108897 0x158f0074e50003001abb0057d7000e001f7300583a0019001f6a00585e0013002a6a0031a5001a002ddc003202001a002de7003204001500300a003333001a002fe80032ea00010030280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1095 : Good s t1095 := shift hs t1095 67108896 0x16610074e500030015500057d7000e001a6200583a001900158f00585e001300196a0031a5001a001eba003202001a001abb003204001500233a003333001a001f730032ea0001001f6a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1096 : Good s t1096 := shift hs t1096 67108928 0x1a620074e50003001eba0057d7000e00233a00583a0019001f7300585e0013002d430031a5001a002fb6003202001a002ddc003204001500313f003333001a00300a0032ea0001002fe80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1097 : Good s t1097 := shift hs t1097 33554432 0x587b0074e500080031a80057d700050031920057fa001c0031cd00583a00090031ba00585e0012000f1300323f00150015fc003192000a001561003290000f0011920031f400180011c0003202000d001198003204001a00161c0032a9000700118700321e00050011af00324800020015b400333300160012180032ea000d0015dc0033b6000d0013a70016ab001800104f0012d8001700108000130d000f0014810017b800090011080013d100130014da0017f600130015020017f4001b0011230013bb001300153a001826001400197800235e0005001560001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1098 : Good s t1098 := shift hs t1098 67108864 0x324e0074e5000800160b0057d700050015fc0057fa001c00166100583a000900163700585e001200124300323f0015001aa2003192000a0019c5003290000f0015ee0031f40018001550003202000d00156c003204001a00196e0032a900070015bf00321e00050015830032480002001a62003333001600158f0032ea000d0019930033b6000d001dfb0016ab001800196a0012d800170019b700130d000f001eba0017b80009001abb0013d10013001f640017f60013001ea90017f4001b001aaf0013bb0013001f3f001826001400233a00235e0005001f73001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1099 : Good s t1099 := shift hs t1099 67108896 0x16610074e500080015500057d700050015bf0057fa001c001a6200583a000900158f00585e0012001a4900323f0015001f90003192000a001ea5003290000f001a250031f40018001eba003202000d001abb003204001a001e990032a90007001ea900321e0005001aaf003248000200233a0033330016001f730032ea000d001f6a0033b6000d002d300016ab0018002d430012d80017002a6a00130d000f002fb60017b80009002ddc0013d10013002de70017f60013002fad0017f4001b002ded0013bb0013002dec001826001400313f00235e000500300a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1100 : Good s t1100 := shift hs t1100 33554432 0x324e00587b00100031a80057d7000a0031920057fa00180031cd00583a00170031ba00585e000a000cec00349f0007000f1300323f00120015920031ac001d00160b0031a800030015fc00319200120016610031cd00090016370031ba00120010ee0031a6001800110f0031a5000d0011880031db00190011580031f90002001561003290001e0011920031f4000f0011c00032020016001198003204001000161c0032a9000300118700321e000d0011af00324800180015b400333300080012180032ea000d0015dc0033b6001d0013a70016ab000600103100127c000300105b0012fc000600104f0012d8001200108000130d001700143d001a5b00090010d30015e2001b0014db001a8900020011080013d100020014da0017f6000b0015020017f400010011230013bb000300153a001826000b00197800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1101 : Good s t1101 := shift hs t1101 67108864 0x1b9900587b001000160b0057d7000a0015fc0057fa001800166100583a001700163700585e000a000fe900349f000700124300323f0012001a030031ac001d001a500031a80003001aa20031920012001ad10031cd0009001b740031ba001200148b0031a600180014e40031a5000d0015210031db00190014f50031f900020019c5003290001e0015ee0031f4000f001550003202001600156c003204001000196e0032a900030015bf00321e000d0015830032480018001a62003333000800158f0032ea000d0019930033b6001d001dfb0016ab000600198100127c00030019b80012fc000600196a0012d800120019b700130d0017001e6d001a5b0009001a1c0015e2001b001ed8001a890002001abb0013d10002001f640017f6000b001ea90017f40001001aaf0013bb0003001f3f001826000b00233a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1102 : Good s t1102 := shift hs t1102 67108896 0x1ad100587b00100015500057d7000a0015bf0057fa0018001a6200583a001700158f00585e000a0015cd00349f0007001a4900323f0012001f510031ac001d001f8a0031a80003001f9000319200120023c80031cd00090020100031ba00120019810031a6001800196a0031a5000d001e6d0031db0019001a1c0031f90002001ea5003290001e001a250031f4000f001eba0032020016001abb0032040010001e990032a90003001ea900321e000d001aaf003248001800233a0033330008001f730032ea000d001f6a0033b6001d002d300016ab0006002d1400127c0003002aeb0012fc0006002d430012d80012002a6a00130d0017002f78001a5b0009002d8d0015e2001b002d9f001a890002002ddc0013d10002002de70017f6000b002fad0017f40001002ded0013bb0003002dec001826000b00313f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1103 : Good s t1103 := shift hs t1103 67109889 0x15830074e50003001a7e0057d7000e001aaf00583a0019001f3f00585e0013002d580031a5001a002ab7003202001a002dbc0032040015002ded003333001a002dec0032ea0001002fde0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1104 : Good s t1104 := shift hs t1104 67109920 0x15bf0074e50003001a250057d7000e001ea900583a0019001aaf00585e0013002d440031a5001a002d9d003202001a002ab70032040015002fad003333001a002ded0032ea0001002dec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1105 : Good s t1105 := shift hs t1105 67109888 0x15fc0074e500080015ee0057d7000500196e0057fa001c0015bf00583a000900158300585e001200160500323f00150023cf003192000a001ef0003290000f001eb60031f40018001a25003202000d001a7e003204001a0023590032a90007001e9900321e0005001f160032480002001ea90033330016001aaf0032ea000d001f3f0033b6000d002cf50016ab0018002d440012d80017002d5800130d000f002d9d0017b80009002ab70013d10013002dbc0017f60013002fcf0017f4001b002dd40013bb0013002fc00018260014002fad00235e0005002ded001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1106 : Good s t1106 := shift hs t1106 67109888 0x1aa200587b00100015ee0057d7000a00196e0057fa00180015bf00583a001700158300585e000a0011f400349f000700160500323f0012001f270031ac001d001f570031a800030023cf0031920012001f900031cd0009001f930031ba00120019440031a60018001e0d0031a5000d00196a0031db00190019b70031f90002001ef0003290001e001eb60031f4000f001a250032020016001a7e00320400100023590032a90003001e9900321e000d001f160032480018001ea90033330008001aaf0032ea000d001f3f0033b6001d002cf50016ab0006002a0a00127c00030029fa0012fc0006002d440012d80012002d5800130d0017002d43001a5b0009002a6a0015e2001b002d60001a890002002ab70013d10002002dbc0017f6000b002fcf0017f40001002dd40013bb0003002fc0001826000b002fad00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1107 : Good s t1107 := shift hs t1107 67109888 0x15fc0074e500030015ee0057d7000e0015bf00583a001900158300585e0013001e0d0031a5001a001a25003202001a001a7e0032040015001ea9003333001a001aaf0032ea0001001f3f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1108 : Good s t1108 := shift hs t1108 67110912 0x196e0074e50003001eb60057d7000e001e9900583a0019001f1600585e0013002f6a0031a5001a002d9e003202001a002d780032040015002fcf003333001a002dd40032ea0001002fc00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1109 : Good s t1109 := shift hs t1109 33554432 0x587b0074e500020031ac0057e4001c0031a80057d700040031920057fa001b0031cd00583a00160031ba00585e000d000cec00349f0015000f1300323f000a0015920031ac000a0015fc00319200150010ee0031a600180011880031db00050011580031f9000200156100329000130011920031f400090011c00032020018001198003204001100161c0032a9001400118700321e00020011af003248000c0015b400333300060012180032ea000b0015dc0033b6000b0013a70016ab00070014020016fc001800143d001a5b001b0010d30015e200130014db001a8900140010a100139a00180010fd00139700110014810017b8000e0011080013d1000b0014da0017f6000b0015020017f4001c0011230013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1110 : Good s t1110 := shift hs t1110 67108864 0x324e0074e500020015920057e4001c00160b0057d700040015fc0057fa001b00166100583a001600163700585e000d000fe900349f001500124300323f000a001a030031ac000a001aa2003192001500148b0031a600180015210031db00050014f50031f900020019c500329000130015ee0031f40009001550003202001800156c003204001100196e0032a900140015bf00321e0002001583003248000c001a62003333000600158f0032ea000b0019930033b6000b001dfb0016ab0007001e0d0016fc0018001e6d001a5b001b001a1c0015e20013001ed8001a890014001a2500139a0018001a7e0013970011001eba0017b8000e001abb0013d1000b001f640017f6000b001ea90017f4001c001aaf0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1111 : Good s t1111 := shift hs t1111 67109888 0x15fc0074e500020014e40057e4001c0015ee0057d7000400196e0057fa001b0015bf00583a001600158300585e000d0011f400349f001500160500323f000a001f270031ac000a0023cf00319200150019440031a6001800196a0031db00050019b70031f90002001ef00032900013001eb60031f40009001a250032020018001a7e00320400110023590032a90014001e9900321e0002001f16003248000c001ea90033330006001aaf0032ea000b001f3f0033b6000b002cf50016ab0007002f6a0016fc0018002d43001a5b001b002a6a0015e20013002d60001a890014002d9e00139a0018002d780013970011002d9d0017b8000e002ab70013d1000b002dbc0017f6000b002fcf0017f4001c002dd40013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p148 : Good s v148 := Short.verify (d:=stride) hs stream_ok v148 [(0x4c18a01a03e800047cc06c0fc0091c0000886fa5ee18c9de0047af4280004c00000000000000000,packedGroup3), (0x9c4aa2b5035006078f4d03c40000a0078000000000160056405814000017000400500000220b9c08,group4), (0xc744a18c952936398f86bb525cd911930919b0d47aabebfb4f3a678cb414b000a8864a6a42b07a96,group5), (0x7c28048e4001c0018000aa400002ba1820e919ea6e2c223939e909ea8f070dba5565185eeb074b15,group6), (0x40e4bc04b3a11b20d0705c00cbc1e0624033c15a30e33060f,group7), (0xa81200000000012020000026000000000000000000000,group9), (0x6000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x32b6dd2cd9675c38c00000000000034000000000000,group11), (0x20000000000000000000000000000000000000000000000000000000000000000000000000000000,group18)] (Packet.join (Packet.add 16 q1089 (Packet.add 15 q1090 (Packet.add 24 q1088 (Packet.add 12 q1086 (Packet.add 6 q1084 (Packet.add 24 q1080 (Packet.add 14 q1081 (Packet.add 27 q1082 (Packet.add 26 p142 (Packet.add 13 p144 (Packet.add 23 p143 (Packet.add 12 p145 (Packet.add 15 p146 (Packet.add 23 p147 (Packet.add 3 q1093 (Packet.add 2 q1094 (partial_zero s))))))))))))))))) (Packet.add 22 q1096 (Packet.add 3 q1099 (Packet.add 29 q1102 (Packet.add 20 q1103 (Packet.add 19 q1104 (Packet.add 8 q1105 (Packet.add 10 q1106 (Packet.add 14 q1108 (Packet.add 29 q1111 (partial_zero s))))))))))) (by decide +kernel)
lemma q1112 : Good s t1112 := Bundle.recover ready fiveMask_ok wiredM8R12S0 25 (by decide) t1112 p113 (by decide +kernel) (by decide +kernel)
lemma q1113 : Good s t1113 := Bundle.recover ready fiveMask_ok wiredM8R24S1 20 (by decide) t1113 p43 (by decide +kernel) (by decide +kernel)
lemma q1114 : Good s t1114 := Bundle.recover ready fiveMask_ok wiredM8R15S0 50 (by decide) t1114 p15 (by decide +kernel) (by decide +kernel)
lemma q1115 : Good s t1115 := Bundle.recover ready fiveMask_ok wiredM8R15S0 55 (by decide) t1115 q1114 (by decide +kernel) (by decide +kernel)
lemma p149 : Good s v149 := Short.verify (d:=stride) hs stream_ok v149 [(0x41c280e02d01a0651503818481b6d0000392baaf6d57d7c57236ad8c0006400000000000000000,packedGroup3), (0x26d3e80772c020046a2c0390000100054000000000380001602020000004002e003000002205ec10,group4), (0xd04b713fcef47bd48d1ddabc1ba9f67ea0272e644a819ba61c8b70e41c14d80050195e877a703b3d,group5), (0x7cae09aa4004800780004300000003b011d5b90b6169ecd6895510c7bb491044b12a12de130b27cd,group6), (0xc6f9c8439c2be970405801c00de417024006ac1a86b4d79950,group7), (0x88300000000000b0380c0035600000000000000000000,group9), (0xe000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xaaa02c4c7a4fd2ac0000000000003c000000000000,group11), (0x18000000000000000000000000000000000000000000000000000000000000000000000000000000,group18)] (Packet.join (Packet.add 9 q1112 (Packet.add 22 q1113 (Packet.add 23 q1090 (Packet.add 25 q1088 (Packet.add 12 q1086 (Packet.add 29 q1084 (Packet.add 14 q1080 (Packet.add 17 q1081 (Packet.add 2 q1082 (Packet.add 1 p142 (Packet.add 1 p144 (Packet.add 26 p143 (Packet.add 10 p145 (Packet.add 18 p146 (Packet.add 14 p147 (Packet.add 24 q1093 (partial_zero s))))))))))))))))) (Packet.add 13 q1094 (Packet.add 3 q1096 (Packet.add 7 q1099 (Packet.add 8 q1102 (Packet.add 13 q1103 (Packet.add 10 q1104 (Packet.add 22 q1105 (Packet.add 10 q1106 (Packet.add 8 q1108 (Packet.add 29 q1111 (Packet.add 14 q1115 (Packet.add 25 p148 (partial_zero s)))))))))))))) (by decide +kernel)
lemma q1116 : Good s t1116 := Bundle.recover ready fiveMask_ok wiredM8R12S0 30 (by decide) t1116 p112 (by decide +kernel) (by decide +kernel)
lemma q1117 : Good s t1117 := Bundle.recover ready fiveMask_ok wiredM8R24S1 25 (by decide) t1117 p42 (by decide +kernel) (by decide +kernel)
lemma p150 : Good s v150 := Short.verify (d:=stride) hs stream_ok v150 [(0x6c0b58000f5414005360401d700e8880006d03abb9134cf0c203d512c0001800000000000000000,packedGroup3), (0x7b6e98090930020a8084016a000080064000000000060025e0000a000000000e002c00003a07540d,group4), (0xc671271e5637a6be9d41130ec90db0605dadeebdbe79c903ad9052d1f402a800ff18af75cc901038,group5), (0x96860c61e004000e8000a8400002fb90193809507a4cc3bccb5196695cbc0d4d6ce8a897979f3f7a,group6), (0xc22d0cc998ce9d73e3aa018007c405011806a407d4d6d894d9,group7), (0xb8360000000001801c020033100000000000000000000,group9), (0x6000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x189d2ea13a38d34e20000000000004c000000000000,group11), (0x48000000000000000000000000000000000000000000000000000000000000000000000000000000,group18)] (Packet.join (Packet.add 2 q1116 (Packet.add 29 q1117 (Packet.add 1 q1113 (Packet.add 19 q1090 (Packet.add 4 q1088 (Packet.add 6 q1086 (Packet.add 14 q1084 (Packet.add 6 q1080 (Packet.add 13 q1081 (Packet.add 23 q1082 (Packet.add 14 p142 (Packet.add 17 p144 (Packet.add 30 p143 (Packet.add 23 p145 (Packet.add 25 p146 (Packet.add 1 p147 (partial_zero s))))))))))))))))) (Packet.add 8 q1093 (Packet.add 5 q1094 (Packet.add 10 q1096 (Packet.add 29 q1099 (Packet.add 12 q1102 (Packet.add 7 q1103 (Packet.add 19 q1104 (Packet.add 27 q1105 (Packet.add 7 q1106 (Packet.add 19 q1108 (Packet.add 15 q1111 (Packet.add 1 q1115 (Packet.add 29 p148 (Packet.add 25 p149 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q1118 : Good s t1118 := Bundle.recover ready fiveMask_ok wiredM8R12S0 35 (by decide) t1118 p111 (by decide +kernel) (by decide +kernel)
lemma q1119 : Good s t1119 := Bundle.recover ready fiveMask_ok wiredM8R24S1 30 (by decide) t1119 p41 (by decide +kernel) (by decide +kernel)
lemma q1120 : Good s t1120 := shift hs t1120 67141633 0x156c0074e50003001f090057d7000e001abb00583a0019001f6400585e00130029fa0031a5001a002dc8003202001a002fbb0032040015002ddc003333001a002de70032ea0001002fcb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1121 : Good s t1121 := shift hs t1121 67141664 0x15500074e50003001ea50057d7000e001eba00583a0019001abb00585e0013002a0a0031a5001a002fa1003202001a002dc80032040015002fb6003333001a002ddc0032ea0001002de70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1122 : Good s t1122 := shift hs t1122 67141632 0x160b0074e500080019c50057d700050015ee0057fa001c00155000583a000900156c00585e00120015ff00323f0015001f57003192000a002352003290000f001ef00031f40018001ea5003202000d001f09003204001a001eb60032a90007001a2500321e0005001a7e0032480002001eba0033330016001abb0032ea000d001f640033b6000d002f620016ab0018002a0a0012d800170029fa00130d000f002fa10017b80009002dc80013d10013002fbb0017f60013002d9d0017f4001b002ab70013bb0013002dbc0018260014002fb600235e0005002ddc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1123 : Good s t1123 := shift hs t1123 67141632 0x1a5000587b00100019c50057d7000a0015ee0057fa001800155000583a001700156c00585e000a00117600349f00070015ff00323f0012001ef60031ac001d0023f10031a80003001f570031920012001f8a0031cd0009001f980031ba0012001df40031a600180019440031a5000d0019810031db00190019b80031f90002002352003290001e001ef00031f4000f001ea50032020016001f090032040010001eb60032a90003001a2500321e000d001a7e0032480018001eba0033330008001abb0032ea000d001f640033b6001d002f620016ab0006002d5000127c0003002d340012fc0006002a0a0012d800120029fa00130d0017002d14001a5b0009002aeb0015e2001b002d61001a890002002dc80013d10002002fbb0017f6000b002d9d0017f40001002ab70013bb0003002dbc001826000b002fb600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1124 : Good s t1124 := shift hs t1124 67142656 0x15ee0074e50003001ef00057d7000e001a2500583a0019001a7e00585e0013002d200031a5001a002d98003202001a002dc30032040015002d9d003333001a002ab70032ea0001002dbc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1125 : Good s t1125 := shift hs t1125 67141632 0x160b0074e5000200148b0057e4001c0019c50057d700040015ee0057fa001b00155000583a001600156c00585e000d00117600349f00150015ff00323f000a001ef60031ac000a001f570031920015001df40031a600180019810031db00050019b80031f900020023520032900013001ef00031f40009001ea50032020018001f090032040011001eb60032a90014001a2500321e0002001a7e003248000c001eba0033330006001abb0032ea000b001f640033b6000b002f620016ab0007002d200016fc0018002d14001a5b001b002aeb0015e20013002d61001a890014002d9800139a0018002dc30013970011002fa10017b8000e002dc80013d1000b002fbb0017f6000b002d9d0017f4001c002ab70013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1126 : Good s t1126 := Bundle.recover ready fiveMask_ok wiredM8R15S1 0 (by decide) t1126 p22 (by decide +kernel) (by decide +kernel)
lemma q1127 : Good s t1127 := Bundle.recover ready fiveMask_ok wiredM8R15S1 5 (by decide) t1127 q1126 (by decide +kernel) (by decide +kernel)
lemma p151 : Good s v151 := Short.verify (d:=stride) hs stream_ok v151 [(0x5413e02c0b8c060287d01c0680179680000648dd77785b2b81b0410a00007000000000000000000,packedGroup3), (0xd34f7e8905681006a4fb01600000200540000000001c001f60802e00000b0028006800000002a411,group4), (0xc04125c69c8eeb14f8d5a50e85e0b47e3ccbefb723e9e80f5b79af0f1c1e50002552277afde06999,group5), (0x1a9a0761e00500078000bc00000322901f2d230fea263d02f960d9aaf08d8bf4f8a501cc499e4309,group6), (0xe1c0b181e326f4b8f74506c003781006fc06640c0d9db8ef6c,group7), (0x500a0000000000c058150036c00000000000000000000,group9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x1af205415629e18e00000000000010000000000000,group11), (0x8000000000000000000000000000000000000000000000000000000000000000000000000000000,group18)] (Packet.join (Packet.add 24 q1118 (Packet.add 7 q1119 (Packet.add 17 q1117 (Packet.add 10 q1113 (Packet.add 1 q1090 (Packet.add 19 q1088 (Packet.add 28 q1086 (Packet.add 16 q1084 (Packet.add 23 q1080 (Packet.add 23 q1081 (Packet.add 8 q1082 (Packet.add 5 p142 (Packet.add 20 p144 (Packet.add 11 p143 (Packet.add 14 p145 (Packet.add 3 p146 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 29 p147 (Packet.add 2 q1093 (Packet.add 21 q1094 (Packet.add 9 q1099 (Packet.add 26 q1102 (Packet.add 6 q1103 (Packet.add 22 q1104 (Packet.add 25 q1105 (Packet.add 2 q1106 (Packet.add 15 q1108 (Packet.add 10 q1111 (Packet.add 19 q1115 (Packet.add 25 p148 (Packet.add 18 p149 (Packet.add 12 p150 (Packet.add 15 q1120 (partial_zero s))))))))))))))))) (Packet.add 10 q1121 (Packet.add 14 q1122 (Packet.add 22 q1123 (Packet.add 18 q1124 (Packet.add 27 q1125 (Packet.add 9 q1127 (partial_zero s))))))))) (by decide +kernel)
def cells19 : List ℕ := [rawCell1216, rawCell1217, rawCell1218, rawCell1219, rawCell1220, rawCell1221, rawCell1222, rawCell1223, rawCell1224, rawCell1225, rawCell1226, rawCell1227, rawCell1228, rawCell1229, rawCell1230, rawCell1231, rawCell1232, rawCell1233, rawCell1234, rawCell1235, rawCell1236, rawCell1237, rawCell1238, rawCell1239, rawCell1240, rawCell1241, rawCell1242, rawCell1243, rawCell1244, rawCell1245, rawCell1246, rawCell1247, rawCell1248, rawCell1249, rawCell1250, rawCell1251, rawCell1252, rawCell1253, rawCell1254, rawCell1255, rawCell1256, rawCell1257, rawCell1258, rawCell1259, rawCell1260, rawCell1261, rawCell1262, rawCell1263, rawCell1264, rawCell1265, rawCell1266, rawCell1267, rawCell1268, rawCell1269, rawCell1270, rawCell1271, rawCell1272, rawCell1273, rawCell1274, rawCell1275, rawCell1276, rawCell1277, rawCell1278, rawCell1279]
def group19 : Short.Bucket s stream stride := ⟨cells19,by decide +kernel,directPush (x:=rawCell1216) (by decide +kernel) q1074 (directPush (x:=rawCell1217) (by decide +kernel) q1075 (directPush (x:=rawCell1218) (by decide +kernel) p142 (directPush (x:=rawCell1219) (by decide +kernel) q1076 (directPush (x:=rawCell1220) (by decide +kernel) q1077 (directPush (x:=rawCell1221) (by decide +kernel) q1078 (directPush (x:=rawCell1222) (by decide +kernel) p143 (directPush (x:=rawCell1223) (by decide +kernel) q1079 (directPush (x:=rawCell1224) (by decide +kernel) q1080 (directPush (x:=rawCell1225) (by decide +kernel) q1081 (directPush (x:=rawCell1226) (by decide +kernel) q1082 (directPush (x:=rawCell1227) (by decide +kernel) p144 (directPush (x:=rawCell1228) (by decide +kernel) q1083 (directPush (x:=rawCell1229) (by decide +kernel) q1084 (directPush (x:=rawCell1230) (by decide +kernel) p145 (directPush (x:=rawCell1231) (by decide +kernel) q1085 (directPush (x:=rawCell1232) (by decide +kernel) q1086 (directPush (x:=rawCell1233) (by decide +kernel) p146 (directPush (x:=rawCell1234) (by decide +kernel) q1087 (directPush (x:=rawCell1235) (by decide +kernel) q1088 (directPush (x:=rawCell1236) (by decide +kernel) p147 (directPush (x:=rawCell1237) (by decide +kernel) q1089 (directPush (x:=rawCell1238) (by decide +kernel) q1090 (directPush (x:=rawCell1239) (by decide +kernel) q1091 (directPush (x:=rawCell1240) (by decide +kernel) q1092 (directPush (x:=rawCell1241) (by decide +kernel) q1093 (directPush (x:=rawCell1242) (by decide +kernel) q1094 (directPush (x:=rawCell1243) (by decide +kernel) q1095 (directPush (x:=rawCell1244) (by decide +kernel) q1096 (directPush (x:=rawCell1245) (by decide +kernel) q1097 (directPush (x:=rawCell1246) (by decide +kernel) q1098 (directPush (x:=rawCell1247) (by decide +kernel) q1099 (directPush (x:=rawCell1248) (by decide +kernel) q1100 (directPush (x:=rawCell1249) (by decide +kernel) q1101 (directPush (x:=rawCell1250) (by decide +kernel) q1102 (directPush (x:=rawCell1251) (by decide +kernel) q1103 (directPush (x:=rawCell1252) (by decide +kernel) q1104 (directPush (x:=rawCell1253) (by decide +kernel) q1105 (directPush (x:=rawCell1254) (by decide +kernel) q1106 (directPush (x:=rawCell1255) (by decide +kernel) q1107 (directPush (x:=rawCell1256) (by decide +kernel) q1108 (directPush (x:=rawCell1257) (by decide +kernel) q1109 (directPush (x:=rawCell1258) (by decide +kernel) q1110 (directPush (x:=rawCell1259) (by decide +kernel) q1111 (directPush (x:=rawCell1260) (by decide +kernel) p148 (directPush (x:=rawCell1261) (by decide +kernel) q1112 (directPush (x:=rawCell1262) (by decide +kernel) q1113 (directPush (x:=rawCell1263) (by decide +kernel) q1114 (directPush (x:=rawCell1264) (by decide +kernel) q1115 (directPush (x:=rawCell1265) (by decide +kernel) p149 (directPush (x:=rawCell1266) (by decide +kernel) q1116 (directPush (x:=rawCell1267) (by decide +kernel) q1117 (directPush (x:=rawCell1268) (by decide +kernel) p150 (directPush (x:=rawCell1269) (by decide +kernel) q1118 (directPush (x:=rawCell1270) (by decide +kernel) q1119 (directPush (x:=rawCell1271) (by decide +kernel) q1120 (directPush (x:=rawCell1272) (by decide +kernel) q1121 (directPush (x:=rawCell1273) (by decide +kernel) q1122 (directPush (x:=rawCell1274) (by decide +kernel) q1123 (directPush (x:=rawCell1275) (by decide +kernel) q1124 (directPush (x:=rawCell1276) (by decide +kernel) q1125 (directPush (x:=rawCell1277) (by decide +kernel) q1126 (directPush (x:=rawCell1278) (by decide +kernel) q1127 (directPush (x:=rawCell1279) (by decide +kernel) p151 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1128 : Good s t1128 := Quick.move hs ready readyGate9 t1128 p118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1129 : Good s t1129 := Bundle.recover ready fiveMask_ok wiredM8R24S1 35 (by decide) t1129 p46 (by decide +kernel) (by decide +kernel)
lemma q1130 : Good s t1130 := Bundle.recover ready fiveMask_ok wiredM8R24S1 40 (by decide) t1130 p65 (by decide +kernel) (by decide +kernel)
lemma q1131 : Good s t1131 := shift hs t1131 1099515822080 0x261b0074e50003002a580057d7000e0030ac00583a00190030ab00585e00130046ef0031a5001a003f6e003202001a003fd200320400150044c5003333001a00423f0032ea00010045390033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1132 : Good s t1132 := Bundle.recover ready fiveMask_ok wiredM8R24S1 45 (by decide) t1132 p67 (by decide +kernel) (by decide +kernel)
lemma q1133 : Good s t1133 := shift hs t1133 1099546230786 0x101f0074e50003001e340057d7000e001e8000583a00190022eb00585e00130037f90031a5001a003540003202001a003830003204001500384b003333001a0038600032ea0001003b8a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1134 : Good s t1134 := shift hs t1134 1099546230817 0xd830074e500030019b90057d7000e001e7100583a0019001e8000585e00130035510031a5001a00354c003202001a0035400032040015003843003333001a00384b0032ea00010038600033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1135 : Good s t1135 := shift hs t1135 1099546230848 0x10620074e50003001e0f0057d7000e0022da00583a0019001e7100585e00130037d40031a5001a00380a003202001a00354c0032040015003b9c003333001a0038430032ea000100384b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1136 : Good s t1136 := shift hs t1136 1099546230816 0xc3f0074e50008000d330057d70005000d570057fa001c00106200583a0009000d8300585e0012001a0000323f0015001ead003192000a001deb003290000f0019330031f40018001e0f003202000d0019b9003204001a001de60032a90007001dca00321e00050019bc00324800020022da0033330016001e710032ea000d001e800033b6000d0037bb0016ab00180037d40012d8001700355100130d000f00380a0017b8000900354c0013d100130035400017f600130037ee0017f4001b0035350013bb001300353a0018260014003b9c00235e0005003843001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1137 : Good s t1137 := shift hs t1137 1099546230816 0x11a900587b0010000d330057d7000a000d570057fa001800106200583a0017000d8300585e000a001f1900349f0007001a0000323f001200233c0031ac001d001eb70031a80003001ead00319200120023040031cd0009001f380031ba0012001db20031a60018001de30031a5000d00225d0031db0019001e580031f90002001deb003290001e0019330031f4000f001e0f00320200160019b90032040010001de60032a90003001dca00321e000d0019bc00324800180022da0033330008001e710032ea000d001e800033b6001d0037bb0016ab00060037d000127c00030035540012fc00060037d40012d8001200355100130d0017003b4e001a5b000900384e0015e2001b003844001a89000200354c0013d100020035400017f6000b0037ee0017f400010035350013bb000300353a001826000b003b9c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1138 : Good s t1138 := shift hs t1138 1099546231809 0xd530074e5000300199e0057d7000e0019bc00583a0019001e2900585e001300381a0031a5001a0032c7003202001a0035120032040015003535003333001a00353a0032ea00010037f60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1139 : Good s t1139 := shift hs t1139 1099546231840 0xd570074e500030019330057d7000e001dca00583a00190019bc00585e00130037e80031a5001a0034f5003202001a0032c700320400150037ee003333001a0035350032ea000100353a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1140 : Good s t1140 := shift hs t1140 1099546231808 0xc310074e50008000d460057d70005000ff60057fa001c000d5700583a0009000d5300585e001200156300323f001500231e003192000a001e17003290000f001df30031f40018001933003202000d00199e003204001a0022bb0032a90007001de600321e0005001e410032480002001dca00333300160019bc0032ea000d001e290033b6000d0037920016ab00180037e80012d8001700381a00130d000f0034f50017b800090032c70013d100130035120017f600130037fb0017f4001b0035490013bb00130037ed00182600140037ee00235e0005003535001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1141 : Good s t1141 := shift hs t1141 1099546231808 0x117900587b0010000d460057d7000a000ff60057fa0018000d5700583a0017000d5300585e000a001a8a00349f000700156300323f001200232e0031ac001d001efb0031a8000300231e0031920012001ead0031cd0009001f1c0031ba0012001d8f0031a600180022930031a5000d001de30031db0019001e3b0031f90002001e17003290001e001df30031f4000f001933003202001600199e00320400100022bb0032a90003001de600321e000d001e410032480018001dca00333300080019bc0032ea000d001e290033b6001d0037920016ab00060034cc00127c00030034f30012fc00060037e80012d8001200381a00130d00170037d4001a5b00090035510015e2001b0037f9001a8900020032c70013d100020035120017f6000b0037fb0017f400010035490013bb00030037ed001826000b0037ee00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1142 : Good s t1142 := shift hs t1142 1099546232832 0xff60074e50003001df30057d7000e001de600583a0019001e4100585e0013003b6c0031a5001a0034e3003202001a00353e00320400150037fb003333001a0035490032ea00010037ed0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1143 : Good s t1143 := shift hs t1143 1099546231808 0xc310074e500020010360057e4001c000d460057d70004000ff60057fa001b000d5700583a0016000d5300585e000d001a8a00349f001500156300323f000a00232e0031ac000a00231e0031920015001d8f0031a60018001de30031db0005001e3b0031f90002001e170032900013001df30031f40009001933003202001800199e00320400110022bb0032a90014001de600321e0002001e41003248000c001dca00333300060019bc0032ea000b001e290033b6000b0037920016ab0007003b6c0016fc00180037d4001a5b001b0035510015e200130037f9001a8900140034e300139a001800353e00139700110034f50017b8000e0032c70013d1000b0035120017f6000b0037fb0017f4001c0035490013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1144 : Good s t1144 := shift hs t1144 1099546263584 0xd330074e50003001deb0057d7000e001e0f00583a00190019b900585e00130034cc0031a5001a003804003202001a00354d003204001500380a003333001a00354c0032ea00010035400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1145 : Good s t1145 := shift hs t1145 1099546263552 0xc110074e50008000fe40057d70005000d460057fa001c000d3300583a0009000d5d00585e001200157100323f0015001efb003192000a002319003290000f001e170031f40018001deb003202000d001e2a003204001a001df30032a9000700193300321e000500199e0032480002001e0f00333300160019b90032ea000d001e340033b6000d003b160016ab00180034cc0012d800170034f300130d000f0038040017b8000900354d0013d100130038080017f600130034f50017f4001b0032c70013bb0013003512001826001400380a00235e000500354c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1146 : Good s t1146 := shift hs t1146 1099546263552 0x117200587b0010000fe40057d7000a000d460057fa0018000d3300583a0017000d5d00585e000a001a1d00349f000700157100323f00120022e50031ac001d00238e0031a80003001efb0031920012001eb70031cd0009001fc20031ba00120022990031a60018001d8f0031a5000d001db20031db0019001e610031f90002002319003290001e001e170031f4000f001deb0032020016001e2a0032040010001df30032a9000300193300321e000d00199e0032480018001e0f00333300080019b90032ea000d001e340033b6001d003b160016ab00060037db00127c000300380e0012fc00060034cc0012d800120034f300130d00170037d0001a5b00090035540015e2001b0037ec001a89000200354d0013d100020038080017f6000b0034f50017f400010032c70013bb0003003512001826000b00380a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1147 : Good s t1147 := shift hs t1147 1099546264576 0xd460074e50003001e170057d7000e00193300583a001900199e00585e00130037cf0031a5001a003509003202001a00352200320400150034f5003333001a0032c70032ea00010035120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
