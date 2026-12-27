module
public import FirstSliceBulk019M00020
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell3124 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3123)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2819 : ℕ := Short.expand stream stride rawCell3124
def rawCell3125 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 267)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2820 : ℕ := Short.expand stream stride rawCell3125
def rawCell3126 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3125)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2821 : ℕ := Short.expand stream stride rawCell3126
def rawCell3127 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 270)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2822 : ℕ := Short.expand stream stride rawCell3127
def rawCell3128 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3127)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2823 : ℕ := Short.expand stream stride rawCell3128
def rawCell3129 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2824 : ℕ := Short.expand stream stride rawCell3129
def rawCell3130 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3129)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2825 : ℕ := Short.expand stream stride rawCell3130
def rawCell3131 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 275)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2826 : ℕ := Short.expand stream stride rawCell3131
def rawCell3132 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3131)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2827 : ℕ := Short.expand stream stride rawCell3132
def rawCell3133 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2828 : ℕ := Short.expand stream stride rawCell3133
def rawCell3134 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3133)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2829 : ℕ := Short.expand stream stride rawCell3134
def rawCell3135 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2830 : ℕ := Short.expand stream stride rawCell3135
def rawCell3136 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3135)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2831 : ℕ := Short.expand stream stride rawCell3136
def rawCell3137 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 286)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2832 : ℕ := Short.expand stream stride rawCell3137
def rawCell3138 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3137)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2833 : ℕ := Short.expand stream stride rawCell3138
def rawCell3139 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 290)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2834 : ℕ := Short.expand stream stride rawCell3139
def rawCell3140 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3139)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2835 : ℕ := Short.expand stream stride rawCell3140
def rawCell3141 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2836 : ℕ := Short.expand stream stride rawCell3141
def rawCell3142 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2837 : ℕ := Short.expand stream stride rawCell3142
def rawCell3143 : ℕ := by
  run_tac
    let w := short (thin 10 0xd41a1a34cae549972cd32ccbf25d18dcba31796b11d2e912250bfa4a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2838 : ℕ := Short.expand stream stride rawCell3143
def rawCell3144 : ℕ := by
  run_tac
    let w := short (thin 10 0x107251949cae37f9725bd2cd2265d2174ba4cc96b2392e942250bf7ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2839 : ℕ := Short.expand stream stride rawCell3144
def rawCell3145 : ℕ := by
  run_tac
    let w := short (thin 10 0xb7a51a664ae508972fdf2cd3f8ad2c215a9e62ab50456aa18a09c6a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2840 : ℕ := Short.expand stream stride rawCell3145
def rawCell3146 : ℕ := by
  run_tac
    let w := short (thin 10 0x1fbe51cf314ea862b271a84e0875d42deba00f6aa052d68139a09af341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2841 : ℕ := Short.expand stream stride rawCell3146
def rawCell3147 : ℕ := by
  run_tac
    let w := short (thin 10 0x142251ac214ea822b350c54d9335d430eba85bd6a086d680a5a0827341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2842 : ℕ := Short.expand stream stride rawCell3147
def rawCell3148 : ℕ := by
  run_tac
    let w := short (thin 10 0xdfe51a174ae91c972a112cd3ccad4dc15a5842aa71486aa08a0d43141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2843 : ℕ := Short.expand stream stride rawCell3148
def rawCell3149 : ℕ := by
  run_tac
    let w := short (thin 10 0x247251cdc14e38a43350454e0635d00bb5a861d6a6bed6810da0814b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2844 : ℕ := Short.expand stream stride rawCell3149
def rawCell3150 : ℕ := by
  run_tac
    let w := short (thin 28 0x879a9126ba965335e4b8ea99a3d6434b2d4822552cfcaf23d9704b32b4a0e5d286ca727294a5092899625b1944ad78895a6cd2e06c25b8e2caf4309523c52cd03a59a264bb2079668692d237e52ab0ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2845 : ℕ := Short.expand stream stride rawCell3150
def rawCell3151 : ℕ := by
  run_tac
    let w := short (thin 28 0x3506908d32953065e2a4ca96699644d92d4b7e552e34af2d09706372b4c5e5d3354a739894a6df28a23a5b2244ad7f495afab2e151e5ba9acaf8b7952a9b2ce22a59c9e4bb5a69671872d0ef4a2d45ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2846 : ℕ := Short.expand stream stride rawCell3151
def rawCell3152 : ℕ := by
  run_tac
    let w := short (thin 28 0x41c950527294b7e5e1bfca92de9647512d6ada553a44af3dc97085d2b53325d3d2ca74e594a96128a4725b2844ad7ef95b2a25613ccaba7f14f9b8292b0854e798a9cff15b5e42a7420550e2902d41141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2847 : ℕ := Short.expand stream stride rawCell3152
def rawCell3153 : ℕ := by
  run_tac
    let w := short (thin 28 0x37f95085d2953965e48e4a9508964f3c5546cd054ce14f5062b1370535610ad4fa9479fe28abc8508e290b54114da8629b035ae20635bb266af0176930c3ace16f5980fb5b85ed670f3ad0d7da2821b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2848 : ℕ := Short.expand stream stride rawCell3153
def rawCell3154 : ℕ := by
  run_tac
    let w := short (thin 40 0x989d6126baaa5335c4b8eb79a3d54a9329c696590ed4bd1eb9464112c8882549174b225a97044d2b49be5c93a4a259f97c47b2bc9665b141cb050d9464e52b4a125c32c4a832895af112f4d9a530ce4a319294c3612c87165ba404a92299769b328878a512074ab44c94240f28d0d255c6fca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2849 : ℕ := Short.expand stream stride rawCell3154
def rawCell3155 : ℕ := by
  run_tac
    let w := short (thin 40 0x41c9608d32a93065c2a4cb766995503929c9b2591884bd2939465bf2c8dfe5496f4b22a69705f92b4f8a5c9dbca25c697c5a12bcc6e5b18bcb066a9467312b4dbe5c4474a844895afe92f5f565325dca34b594ca8f2c94d65bcab4a95b597729b289536514454ab93c942b4d28e30e559de941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2850 : ℕ := Short.expand stream stride rawCell3155
def rawCell3156 : ℕ := by
  run_tac
    let w := short (thin 40 0x9919605272a8b7e5c1bfcb72de95424651cea25912795d99594756d2c8be8a48319523e09709132b53da5ca5e4a274897c7b92bd0ba5b2664b07a59469cb2b52c25c48e4a850895afdf2f6544a324314352c28c9e65493f8abcc11495532b747a509610a14f314b9fe282bc850e840a59c5201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2851 : ℕ := Short.expand stream stride rawCell3156
def rawCell3157 : ℕ := by
  run_tac
    let w := short (thin 40 0x2fa2a085d2a93965c48e4b7508954a5681de78a90e0a1d13c40636684961d049202124862b09e6536608acaa994299c2bca0c53e6e0ab2c21509f52873fc535790ac1c5208a8229b50c57606b53415ea3651d4d031ac99335bd5e6a984dd77067a8a1875142deab01f6830bda8e1e7559afb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2852 : ℕ := Short.expand stream stride rawCell3157
def rawCell3158 : ℕ := by
  run_tac
    let w := short (thin 10 0x12c251abc14e5e42b342054e0f75d342eba871d6b0bdaea1e75080a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2853 : ℕ := Short.expand stream stride rawCell3158
def rawCell3159 : ℕ := by
  run_tac
    let w := short (thin 10 0x139651a8314e9fe2b2bc854e0375d42a6ba685d6a03ed6a17b50c3cea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2854 : ℕ := Short.expand stream stride rawCell3159
def rawCell3160 : ℕ := by
  run_tac
    let w := short (thin 28 0x2df9507b9295e965e272ca94b096473c55573d0506520f092430a0c5355e0ad276a079f528b4c050a7f8ab2f214da1029afdfae20375bc1eeaf854d52d0bace1c759d60ebb877d66042d5007da2c2f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2855 : ℕ := Short.expand stream stride rawCell3160
def rawCell3161 : ℕ := by
  run_tac
    let w := short (thin 40 0xab69607b92a9e965c272cb74b095445881ce78a9088a1d18e406b9e8486cd0490ba124652b13165353ccaca7f1420ca43c12483d418ab2bc1504ed4073ea536980ac4ff1485e429b420575fbf5331cea3640d4d01baca0f75bc0c6a964cd77043a89a1751438eabac1d430efa8c085a580fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2856 : ℕ := Short.expand stream stride rawCell3161
def rawCell3162 : ℕ := by
  run_tac
    let w := short (thin 10 0xb7e519ee4ae4e59729612ce62cad28315a5782ab3fc569790a0d08141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2857 : ℕ := Short.expand stream stride rawCell3162
def rawCell3163 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e965184920e9f52b34c054c0cdad45c6ba8c5d6b583aea1df50810b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2858 : ℕ := Short.expand stream stride rawCell3163
def rawCell3164 : ℕ := by
  run_tac
    let w := short (thin 35 0x10f350a48f5e49aea494cd772e3ada68f56aa4cb51a59543b52a88225a92d4b826f94a4e928967e5991eca92599705072c54365a1394a2284958cb1298ca255bc44ab36694e69b2e12025d914cb34d99683472e06fa58a184ae1e295681d2ad1325e103ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2859 : ℕ := Short.expand stream stride rawCell3164
def rawCell3165 : ℕ := by
  run_tac
    let w := short (thin 35 0x6a0d092be5e234ca44c1976a932d99a656c0e4b526c9546212a8b7e5a9534b83e294a76f28971a599684a931b97062f2c59aa5a1cc4a236f95911d29912255bfa4ab7d594f10f2e255a5dadacb394d9689a52e13e658c5bcae54d9571152ae4f25e2d34a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2860 : ℕ := Short.expand stream stride rawCell3165
def rawCell3166 : ℕ := by
  run_tac
    let w := short (thin 35 0x839288c425e149ca42df9766ff2d8b7a568919553a895449e52aada5a9f04b84f694a979289d22599ee4a942e9709992c5e965a272ca24b095923929942255bf7cab95128f316562608adaa9953a3d2a8a0c5615e0a8cdc14e5842973cc52e7f8ae2f2141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2861 : ℕ := Short.expand stream stride rawCell3166
def rawCell3167 : ℕ := by
  run_tac
    let w := short (thin 35 0x5bf2892265e1ee4a47a59769cb2d92c25691621539e29422282973d0aa329584f328a9fc508329098492095062b0af05453b50a4fa942a602993fc519790a5d0814b7efd4e066d620635db266b3821d69171ae231758c2a6ae685d570e3aaeb075e43bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2862 : ℕ := Short.expand stream stride rawCell3167
def rawCell3168 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 29)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2863 : ℕ := Short.expand stream stride rawCell3168
def rawCell3169 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3168)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2864 : ℕ := Short.expand stream stride rawCell3169
def rawCell3170 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 3169)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2865 : ℕ := Short.expand stream stride rawCell3170
def rawCell3171 : ℕ := by
  run_tac
    let w := short (thin 10 0x133251d0894e5842b33cc54d9035d4366ba01b6ab0c3aea16f50807b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2866 : ℕ := Short.expand stream stride rawCell3171
def rawCell3172 : ℕ := by
  run_tac
    let w := short (thin 10 0x10ba51cce14e9b82b2b0854d8e75d01135a86cd6a02ed6a18750c2dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2867 : ℕ := Short.expand stream stride rawCell3172
def rawCell3173 : ℕ := by
  run_tac
    let w := short (thin 28 0x293950e91294f725e2174a94cc96460055463905266a0f0ca431338536844ad04920750628aaf050a6e0ab2c214d9e629b54fae18e75bb206af0226930d9acc06da9c2a6bb685d670e3ad005da2c30ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2868 : ℕ := Short.expand stream stride rawCell3173
def rawCell3174 : ℕ := by
  run_tac
    let w := short (thin 10 0xf725186520e5062b2af054e1fb5d45e6ba8aad6b0a9ae9a1750c38ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2869 : ℕ := Short.expand stream stride rawCell3174
def rawCell3175 : ℕ := by
  run_tac
    let w := short (thin 35 0x527288f825e3a44a43dc97685d2d933256d1015530029420e8286390ac7115848628aa585093350986520999c2b14225442490a283142578299370519610a5cf314baa7d4f0fdae20af5db28eb3848d69179ae22ab5881134e86cd56036d2e1535e342ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2870 : ℕ := Short.expand stream stride rawCell3175
def rawCell3176 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 142)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2871 : ℕ := Short.expand stream stride rawCell3176
def rawCell3177 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2872 : ℕ := Short.expand stream stride rawCell3177
def rawCell3178 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 3177)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2873 : ℕ := Short.expand stream stride rawCell3178
def rawCell3179 : ℕ := by
  run_tac
    let w := short (thin 10 0xa4e51ba44ae42e9729992cd194ad4ce15aa112ab370569610a0cf3141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2874 : ℕ := Short.expand stream stride rawCell3179
def rawCell3180 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d2251a66a0e99c2b342254e1bf5d028b5a0636aa044d6a1b35080db41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2875 : ℕ := Short.expand stream stride rawCell3180
def rawCell3181 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 145)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2876 : ℕ := Short.expand stream stride rawCell3181
def rawCell3182 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3181)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2877 : ℕ := Short.expand stream stride rawCell3182
def rawCell3183 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 3182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2878 : ℕ := Short.expand stream stride rawCell3183
def rawCell3184 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 147)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2879 : ℕ := Short.expand stream stride rawCell3184
def rawCell3185 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3184)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2880 : ℕ := Short.expand stream stride rawCell3185
def rawCell3186 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 3185)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2881 : ℕ := Short.expand stream stride rawCell3186
def rawCell3187 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 149)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2882 : ℕ := Short.expand stream stride rawCell3187
def rawCell3188 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3187)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2883 : ℕ := Short.expand stream stride rawCell3188
def rawCell3189 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 3188)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2884 : ℕ := Short.expand stream stride rawCell3189
def rawCell3190 : ℕ := by
  run_tac
    let w := short (thin 10 0x12f251a9614e5532b347a54e12b5d328eba848d6b09baea0cf50d5bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2885 : ℕ := Short.expand stream stride rawCell3190
def rawCell3191 : ℕ := by
  run_tac
    let w := short (thin 10 0x13da51a4314e9822b2aa654e0bf5d415eba651d6b579aea13750c19ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2886 : ℕ := Short.expand stream stride rawCell3191
def rawCell3192 : ℕ := by
  run_tac
    let w := short (thin 28 0x3109507c12952265e27b4a94bc9646725544450547114f4652b090c5354b0ad4c59474f328a9fc50a608ab2a994da3d29a246d620bf5bc256af82bd52ca3ace12359c0c6bb64cd67043ad2af352c26ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2887 : ℕ := Short.expand stream stride rawCell3192
def rawCell3193 : ℕ := by
  run_tac
    let w := short (thin 40 0x24f2a07c12a92265c27b4b74bc9542ac81cce4a933621d107406222848705048f0a129512b13e8536740acd4e9428e22bc8ca53d218ab29615098b2869e65353f8ac4c114855329b47a57448da340d6a3817d4d05faca12b5bd576a983ad76006d09947514246ab818d42c99a8e08755d5e6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2888 : ℕ := Short.expand stream stride rawCell3193
def rawCell3194 : ℕ := by
  run_tac
    let w := short (thin 10 0x122651a3294e4f32b29fc54eaff5d31ceba640d6b031ae993350c10ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2889 : ℕ := Short.expand stream stride rawCell3194
def rawCell3195 : ℕ := by
  run_tac
    let w := short (thin 35 0x62128a3725e1f04a44899769ed2d92f2568ab215339294cd88284450aca89589d028b53a50a388a9a329494862b0a5854662caa2799424fe29930451954ca5d1e94b12368f57fae2abb5dc1d6b30036a8c73ae190358c15eae651d57091aae0635e3266a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2890 : ℕ := Short.expand stream stride rawCell3195
def rawCell3196 : ℕ := by
  run_tac
    let w := short (thin 10 0xf8251c7114e4862b2a5854dfbf5d4166ba81fd6b057ae994750c246a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2891 : ℕ := Short.expand stream stride rawCell3196
def rawCell3197 : ℕ := by
  run_tac
    let w := short (thin 10 0xc42519f04ae4f69729792ce7d0ad24315a52c2ab30456954ca0d1e941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2892 : ℕ := Short.expand stream stride rawCell3197
def rawCell3198 : ℕ := by
  run_tac
    let w := short (thin 10 0x237251ca894e9d02b353a54c98dad40d6ba817d6b55daea0eb50801b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2893 : ℕ := Short.expand stream stride rawCell3198
def rawCell3199 : ℕ := by
  run_tac
    let w := short (thin 10 0xf0a5191dcae2ad9725312cce1a5d1c7cba38296b0f52e92ce50b97ca1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2894 : ℕ := Short.expand stream stride rawCell3199
def rawCell3200 : ℕ := by
  run_tac
    let w := short (thin 10 0xa62519c14ae4b3972e5f2cd12cad23995a8ae2ab41856a5dca0965a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2895 : ℕ := Short.expand stream stride rawCell3200
def rawCell3201 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cbe51c5714e9772b259684df2b5d3fd6baa9cd6b559aeaa7b50955341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2896 : ℕ := Short.expand stream stride rawCell3201
def rawCell3202 : ℕ := by
  run_tac
    let w := short (thin 10 0xe0a51c5794e4732b315c54d8075d3ff6baa84d6b003ae9feb50d4e6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2897 : ℕ := Short.expand stream stride rawCell3202
def rawCell3203 : ℕ := by
  run_tac
    let w := short (thin 10 0x9d65197ccae51a97283f2ce414ad24895a3db2ab3ca56957ca0c79941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2898 : ℕ := Short.expand stream stride rawCell3203
def rawCell3204 : ℕ := by
  run_tac
    let w := short (thin 10 0xe1a519a014e4b42b289654e8775d2fb6ba601d6af3fae97fb50be56a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2899 : ℕ := Short.expand stream stride rawCell3204
def rawCell3205 : ℕ := by
  run_tac
    let w := short (thin 10 0x1246518e84ae26c97252b2ccb465d1614ba2d996adf72e8f7650b774a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2900 : ℕ := Short.expand stream stride rawCell3205
def rawCell3206 : ℕ := by
  run_tac
    let w := short (thin 10 0x9b2519614ae6fb9727bb2ccaacad37e15a3682aa44e86a4fca0c97941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2901 : ℕ := Short.expand stream stride rawCell3206
def rawCell3207 : ℕ := by
  run_tac
    let w := short (thin 10 0xf76519b414e93f2b325e54d54b5d396eba724d6b3e5aea7df50ceeea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2902 : ℕ := Short.expand stream stride rawCell3207
def rawCell3208 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bee51b7e14e22743327e54da8f5d4776ba72dd6a43ed6a7cb50cfbea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2903 : ℕ := Short.expand stream stride rawCell3208
def rawCell3209 : ℕ := by
  run_tac
    let w := short (thin 28 0x4919503a12947d25e1364a9295964ee52d4b6e552c44af2a79705852b4b665d2efca72fa94a629289bee5b1eecad6ee95ad36560aacab96d14f6fc2926d054ddeca9bc215b3522a6eee55089d02c9f941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2904 : ℕ := Short.expand stream stride rawCell3209
def rawCell3210 : ℕ := by
  run_tac
    let w := short (thin 28 0x26c950585294bea5e37dca93dd964644854e78a53ab94f2512b0df8534da0ad3d494778428a6a450889d0b49f94d92f29ad3dae1a8f5baa96af8eed52e5bacdc9359c8debb721d66e69ad087da2cf96a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2905 : ℕ := Short.expand stream stride rawCell3210
def rawCell3211 : ℕ := by
  run_tac
    let w := short (thin 40 0x2429603a12a87d25c1364b72959552a529ddca591934bd2899465b72c8ea254997cb226d9705a32b4cf65c98aca258897c54f2bcb0a5b16ccb05df9465f52b4c525c37dca83dd95addd2f5a6ca31159432b328c556548b68abb999493332b6f04508da0a13bd94b7842826a450dddca5913a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2906 : ℕ := Short.expand stream stride rawCell3211
def rawCell3212 : ℕ := by
  run_tac
    let w := short (thin 40 0x3a89605852a8bea5c37dcb73dd95462681cc890919c95d30028673c549e78a49c795222b2b0556535cccac9999427572bc4a253dbf0ab1b41507a9286f08534d48ac113a0893f29b25e575a7b5334b6a3553d4cd47ac954b5bc816a96fdd76e3da89cb7513926ab91bd42e43a8dcd35590fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2907 : ℕ := Short.expand stream stride rawCell3212
def rawCell3213 : ℕ := by
  run_tac
    let w := short (thin 10 0xbea5192894e7842b26a454da9f5d3706ba574d6b237ae9c8750b9a6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2908 : ℕ := Short.expand stream stride rawCell3213
def rawCell3214 : ℕ := by
  run_tac
    let w := short (thin 28 0x1f495054f29577e5e17d4a93149655425565d0a54ec14f90f2b04a2534becad15fa077a928b262509e10ab1a914d77729ad21ae1a9f5bbaf6af6e0d52ae9acdc5f59c9eebb77ad672fbad246f52b90ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2909 : ℕ := Short.expand stream stride rawCell3214
def rawCell3215 : ℕ := by
  run_tac
    let w := short (thin 40 0x2db96054f2a977e5c17d4b731495523051ea84a914395d4a62872e8548e78a49ee1522132b0da2534aacac96d1429d82bd21e53c944ab17d9502bf406f525364c4ac3c214835229aeee575a435328fea3551d4cd4fac9d7b5bb51ea9552d76d8fa895d35138beab93dd42ef5a8e5f755c8dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2910 : ℕ := Short.expand stream stride rawCell3215
def rawCell3216 : ℕ := by
  run_tac
    let w := short (thin 10 0x7d251953cae2fa9726292cdb44ad12895a2fb2aaf08568d48a0bbb941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2911 : ℕ := Short.expand stream stride rawCell3216
def rawCell3217 : ℕ := by
  run_tac
    let w := short (thin 10 0x177e51c8794e7a92b326254e50b5d3ab6ba78cd6b27bae9deb50cbeea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2912 : ℕ := Short.expand stream stride rawCell3217
def rawCell3218 : ℕ := by
  run_tac
    let w := short (thin 35 0x9232887f25e0e84a41f49764d92d8a5656ca94b577295464d2a8b6e5a936cb833d94a62b28962259953ca92c29705b32c577e5a17d4a2314958df7298f7655b774ab69b28eda2561cccad9999537822a84a2560beca8b7e14e368296ef652de10ae1a9141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2913 : ℕ := Short.expand stream stride rawCell3218
def rawCell3219 : ℕ := by
  run_tac
    let w := short (thin 35 0x3e9288b465e153ca45df9765f52d8c5256c8c155aa129450e52a5d0aa9099582ab28a5b450a760a9c879492512b05f6544afd0a3d4942931298f08518d48a5bbb94b690d4f285ae1a8f5daa96b36c7d68eadae1e3358b706ae574d56e2faae4f75e3bd6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2914 : ℕ := Short.expand stream stride rawCell3219
def rawCell3220 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 3169)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2915 : ℕ := Short.expand stream stride rawCell3220
def rawCell3221 : ℕ := by
  run_tac
    let w := short (thin 10 0x74251ac44ae2c29725b32cc84cad3ab95a7292aadf8568da0a0bbd941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2916 : ℕ := Short.expand stream stride rawCell3221
def rawCell3222 : ℕ := by
  run_tac
    let w := short (thin 10 0xb6651b9494e3682b2ef654d5475d39deba92cd6ae5bae9c9350c7e6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2917 : ℕ := Short.expand stream stride rawCell3222
def rawCell3223 : ℕ := by
  run_tac
    let w := short (thin 10 0xb0a51bab94e6fc2b26d054d47f5d482eba73bd6b1ddae9cb750b926a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2918 : ℕ := Short.expand stream stride rawCell3223
def rawCell3224 : ℕ := by
  run_tac
    let w := short (thin 28 0x1d0950b11294a9e5e1614a92d996514c555298a5157a0f9d82b0eae535ca4ad48794725128a5f6509bf0ab1b414d77b29b15bae147f5baa8eaf905d52e77ace4b359b706bb574d66e2fad23bb52b96ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2919 : ℕ := Short.expand stream stride rawCell3224
def rawCell3225 : ℕ := by
  run_tac
    let w := short (thin 40 0x289960b112a8a9e5c1614b72d9954e2a51e298a918795d96528694c548c00a49ab95270c2b04265348acac9599422af43d3b053dd5cab39495090f2864a2534becac37e14836829aef65762b7533536a36bbd4ca3fac95475bb4b6a9553d76d63a89cef514966ab6e0d42ae9a8dc5f55c776a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2920 : ℕ := Short.expand stream stride rawCell3225
def rawCell3226 : ℕ := by
  run_tac
    let w := short (thin 10 0xa9e51cec14e2512b25f654dc9b5d3ae6ba760d6adc1ae95d350b8bea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2921 : ℕ := Short.expand stream stride rawCell3226
def rawCell3227 : ℕ := by
  run_tac
    let w := short (thin 35 0x3a12889b65e2c44a42a79765852d8b6656b8a9558a629461e529298aab8615822b28a566508abd09cec1497572b0e5254643caa1289422fb298df8518da0a5bbd94b8add4ee4dae1a5b5daa9eb36b1d68eb9ae1d8358c82eae73bd57259aadb835e2ba6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2922 : ℕ := Short.expand stream stride rawCell3227
def rawCell3228 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 3177)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2923 : ℕ := Short.expand stream stride rawCell3228
def rawCell3229 : ℕ := by
  run_tac
    let w := short (thin 10 0xcf65191594e7332b266654da5f5d34b6ba553d6b205ae9bf750b8f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2924 : ℕ := Short.expand stream stride rawCell3229
def rawCell3230 : ℕ := by
  run_tac
    let w := short (thin 10 0x1aeca1b304ae81c9730a72ce9ea5d4364ba87196aa88568000a09e7141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2925 : ℕ := Short.expand stream stride rawCell3230
def rawCell3231 : ℕ := by
  run_tac
    let w := short (thin 10 0x207251c364ae5442b200054c1a50d1d3a1aa452ab3188698cd00a6f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2926 : ℕ := Short.expand stream stride rawCell3231
def rawCell3232 : ℕ := by
  run_tac
    let w := short (thin 10 0xa1d2294e6334329bc84de835d4f56baa1ad6a5ced68b75a0974b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2927 : ℕ := Short.expand stream stride rawCell3232
def rawCell3233 : ℕ := by
  run_tac
    let w := short (thin 10 0x1510a19d3a0e98c432c6684e5cb5d0fd35a9ead6ac7ed68b9da096eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2928 : ℕ := Short.expand stream stride rawCell3233
def rawCell3234 : ℕ := by
  run_tac
    let w := short (thin 28 0x6bb290cc1295b065e40e4a98539652a52d6a725508f94f7cb9710d92b61c65d0f6147a0294b1fd289510ab00014d3ce29a82a8601a50b8b5a0f3a741348a54ce0509a27a1b0274267c485263102b19a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2929 : ℕ := Short.expand stream stride rawCell3234
def rawCell3235 : ℕ := by
  run_tac
    let w := short (thin 28 0x81c9510d929680a5e2a21490002a46268548b10518620f9db2b074e836914ad1f0a0744f40a04e80a6310b319a0d4de41b4a3ae25cb5bbd06af1fa6933d5ace86b5990235ba01d67459ad18fda2973b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2930 : ℕ := Short.expand stream stride rawCell3235
def rawCell3236 : ℕ := by
  run_tac
    let w := short (thin 40 0x8af960cc12a9b065c40e4b78539554ae51e54a592a615d86e9475392c848ca4d534b28929714f52b40f8acd524a211f2bcf972be1b25b438cb01ec2874052b63fa5c2a214800029a79c57505503516143a8728c0d28485ad0ba2aa09112436b1480a914a11c0a0b44f40204e80cf8905cc6201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2931 : ℕ := Short.expand stream stride rawCell3236
def rawCell3237 : ℕ := by
  run_tac
    let w := short (thin 40 0x1232a10d92aa80a5c2a21570002942b3a9cc4d090ab21da202864588494ad048e9212a2c2b00d28351550c88920230c43d3b653ce9d0b5229503e140689e83409d0c4c620863341a9bc876947534aeea376ad4d2e5ac9e835b8e23499e1d77503a8a7ab5150d6ab204683403a8e8b355b1fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2932 : ℕ := Short.expand stream stride rawCell3237
def rawCell3238 : ℕ := by
  run_tac
    let w := short (thin 10 0x280a51ced94e44f43204e84e7575d4e7eba79cd6a408d6a80750d166a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2933 : ℕ := Short.expand stream stride rawCell3238
def rawCell3239 : ℕ := by
  run_tac
    let w := short (thin 28 0x6c1950f972947b0ae5014a98fe9652305554510524b20f4a24313b6536788ad4392073e140aa7680913d0b013a0d3e241b3d7ae27575b8d834f9cfd52f39ace83f5990335ba90d66504d50811a2d00ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2934 : ℕ := Short.expand stream stride rawCell3239
def rawCell3240 : ℕ := by
  run_tac
    let w := short (thin 40 0xa9c960f972a87b0ac5014b78fe95537481e460a91e4a1da5c286a288488b1048c02129a22b0a0e8341a50c8b5a0249643c94483e76cab4f11508724067c28354ed0c227a0802741a7c48767af533a6ea378fd4d3abac86c1abcb96a97a0d77515a89e7351507eab206683521a8ca09a5902341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2935 : ℕ := Short.expand stream stride rawCell3240
def rawCell3241 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b0651be5caea029731fd2cd41d0d4ed95a9e22aa89e86809d009f1201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2936 : ℕ := Short.expand stream stride rawCell3241
def rawCell3242 : ℕ := by
  run_tac
    let w := short (thin 10 0x7b0a1a5120e3e1432a7684d139ad554ebaac5d6a40cd6aa4350941341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2937 : ℕ := Short.expand stream stride rawCell3242
def rawCell3243 : ℕ := by
  run_tac
    let w := short (thin 35 0xd76509ebe5e3304a46c19770392da14e56d2b955952954a9852aa725ac494b803e28b54928847ca9be5ca986c9710e32c47b0aa5014a28fe958a88518000a59e714b41540ea0e8611550d88921358a4293b6562788a89d3a0ea4529670282d13d0e013a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2938 : ℕ := Short.expand stream stride rawCell3243
def rawCell3244 : ℕ := by
  run_tac
    let w := short (thin 35 0xd8328a9ea5e3e5ca41ec2b74052da3fa56cdd2159182947928294510acd115806940a2d680925909a512099db2b13c45461c90a1f0a0253b41889e81809d059f120b9ebd4e89cd625cb5dbd06b3a8ad69553ae2b1758ce7eae79cd5741faac819ae5486a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2939 : ℕ := Short.expand stream stride rawCell3244
def rawCell3245 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3169)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2940 : ℕ := Short.expand stream stride rawCell3245
def rawCell3246 : ℕ := by
  run_tac
    let w := short (thin 10 0x19825188f94e86c9730e32ce688ad18621a39442a74e86a914a09c0a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2941 : ℕ := Short.expand stream stride rawCell3246
def rawCell3247 : ℕ := by
  run_tac
    let w := short (thin 10 0x21c6519ca20ea452b270284de3f5d519eba20e6ab3d5aea86b508fe341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2942 : ℕ := Short.expand stream stride rawCell3247
def rawCell3248 : ℕ := by
  run_tac
    let w := short (thin 10 0x21b25198620e3a743348a54dd375d0f535aa33d6a3f4d6a7ab50d0d6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2943 : ℕ := Short.expand stream stride rawCell3248
def rawCell3249 : ℕ := by
  run_tac
    let w := short (thin 28 0x66095023e515f2e5e4364a9871964e2a556970a540fa0f496430618834e510d2512079db28b3c4508e9d0b52294d38141a290d61d375bbc7eaf1ea693467acc839a9ce7ebb79cd6741fad07e9a2cf56a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2944 : ℕ := Short.expand stream stride rawCell3249
def rawCell3250 : ℕ := by
  run_tac
    let w := short (thin 40 0x86e96023e529f2e5c4364b7871954c1081dc54a951995d3634074b854a880a4d419522ab4313445368b0acd4394281f43c92c83cc310b1ca2104a24073b6536788ac1d3a08a4529a702874521a34c96a39a6d4ce9bac9e3f5bcaeea976ad7747ba8a8cf5110734b9cfd42f39a8e83f558fd341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2945 : ℕ := Short.expand stream stride rawCell3250
def rawCell3251 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f2e51a4b20e9db2b33c454e9ab5d51debaa95d6b39fae9e7350d07ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2946 : ℕ := Short.expand stream stride rawCell3251
def rawCell3252 : ℕ := by
  run_tac
    let w := short (thin 35 0xcc128a24a5e08f9447cb9770d92da1c656b0421571529546652a970aa955a18a2c28b50e50a07d09a4b20930c4307288452890a4ed9429e229874e81a914a59c0a0b14868f4d5ae25775dbb56b3a3dd69477ae2a57588f534ea33d5641cd2e73f5e3ce6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2947 : ℕ := Short.expand stream stride rawCell3252
def rawCell3253 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 3177)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2948 : ℕ := Short.expand stream stride rawCell3253
def rawCell3254 : ℕ := by
  run_tac
    let w := short (thin 10 0xf8a1d1614e45543222484c019ad4aeeba76ad6a388d6a78750d40ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2949 : ℕ := Short.expand stream stride rawCell3254
def rawCell3255 : ℕ := by
  run_tac
    let w := short (thin 10 0x1de8018084ae0859721f72ce48d0d4e421a1cfd6a939ae91cb50b29ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2950 : ℕ := Short.expand stream stride rawCell3255
def rawCell3256 : ℕ := by
  run_tac
    let w := short (thin 10 0x171801d2980e08497210b2cdebd0d4e4a1a9c842a919ae927350a396a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2951 : ℕ := Short.expand stream stride rawCell3256
def rawCell3257 : ℕ := by
  run_tac
    let w := short (thin 10 0x16a401d2780e0829721092cdeb10d505a1a9c942a905ae923350a4e6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2952 : ℕ := Short.expand stream stride rawCell3257
def rawCell3258 : ℕ := by
  run_tac
    let w := short (thin 10 0x16fc01d2580e0889721052cd6750d4fba1aa0b42a94bae920b50a466a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2953 : ℕ := Short.expand stream stride rawCell3258
def rawCell3259 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c740180d4ae0c19721112ce3bd0d0f3eba9f742abefae929750a416a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2954 : ℕ := Short.expand stream stride rawCell3259
def rawCell3260 : ℕ := by
  run_tac
    let w := short (thin 28 0x40b0108800151680e38e8095bf0252b605655c05006cafa3a0300352b692c0d00dca706a94b4c60083065b0444ad08295b1ba8623bd0bacea0f1e7d533ee84e82d09918ebb9dc42739a8517df52a52ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2955 : ℕ := Short.expand stream stride rawCell3260
def rawCell3261 : ℕ := by
  run_tac
    let w := short (thin 40 0x36b0208800291680c38e8175bf014e7601e56c0949381d9510072ae04a9f004cc3012a160314440341365cd5800200d97d47403c06a5b52581001b9460d52b698c0c060ca808895a1052f637503467a0359a40d1de8496750b9896a9092d760d5a8a7dd01505a0b231d433b880e73505afbea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2956 : ℕ := Short.expand stream stride rawCell3261
def rawCell3262 : ℕ := by
  run_tac
    let w := short (thin 10 0x11d401d2080ea4c03204b2ce4ad0d330a1a96442b43686a7ad008f26a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2957 : ℕ := Short.expand stream stride rawCell3262
def rawCell3263 : ℕ := by
  run_tac
    let w := short (thin 10 0xd3c01c9580ea6103349804d7490d313a1a66142b39a86a86d00cf5a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2958 : ℕ := Short.expand stream stride rawCell3263
def rawCell3264 : ℕ := by
  run_tac
    let w := short (thin 10 0xd0801c9600ea630334c204d7050d320a1a62742b3b886a73500d0da01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2959 : ℕ := Short.expand stream stride rawCell3264
def rawCell3265 : ℕ := by
  run_tac
    let w := short (thin 10 0x116801d1d00e06a9734c604e3a10d4ada1a64142a463aea77100ce6a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2960 : ℕ := Short.expand stream stride rawCell3265
def rawCell3266 : ℕ := by
  run_tac
    let w := short (thin 28 0x1ee01062601510c0e22d009342024f260566280551b00fa330314740364b00d01bca701b94b4e00081aa5b53180da6101aa0a8623a10bae0a0f95b412c8284d89d098db6bb9ca4273f08508c752cee201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2961 : ℕ := Short.expand stream stride rawCell3266
def rawCell3267 : ℕ := by
  run_tac
    let w := short (thin 40 0x26102062602910c0c22d017342014af001de4c093f001d81800731404a55c04c1a0128ad03142e0368880cc84802a3603d46603e8e80b4960100379460372b69c00c0354a8a6301b4c20754150327320318340d1d08497050bc77a0959d436f5880990501313a0b1b6d4339480e7e105918ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t2962 : ℕ := Short.expand stream stride rawCell3267
def wireM21R24S0 : ℕ × ℕ := by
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
    let x ← collect [3123, 267, 3125, 270, 3127, 273, 3129, 275, 3131, 278, 3133, 283]
    let y ← collect [3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM21R24S0 : Bundle.Follows s 1099511627776 wireM21R24S0.1 wireM21R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM21R24S1 : ℕ × ℕ := by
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
    let x ← collect [3135, 286, 3137, 290, 3139, 295, 3141, 29, 3168, 142, 3176, 145]
    let y ← collect [3136, 3137, 3138, 3139, 3140, 3141, 3142, 3168, 3169, 3176, 3177, 3181]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM21R24S1 : Bundle.Follows s 1099511627776 wireM21R24S1.1 wireM21R24S1.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM21R24S2 : ℕ × ℕ := by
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
    let x ← collect [3181, 147, 3184, 149, 3187, 3169, 3177]
    let y ← collect [3182, 3184, 3185, 3187, 3188, 3245, 3253]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM21R24S2 : Bundle.Follows s 1099511627776 wireM21R24S2.1 wireM21R24S2.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM21R15S0 : ℕ × ℕ := by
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
    let x ← collect [3169, 3177, 3182, 3185, 3188]
    let y ← collect [3170, 3178, 3183, 3186, 3189]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM21R15S0 : Bundle.Follows s 33554432 wireM21R15S0.1 wireM21R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM21R21S0 : ℕ × ℕ := by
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
    let x ← collect [3169, 3177]
    let y ← collect [3220, 3228]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM21R21S0 : Bundle.Follows s 34359738368 wireM21R21S0.1 wireM21R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

lemma q2819 : Good s t2819 := Bundle.recover ready fiveMask_ok wiredM21R24S0 0 (by decide) t2819 q2818 (by decide +kernel) (by decide +kernel)
lemma q2820 : Good s t2820 := Bundle.recover ready fiveMask_ok wiredM21R24S0 5 (by decide) t2820 p54 (by decide +kernel) (by decide +kernel)
lemma q2821 : Good s t2821 := Bundle.recover ready fiveMask_ok wiredM21R24S0 10 (by decide) t2821 q2820 (by decide +kernel) (by decide +kernel)
lemma q2822 : Good s t2822 := Bundle.recover ready fiveMask_ok wiredM21R24S0 15 (by decide) t2822 p55 (by decide +kernel) (by decide +kernel)
lemma q2823 : Good s t2823 := Bundle.recover ready fiveMask_ok wiredM21R24S0 20 (by decide) t2823 q2822 (by decide +kernel) (by decide +kernel)
lemma q2824 : Good s t2824 := Bundle.recover ready fiveMask_ok wiredM21R24S0 25 (by decide) t2824 p56 (by decide +kernel) (by decide +kernel)
lemma q2825 : Good s t2825 := Bundle.recover ready fiveMask_ok wiredM21R24S0 30 (by decide) t2825 q2824 (by decide +kernel) (by decide +kernel)
lemma q2826 : Good s t2826 := Bundle.recover ready fiveMask_ok wiredM21R24S0 35 (by decide) t2826 p57 (by decide +kernel) (by decide +kernel)
lemma q2827 : Good s t2827 := Bundle.recover ready fiveMask_ok wiredM21R24S0 40 (by decide) t2827 q2826 (by decide +kernel) (by decide +kernel)
lemma q2828 : Good s t2828 := Bundle.recover ready fiveMask_ok wiredM21R24S0 45 (by decide) t2828 p58 (by decide +kernel) (by decide +kernel)
lemma q2829 : Good s t2829 := Bundle.recover ready fiveMask_ok wiredM21R24S0 50 (by decide) t2829 q2828 (by decide +kernel) (by decide +kernel)
lemma q2830 : Good s t2830 := Bundle.recover ready fiveMask_ok wiredM21R24S0 55 (by decide) t2830 p59 (by decide +kernel) (by decide +kernel)
def cells48 : List ℕ := [rawCell3072, rawCell3073, rawCell3074, rawCell3075, rawCell3076, rawCell3077, rawCell3078, rawCell3079, rawCell3080, rawCell3081, rawCell3082, rawCell3083, rawCell3084, rawCell3085, rawCell3086, rawCell3087, rawCell3088, rawCell3089, rawCell3090, rawCell3091, rawCell3092, rawCell3093, rawCell3094, rawCell3095, rawCell3096, rawCell3097, rawCell3098, rawCell3099, rawCell3100, rawCell3101, rawCell3102, rawCell3103, rawCell3104, rawCell3105, rawCell3106, rawCell3107, rawCell3108, rawCell3109, rawCell3110, rawCell3111, rawCell3112, rawCell3113, rawCell3114, rawCell3115, rawCell3116, rawCell3117, rawCell3118, rawCell3119, rawCell3120, rawCell3121, rawCell3122, rawCell3123, rawCell3124, rawCell3125, rawCell3126, rawCell3127, rawCell3128, rawCell3129, rawCell3130, rawCell3131, rawCell3132, rawCell3133, rawCell3134, rawCell3135]
def group48 : Short.Bucket s stream stride := ⟨cells48,by decide +kernel,directPush (x:=rawCell3072) (by decide +kernel) q2767 (directPush (x:=rawCell3073) (by decide +kernel) q2768 (directPush (x:=rawCell3074) (by decide +kernel) q2769 (directPush (x:=rawCell3075) (by decide +kernel) q2770 (directPush (x:=rawCell3076) (by decide +kernel) q2771 (directPush (x:=rawCell3077) (by decide +kernel) q2772 (directPush (x:=rawCell3078) (by decide +kernel) q2773 (directPush (x:=rawCell3079) (by decide +kernel) q2774 (directPush (x:=rawCell3080) (by decide +kernel) q2775 (directPush (x:=rawCell3081) (by decide +kernel) q2776 (directPush (x:=rawCell3082) (by decide +kernel) q2777 (directPush (x:=rawCell3083) (by decide +kernel) q2778 (directPush (x:=rawCell3084) (by decide +kernel) q2779 (directPush (x:=rawCell3085) (by decide +kernel) q2780 (directPush (x:=rawCell3086) (by decide +kernel) q2781 (directPush (x:=rawCell3087) (by decide +kernel) q2782 (directPush (x:=rawCell3088) (by decide +kernel) q2783 (directPush (x:=rawCell3089) (by decide +kernel) q2784 (directPush (x:=rawCell3090) (by decide +kernel) q2785 (directPush (x:=rawCell3091) (by decide +kernel) q2786 (directPush (x:=rawCell3092) (by decide +kernel) q2787 (directPush (x:=rawCell3093) (by decide +kernel) q2788 (directPush (x:=rawCell3094) (by decide +kernel) q2789 (directPush (x:=rawCell3095) (by decide +kernel) q2790 (directPush (x:=rawCell3096) (by decide +kernel) q2791 (directPush (x:=rawCell3097) (by decide +kernel) q2792 (directPush (x:=rawCell3098) (by decide +kernel) q2793 (directPush (x:=rawCell3099) (by decide +kernel) q2794 (directPush (x:=rawCell3100) (by decide +kernel) q2795 (directPush (x:=rawCell3101) (by decide +kernel) q2796 (directPush (x:=rawCell3102) (by decide +kernel) q2797 (directPush (x:=rawCell3103) (by decide +kernel) q2798 (directPush (x:=rawCell3104) (by decide +kernel) q2799 (directPush (x:=rawCell3105) (by decide +kernel) q2800 (directPush (x:=rawCell3106) (by decide +kernel) q2801 (directPush (x:=rawCell3107) (by decide +kernel) q2802 (directPush (x:=rawCell3108) (by decide +kernel) q2803 (directPush (x:=rawCell3109) (by decide +kernel) q2804 (directPush (x:=rawCell3110) (by decide +kernel) q2805 (directPush (x:=rawCell3111) (by decide +kernel) q2806 (directPush (x:=rawCell3112) (by decide +kernel) q2807 (directPush (x:=rawCell3113) (by decide +kernel) q2808 (directPush (x:=rawCell3114) (by decide +kernel) q2809 (directPush (x:=rawCell3115) (by decide +kernel) q2810 (directPush (x:=rawCell3116) (by decide +kernel) q2811 (directPush (x:=rawCell3117) (by decide +kernel) q2812 (directPush (x:=rawCell3118) (by decide +kernel) q2813 (directPush (x:=rawCell3119) (by decide +kernel) q2814 (directPush (x:=rawCell3120) (by decide +kernel) q2815 (directPush (x:=rawCell3121) (by decide +kernel) q2816 (directPush (x:=rawCell3122) (by decide +kernel) q2817 (directPush (x:=rawCell3123) (by decide +kernel) q2818 (directPush (x:=rawCell3124) (by decide +kernel) q2819 (directPush (x:=rawCell3125) (by decide +kernel) q2820 (directPush (x:=rawCell3126) (by decide +kernel) q2821 (directPush (x:=rawCell3127) (by decide +kernel) q2822 (directPush (x:=rawCell3128) (by decide +kernel) q2823 (directPush (x:=rawCell3129) (by decide +kernel) q2824 (directPush (x:=rawCell3130) (by decide +kernel) q2825 (directPush (x:=rawCell3131) (by decide +kernel) q2826 (directPush (x:=rawCell3132) (by decide +kernel) q2827 (directPush (x:=rawCell3133) (by decide +kernel) q2828 (directPush (x:=rawCell3134) (by decide +kernel) q2829 (directPush (x:=rawCell3135) (by decide +kernel) q2830 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2831 : Good s t2831 := Bundle.recover ready fiveMask_ok wiredM21R24S1 0 (by decide) t2831 q2830 (by decide +kernel) (by decide +kernel)
lemma q2832 : Good s t2832 := Bundle.recover ready fiveMask_ok wiredM21R24S1 5 (by decide) t2832 p60 (by decide +kernel) (by decide +kernel)
lemma q2833 : Good s t2833 := Bundle.recover ready fiveMask_ok wiredM21R24S1 10 (by decide) t2833 q2832 (by decide +kernel) (by decide +kernel)
lemma q2834 : Good s t2834 := Bundle.recover ready fiveMask_ok wiredM21R24S1 15 (by decide) t2834 p62 (by decide +kernel) (by decide +kernel)
lemma q2835 : Good s t2835 := Bundle.recover ready fiveMask_ok wiredM21R24S1 20 (by decide) t2835 q2834 (by decide +kernel) (by decide +kernel)
lemma q2836 : Good s t2836 := Bundle.recover ready fiveMask_ok wiredM21R24S1 25 (by decide) t2836 p64 (by decide +kernel) (by decide +kernel)
lemma q2837 : Good s t2837 := Bundle.recover ready fiveMask_ok wiredM21R24S1 30 (by decide) t2837 q2836 (by decide +kernel) (by decide +kernel)
lemma q2838 : Good s t2838 := shift hs t2838 2199023255552 0x39490074e50003000f350057d7000e00101500583a001900113500585e0013000dc80031a5001a000de7003202001a000de3003204001500135a003333001a000f140032ea00010012c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2839 : Good s t2839 := shift hs t2839 2199056809984 0xee80074e50003000d5f0057d7000e000e4b00583a0019000daa00585e0013000f550031a5001a000efa003202001a000f9800320400150013e8003333001a000fd40032ea00010012bb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2840 : Good s t2840 := shift hs t2840 2199056809985 0xdaa0074e50003000f980057d7000e000fd400583a00190012bb00585e0013001a950031a5001a001b1b003202001a001f7d0032040015002019003333001a00201d0032ea00010023ef0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2841 : Good s t2841 := shift hs t2841 2199056809986 0x12bb0074e50003001f7d0057d7000e00201d00583a00190023ef00585e001300334f0031a5001a003389003202001a0036080032040015003622003333001a0036470032ea00010039570033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2842 : Good s t2842 := shift hs t2842 2199056810017 0xfd40074e50003001b1b0057d7000e00201900583a001900201d00585e001300317a0031a5001a00338f003202001a003389003204001500363c003333001a0036220032ea00010036470033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2843 : Good s t2843 := shift hs t2843 2199056810016 0xe4b0074e50003000efa0057d7000e0013e800583a0019000fd400585e0013001a8a0031a5001a001f4f003202001a001b1b00320400150023ec003333001a0020190032ea000100201d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2844 : Good s t2844 := shift hs t2844 2199056810048 0x13e80074e50003001f4f0057d7000e0023ec00583a001900201900585e00130033460031a5001a003610003202001a00338f0032040015003958003333001a00363c0032ea00010036220033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2845 : Good s t2845 := shift hs t2845 1099511627776 0x5ed40074e500080034630057d7000500347a0057fa001c00349f00583a00090034d100585e0012000c7100323f0015000cd4003192000a00106b003290000f000d090031f40018000d25003202000d000d4f003204001a000fd90032a90007000d3e00321e0005000d5000324800020011240033330016000df40032ea000d0012540033b6000d000e320016ab0018000c7c0012d80017000c9100130d000f000efc0017b80009000cae0013d10013000eda0017f60013000f180017f4001b000cd30013bb0013000f0000182600140013ab00235e000500102d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2846 : Good s t2846 := shift hs t2846 2199023255552 0x39490074e50008000f350057d70005000f8d0057fa001c00101500583a000900113500585e0012000d3800323f0015000dab003192000a001092003290000f000d9c0031f40018000de7003202000d000de3003204001a0011360032a90007000e6400321e0005000e3b003248000200135a0033330016000f140032ea000d0012c00033b6000d0012a10016ab00180010130012d8001700100100130d000f0013830017b800090010190013d100130013560017f600130014080017f4001b0010720013bb001300138f001826001400195400235e0005001557001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2847 : Good s t2847 := shift hs t2847 2199056809984 0xee80074e50008000d5f0057d70005000dab0057fa001c000e4b00583a0009000daa00585e0012000e7400323f0015001582003192000a001214003290000f000ea80031f40018000efa003202000d000f98003204001a0012710032a90007000fb100321e0005000f7c00324800020013e80033330016000fd40032ea000d0012bb0033b6000d001ee80016ab0018001a8a0012d80017001a9500130d000f001f4f0017b80009001b1b0013d10013001f7d0017f60013001f950017f4001b001b7b0013bb0013001fa700182600140023ec00235e0005002019001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2848 : Good s t2848 := shift hs t2848 2199056810016 0xe4b0074e50008000efa0057d70005000fb10057fa001c0013e800583a0009000fd400585e0012001d3500323f0015002215003192000a001f33003290000f001a9d0031f40018001f4f003202000d001b1b003204001a001f8c0032a90007001f9500321e0005001b7b00324800020023ec00333300160020190032ea000d00201d0033b6000d0033480016ab00180033460012d8001700317a00130d000f0036100017b8000900338f0013d100130033890017f600130036180017f4001b00338c0013bb00130033a7001826001400395800235e000500363c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2849 : Good s t2849 := shift hs t2849 1099511627776 0x34b700587b00100034630057d7000a00347a0057fa001800349f00583a00170034d100585e000a00101500349f0007000c7100323f0012000ca60031ac001d000cb70031a80003000cd40031920012000cec0031cd0009000cfa0031ba0012000d260031a60018000cf20031a5000d000d3b0031db0019000d400031f9000200106b003290001e000d090031f4000f000d250032020016000d4f0032040010000fd90032a90003000d3e00321e000d000d5000324800180011240033330008000df40032ea000d0012540033b6001d000e320016ab0006000c6800127c0003000c5e0012fc0006000c7c0012d80012000c9100130d0017000f4c001a5b0009000cf50015e2001b000fa5001a890002000cae0013d10002000eda0017f6000b000f180017f40001000cd30013bb0003000f00001826000b0013ab00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2850 : Good s t2850 := shift hs t2850 2199023255552 0xee800587b0010000f350057d7000a000f8d0057fa001800101500583a001700113500585e000a0012e800349f0007000d3800323f0012000ddc0031ac001d000d5f0031a80003000dab0031920012000e4b0031cd0009000daa0031ba0012000d720031a60018000dc80031a5000d000eae0031db0019000e830031f90002001092003290001e000d9c0031f4000f000de70032020016000de300320400100011360032a90003000e6400321e000d000e3b003248001800135a0033330008000f140032ea000d0012c00033b6001d0012a10016ab0006000f8700127c0003000f810012fc00060010130012d8001200100100130d0017001422001a5b00090010810015e2001b001419001a8900020010190013d100020013560017f6000b0014080017f400010010720013bb000300138f001826000b00195400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2851 : Good s t2851 := shift hs t2851 2199056809984 0x145d00587b0010000d5f0057d7000a000dab0057fa0018000e4b00583a0017000daa00585e000a0016ba00349f0007000e7400323f00120017e60031ac001d0014610031a8000300158200319200120018910031cd00090015fa0031ba0012000eac0031a60018000f550031a5000d000fc20031db0019000f880031f90002001214003290001e000ea80031f4000f000efa0032020016000f9800320400100012710032a90003000fb100321e000d000f7c00324800180013e80033330008000fd40032ea000d0012bb0033b6001d001ee80016ab0006001a1d00127c0003001ac30012fc0006001a8a0012d80012001a9500130d0017001f19001a5b0009001aea0015e2001b001fd4001a890002001b1b0013d10002001f7d0017f6000b001f950017f40001001b7b0013bb0003001fa7001826000b0023ec00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2852 : Good s t2852 := shift hs t2852 2199056810016 0x189100587b0010000efa0057d7000a000fb10057fa00180013e800583a0017000fd400585e000a00258d00349f0007001d3500323f00120022230031ac001d00219e0031a8000300221500319200120025e90031cd00090022a20031ba0012001a1d0031a60018001a8a0031a5000d001f190031db0019001aea0031f90002001f33003290001e001a9d0031f4000f001f4f0032020016001b1b0032040010001f8c0032a90003001f9500321e000d001b7b00324800180023ec00333300080020190032ea000d00201d0033b6001d0033480016ab000600335900127c000300317f0012fc00060033460012d8001200317a00130d00170035ea001a5b000900337b0015e2001b003361001a89000200338f0013d100020033890017f6000b0036180017f4000100338c0013bb00030033a7001826000b00395800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2853 : Good s t2853 := shift hs t2853 2199056811009 0xf7c0074e50003001b0f0057d7000e001b7b00583a0019001fa700585e001300336b0031a5001a0031b3003202001a00339f003204001500338c003333001a0033a70032ea000100360d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2854 : Good s t2854 := shift hs t2854 2199056811040 0xfb10074e50003001a9d0057d7000e001f9500583a0019001b7b00585e001300333b0031a5001a003382003202001a0031b30032040015003618003333001a00338c0032ea00010033a70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2855 : Good s t2855 := shift hs t2855 2199056811008 0xdab0074e50008000ea80057d700050012710057fa001c000fb100583a0009000f7c00585e001200193500323f0015002631003192000a00212c003290000f0020f40031f40018001a9d003202000d001b0f003204001a00254f0032a90007001f8c00321e0005001ff70032480002001f950033330016001b7b0032ea000d001fa70033b6000d00331d0016ab001800333b0012d8001700336b00130d000f0033820017b800090031b30013d1001300339f0017f600130035ef0017f4001b0033a50013bb001300361a001826001400361800235e000500338c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2856 : Good s t2856 := shift hs t2856 2199056811008 0x158200587b0010000ea80057d7000a0012710057fa0018000fb100583a0017000f7c00585e000a00228e00349f000700193500323f00120021730031ac001d0021f00031a8000300263100319200120022150031cd00090022790031ba00120019fc0031a60018001f220031a5000d001a8a0031db0019001a950031f9000200212c003290001e0020f40031f4000f001a9d0032020016001b0f003204001000254f0032a90003001f8c00321e000d001ff70032480018001f950033330008001b7b0032ea000d001fa70033b6001d00331d0016ab000600316700127c000300316e0012fc000600333b0012d8001200336b00130d0017003346001a5b000900317a0015e2001b00334f001a8900020031b30013d1000200339f0017f6000b0035ef0017f400010033a50013bb000300361a001826000b00361800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2857 : Good s t2857 := shift hs t2857 2199056811008 0xdab0074e50003000ea80057d7000e000fb100583a0019000f7c00585e0013001f220031a5001a001a9d003202001a001b0f0032040015001f95003333001a001b7b0032ea0001001fa70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2858 : Good s t2858 := shift hs t2858 2199056812032 0x12710074e500030020f40057d7000e001f8c00583a0019001ff700585e001300362c0031a5001a0033e6003202001a0033f300320400150035ef003333001a0033a50032ea000100361a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2859 : Good s t2859 := shift hs t2859 1099511627776 0x5ed40074e500020034510057e4001c0034630057d7000400347a0057fa001b00349f00583a00160034d100585e000d00101500349f0015000c7100323f000a000ca60031ac000a000cd40031920015000d260031a60018000d3b0031db0005000d400031f9000200106b0032900013000d090031f40009000d250032020018000d4f0032040011000fd90032a90014000d3e00321e0002000d50003248000c0011240033330006000df40032ea000b0012540033b6000b000e320016ab0007000e190016fc0018000f4c001a5b001b000cf50015e20013000fa5001a890014000c6f00139a0018000c8a0013970011000efc0017b8000e000cae0013d1000b000eda0017f6000b000f180017f4001c000cd30013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2860 : Good s t2860 := shift hs t2860 2199023255552 0x39490074e50002000f7b0057e4001c000f350057d70004000f8d0057fa001b00101500583a001600113500585e000d0012e800349f0015000d3800323f000a000ddc0031ac000a000dab0031920015000d720031a60018000eae0031db0005000e830031f900020010920032900013000d9c0031f40009000de70032020018000de300320400110011360032a90014000e6400321e0002000e3b003248000c00135a0033330006000f140032ea000b0012c00033b6000b0012a10016ab00070013530016fc0018001422001a5b001b0010810015e20013001419001a890014000f9e00139a0018000fc500139700110013830017b8000e0010190013d1000b0013560017f6000b0014080017f4001c0010720013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2861 : Good s t2861 := shift hs t2861 2199056809984 0xee80074e50002000ddc0057e4001c000d5f0057d70004000dab0057fa001b000e4b00583a0016000daa00585e000d0016ba00349f0015000e7400323f000a0017e60031ac000a0015820031920015000eac0031a60018000fc20031db0005000f880031f900020012140032900013000ea80031f40009000efa0032020018000f9800320400110012710032a90014000fb100321e0002000f7c003248000c0013e80033330006000fd40032ea000b0012bb0033b6000b001ee80016ab0007001f220016fc0018001f19001a5b001b001aea0015e20013001fd4001a890014001a9d00139a0018001b0f0013970011001f4f0017b8000e001b1b0013d1000b001f7d0017f6000b001f950017f4001c001b7b0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2862 : Good s t2862 := shift hs t2862 2199056811008 0xdab0074e50002000f550057e4001c000ea80057d700040012710057fa001b000fb100583a0016000f7c00585e000d00228e00349f001500193500323f000a0021730031ac000a00263100319200150019fc0031a60018001a8a0031db0005001a950031f9000200212c00329000130020f40031f40009001a9d0032020018001b0f003204001100254f0032a90014001f8c00321e0002001ff7003248000c001f950033330006001b7b0032ea000b001fa70033b6000b00331d0016ab000700362c0016fc0018003346001a5b001b00317a0015e2001300334f001a8900140033e600139a00180033f300139700110033820017b8000e0031b30013d1000b00339f0017f6000b0035ef0017f4001c0033a50013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2863 : Good s t2863 := Bundle.recover ready fiveMask_ok wiredM21R24S1 35 (by decide) t2863 p15 (by decide +kernel) (by decide +kernel)
lemma q2864 : Good s t2864 := Bundle.recover ready fiveMask_ok wiredM21R24S1 40 (by decide) t2864 q2863 (by decide +kernel) (by decide +kernel)
lemma q2865 : Good s t2865 := Bundle.recover ready fiveMask_ok wiredM21R15S0 0 (by decide) t2865 q2864 (by decide +kernel) (by decide +kernel)
lemma q2866 : Good s t2866 := shift hs t2866 2199056842753 0xf980074e50003001fa80057d7000e001b1b00583a0019001f7d00585e001300316e0031a5001a00339a003202001a003614003204001500338f003333001a0033890032ea00010036080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2867 : Good s t2867 := shift hs t2867 2199056842784 0xefa0074e50003001f330057d7000e001f4f00583a0019001b1b00585e00130031670031a5001a00361b003202001a00339a0032040015003610003333001a00338f0032ea00010033890033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2868 : Good s t2868 := shift hs t2868 2199056842752 0xd5f0074e500080012140057d70005000ea80057fa001c000efa00583a0009000f9800585e001200189700323f00150021f0003192000a00252f003290000f00212c0031f40018001f33003202000d001fa8003204001a0020f40032a90007001a9d00321e0005001b0f0032480002001f4f0033330016001b1b0032ea000d001f7d0033b6000d0035d50016ab00180031670012d8001700316e00130d000f00361b0017b8000900339a0013d100130036140017f600130033820017f4001b0031b30013bb001300339f001826001400361000235e000500338f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2869 : Good s t2869 := shift hs t2869 2199056843776 0xea80074e5000300212c0057d7000e001a9d00583a0019001b0f00585e00130033ac0031a5001a0033ea003202001a0033d80032040015003382003333001a0031b30032ea000100339f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2870 : Good s t2870 := shift hs t2870 2199056842752 0xd5f0074e50002000eac0057e4001c0012140057d70004000ea80057fa001b000efa00583a0016000f9800585e000d001fb700349f001500189700323f000a0021690031ac000a0021f00031920015001e790031a60018001a1d0031db0005001ac30031f9000200252f003290001300212c0031f40009001f330032020018001fa800320400110020f40032a90014001a9d00321e0002001b0f003248000c001f4f0033330006001b1b0032ea000b001f7d0033b6000b0035d50016ab00070033ac0016fc0018003359001a5b001b00317f0015e20013003376001a8900140033ea00139a00180033d8001397001100361b0017b8000e00339a0013d1000b0036140017f6000b0033820017f4001c0031b30013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2871 : Good s t2871 := Bundle.recover ready fiveMask_ok wiredM21R24S1 45 (by decide) t2871 p22 (by decide +kernel) (by decide +kernel)
lemma q2872 : Good s t2872 := Bundle.recover ready fiveMask_ok wiredM21R24S1 50 (by decide) t2872 q2871 (by decide +kernel) (by decide +kernel)
lemma q2873 : Good s t2873 := Bundle.recover ready fiveMask_ok wiredM21R15S0 5 (by decide) t2873 q2872 (by decide +kernel) (by decide +kernel)
lemma q2874 : Good s t2874 := shift hs t2874 2199056842752 0xd5f0074e500030012140057d7000e000efa00583a0019000f9800585e00130019fc0031a5001a001f33003202001a001fa80032040015001f4f003333001a001b1b0032ea0001001f7d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2875 : Good s t2875 := shift hs t2875 2199056875520 0x12140074e5000300252f0057d7000e001f3300583a0019001fa800585e001300339d0031a5001a00364a003202001a00365c003204001500361b003333001a00339a0032ea00010036140033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2876 : Good s t2876 := Bundle.recover ready fiveMask_ok wiredM21R24S1 55 (by decide) t2876 p23 (by decide +kernel) (by decide +kernel)
lemma q2877 : Good s t2877 := Bundle.recover ready fiveMask_ok wiredM21R24S2 0 (by decide) t2877 q2876 (by decide +kernel) (by decide +kernel)
lemma q2878 : Good s t2878 := Bundle.recover ready fiveMask_ok wiredM21R15S0 10 (by decide) t2878 q2877 (by decide +kernel) (by decide +kernel)
lemma q2879 : Good s t2879 := Bundle.recover ready fiveMask_ok wiredM21R24S2 5 (by decide) t2879 p24 (by decide +kernel) (by decide +kernel)
lemma q2880 : Good s t2880 := Bundle.recover ready fiveMask_ok wiredM21R24S2 10 (by decide) t2880 q2879 (by decide +kernel) (by decide +kernel)
lemma q2881 : Good s t2881 := Bundle.recover ready fiveMask_ok wiredM21R15S0 15 (by decide) t2881 q2880 (by decide +kernel) (by decide +kernel)
lemma q2882 : Good s t2882 := Bundle.recover ready fiveMask_ok wiredM21R24S2 15 (by decide) t2882 p25 (by decide +kernel) (by decide +kernel)
lemma q2883 : Good s t2883 := Bundle.recover ready fiveMask_ok wiredM21R24S2 20 (by decide) t2883 q2882 (by decide +kernel) (by decide +kernel)
lemma q2884 : Good s t2884 := Bundle.recover ready fiveMask_ok wiredM21R15S0 20 (by decide) t2884 q2883 (by decide +kernel) (by decide +kernel)
lemma q2885 : Good s t2885 := shift hs t2885 2199057858561 0xf880074e50003001ac30057d7000e001aea00583a0019001fd400585e00130033780031a5001a00317f003202001a003376003204001500337b003333001a0033610032ea00010035e50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2886 : Good s t2886 := shift hs t2886 2199057858592 0xfc20074e50003001a1d0057d7000e001f1900583a0019001aea00585e001300335d0031a5001a003359003202001a00317f00320400150035ea003333001a00337b0032ea00010033610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2887 : Good s t2887 := shift hs t2887 2199057858560 0xddc0074e50008000eac0057d70005000f550057fa001c000fc200583a0009000f8800585e00120018d000323f0015002173003192000a001e79003290000f0019fc0031f40018001a1d003202000d001ac3003204001a001f220032a90007001a8a00321e0005001a950032480002001f190033330016001aea0032ea000d001fd40033b6000d00371c0016ab001800335d0012d8001700337800130d000f0033590017b8000900317f0013d100130033760017f600130033460017f4001b00317a0013bb001300334f00182600140035ea00235e000500337b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2888 : Good s t2888 := shift hs t2888 2199057858560 0x17e600587b0010000eac0057d7000a000f550057fa0018000fc200583a0017000f8800585e000a0021b800349f00070018d000323f00120026ce0031ac001d0021690031a8000300217300319200120022230031cd00090022430031ba0012001ee80031a60018001f8b0031a5000d001f670031db00190020340031f90002001e79003290001e0019fc0031f4000f001a1d0032020016001ac30032040010001f220032a90003001a8a00321e000d001a950032480018001f190033330008001aea0032ea000d001fd40033b6001d00371c0016ab000600334800127c00030033450012fc000600335d0012d8001200337800130d00170035dc001a5b00090033680015e2001b0035fc001a89000200317f0013d100020033760017f6000b0033460017f4000100317a0013bb000300334f001826000b0035ea00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2889 : Good s t2889 := shift hs t2889 2199057859584 0xf550074e500030019fc0057d7000e001a8a00583a0019001a9500585e00130035ed0031a5001a003167003202001a00316e0032040015003346003333001a00317a0032ea000100334f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2890 : Good s t2890 := shift hs t2890 2199057858560 0xddc0074e500020013a80057e4001c000eac0057d70004000f550057fa001b000fc200583a0016000f8800585e000d0021b800349f00150018d000323f000a0026ce0031ac000a0021730031920015001ee80031a60018001f670031db00050020340031f90002001e7900329000130019fc0031f40009001a1d0032020018001ac30032040011001f220032a90014001a8a00321e0002001a95003248000c001f190033330006001aea0032ea000b001fd40033b6000b00371c0016ab00070035ed0016fc00180035dc001a5b001b0033680015e200130035fc001a89001400316700139a001800316e00139700110033590017b8000e00317f0013d1000b0033760017f6000b0033460017f4001c00317a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2891 : Good s t2891 := shift hs t2891 2199057891328 0xeac0074e50003001e790057d7000e001a1d00583a0019001ac300585e001300331d0031a5001a00335a003202001a00334d0032040015003359003333001a00317f0032ea00010033760033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2892 : Good s t2892 := shift hs t2892 2199057858560 0xddc0074e50003000eac0057d7000e000fc200583a0019000f8800585e0013001f8b0031a5001a001a1d003202001a001ac30032040015001f19003333001a001aea0032ea0001001fd40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2893 : Good s t2893 := shift hs t2893 2199058907136 0x13a80074e50003001ee80057d7000e001f6700583a001900203400585e001300385c0031a5001a003348003202001a00334500320400150035dc003333001a0033680032ea00010035fc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2894 : Good s t2894 := shift hs t2894 2200096997376 0xe8e0074e50003000d070057d7000e000d7900583a0019000d6400585e0013000e520031a5001a000e5b003202001a000e4e0032040015001346003333001a000f7f0032ea00010011fb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells49 : List ℕ := [rawCell3136, rawCell3137, rawCell3138, rawCell3139, rawCell3140, rawCell3141, rawCell3142, rawCell3143, rawCell3144, rawCell3145, rawCell3146, rawCell3147, rawCell3148, rawCell3149, rawCell3150, rawCell3151, rawCell3152, rawCell3153, rawCell3154, rawCell3155, rawCell3156, rawCell3157, rawCell3158, rawCell3159, rawCell3160, rawCell3161, rawCell3162, rawCell3163, rawCell3164, rawCell3165, rawCell3166, rawCell3167, rawCell3168, rawCell3169, rawCell3170, rawCell3171, rawCell3172, rawCell3173, rawCell3174, rawCell3175, rawCell3176, rawCell3177, rawCell3178, rawCell3179, rawCell3180, rawCell3181, rawCell3182, rawCell3183, rawCell3184, rawCell3185, rawCell3186, rawCell3187, rawCell3188, rawCell3189, rawCell3190, rawCell3191, rawCell3192, rawCell3193, rawCell3194, rawCell3195, rawCell3196, rawCell3197, rawCell3198, rawCell3199]
def group49 : Short.Bucket s stream stride := ⟨cells49,by decide +kernel,directPush (x:=rawCell3136) (by decide +kernel) q2831 (directPush (x:=rawCell3137) (by decide +kernel) q2832 (directPush (x:=rawCell3138) (by decide +kernel) q2833 (directPush (x:=rawCell3139) (by decide +kernel) q2834 (directPush (x:=rawCell3140) (by decide +kernel) q2835 (directPush (x:=rawCell3141) (by decide +kernel) q2836 (directPush (x:=rawCell3142) (by decide +kernel) q2837 (directPush (x:=rawCell3143) (by decide +kernel) q2838 (directPush (x:=rawCell3144) (by decide +kernel) q2839 (directPush (x:=rawCell3145) (by decide +kernel) q2840 (directPush (x:=rawCell3146) (by decide +kernel) q2841 (directPush (x:=rawCell3147) (by decide +kernel) q2842 (directPush (x:=rawCell3148) (by decide +kernel) q2843 (directPush (x:=rawCell3149) (by decide +kernel) q2844 (directPush (x:=rawCell3150) (by decide +kernel) q2845 (directPush (x:=rawCell3151) (by decide +kernel) q2846 (directPush (x:=rawCell3152) (by decide +kernel) q2847 (directPush (x:=rawCell3153) (by decide +kernel) q2848 (directPush (x:=rawCell3154) (by decide +kernel) q2849 (directPush (x:=rawCell3155) (by decide +kernel) q2850 (directPush (x:=rawCell3156) (by decide +kernel) q2851 (directPush (x:=rawCell3157) (by decide +kernel) q2852 (directPush (x:=rawCell3158) (by decide +kernel) q2853 (directPush (x:=rawCell3159) (by decide +kernel) q2854 (directPush (x:=rawCell3160) (by decide +kernel) q2855 (directPush (x:=rawCell3161) (by decide +kernel) q2856 (directPush (x:=rawCell3162) (by decide +kernel) q2857 (directPush (x:=rawCell3163) (by decide +kernel) q2858 (directPush (x:=rawCell3164) (by decide +kernel) q2859 (directPush (x:=rawCell3165) (by decide +kernel) q2860 (directPush (x:=rawCell3166) (by decide +kernel) q2861 (directPush (x:=rawCell3167) (by decide +kernel) q2862 (directPush (x:=rawCell3168) (by decide +kernel) q2863 (directPush (x:=rawCell3169) (by decide +kernel) q2864 (directPush (x:=rawCell3170) (by decide +kernel) q2865 (directPush (x:=rawCell3171) (by decide +kernel) q2866 (directPush (x:=rawCell3172) (by decide +kernel) q2867 (directPush (x:=rawCell3173) (by decide +kernel) q2868 (directPush (x:=rawCell3174) (by decide +kernel) q2869 (directPush (x:=rawCell3175) (by decide +kernel) q2870 (directPush (x:=rawCell3176) (by decide +kernel) q2871 (directPush (x:=rawCell3177) (by decide +kernel) q2872 (directPush (x:=rawCell3178) (by decide +kernel) q2873 (directPush (x:=rawCell3179) (by decide +kernel) q2874 (directPush (x:=rawCell3180) (by decide +kernel) q2875 (directPush (x:=rawCell3181) (by decide +kernel) q2876 (directPush (x:=rawCell3182) (by decide +kernel) q2877 (directPush (x:=rawCell3183) (by decide +kernel) q2878 (directPush (x:=rawCell3184) (by decide +kernel) q2879 (directPush (x:=rawCell3185) (by decide +kernel) q2880 (directPush (x:=rawCell3186) (by decide +kernel) q2881 (directPush (x:=rawCell3187) (by decide +kernel) q2882 (directPush (x:=rawCell3188) (by decide +kernel) q2883 (directPush (x:=rawCell3189) (by decide +kernel) q2884 (directPush (x:=rawCell3190) (by decide +kernel) q2885 (directPush (x:=rawCell3191) (by decide +kernel) q2886 (directPush (x:=rawCell3192) (by decide +kernel) q2887 (directPush (x:=rawCell3193) (by decide +kernel) q2888 (directPush (x:=rawCell3194) (by decide +kernel) q2889 (directPush (x:=rawCell3195) (by decide +kernel) q2890 (directPush (x:=rawCell3196) (by decide +kernel) q2891 (directPush (x:=rawCell3197) (by decide +kernel) q2892 (directPush (x:=rawCell3198) (by decide +kernel) q2893 (directPush (x:=rawCell3199) (by decide +kernel) q2894 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2895 : Good s t2895 := shift hs t2895 2200096997377 0xd640074e50003000e4e0057d7000e000f7f00583a00190011fb00585e00130019e20031a5001a001a0a003202001a001e450032040015001fa3003333001a001f0e0032ea000100232d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2896 : Good s t2896 := shift hs t2896 2200096997378 0x11fb0074e50003001e450057d7000e001f0e00583a001900232d00585e00130032f80031a5001a003328003202001a0035ca00320400150035da003333001a0035cc0032ea00010038a30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2897 : Good s t2897 := shift hs t2897 2200097030145 0xe4e0074e50003001e460057d7000e001a0a00583a0019001e4500585e001300312f0031a5001a00332c003202001a0035b2003204001500332f003333001a0033280032ea00010035ca0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2898 : Good s t2898 := shift hs t2898 2200098045952 0xd410074e50003000dc50057d7000e000fe600583a0019000eeb00585e0013001e9c0031a5001a001a28003202001a0019720032040015001f7c003333001a001af60032ea0001001e8a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2899 : Good s t2899 := shift hs t2899 2200098046976 0xe520074e500030018d70057d7000e001a4b00583a00190019e200585e001300354b0031a5001a003124003202001a00312f00320400150032cd003333001a00312c0032ea00010032f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2900 : Good s t2900 := shift hs t2900 2233382993920 0xf5d0074e50003000c9c0057d7000e000d3800583a0019000d6100585e0013000d9d0031a5001a000d8e003202001a000da500320400150011c7003333001a000ea90032ea00010011ba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2901 : Good s t2901 := shift hs t2901 2233382993952 0xd380074e50003000d8e0057d7000e0011c700583a0019000ea900585e00130018420031a5001a001c93003202001a0018ff0032040015002289003333001a001ed60032ea0001001ec60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2902 : Good s t2902 := shift hs t2902 2233382993953 0xea90074e500030018ff0057d7000e001ed600583a0019001ec600585e00130030800031a5001a00325b003202001a0032520032040015003520003333001a0035250032ea000100350b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2903 : Good s t2903 := shift hs t2903 2233382993984 0x11c70074e50003001c930057d7000e00228900583a0019001ed600585e00130031d10031a5001a00341c003202001a00325b0032040015003818003333001a0035200032ea00010035250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2904 : Good s t2904 := shift hs t2904 2233382993920 0xf5d0074e50008000c9c0057d70005000cc00057fa001c000d3800583a0009000d6100585e001200123e00323f0015000da7003192000a001054003290000f000d730031f40018000d8e003202000d000da5003204001a0010ab0032a90007000dc600321e0005000de000324800020011c70033330016000ea90032ea000d0011ba0033b6000d001c320016ab00180018420012d8001700187100130d000f001c930017b800090018ff0013d10013001d120017f60013001d1b0017f4001b0018e90013bb0013001d0e001826001400228900235e0005001ed6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2905 : Good s t2905 := shift hs t2905 2233382993952 0xd380074e50008000d8e0057d70005000dc60057fa001c0011c700583a0009000ea900585e001200238400323f0015001935003192000a001cee003290000f0017e80031f40018001c93003202000d0018ff003204001a001d400032a90007001d1b00321e00050018e900324800020022890033330016001ed60032ea000d001ec60033b6000d0031cc0016ab00180031d10012d8001700308000130d000f00341c0017b8000900325b0013d100130032520017f600130034490017f4001b00324f0013bb0013003262001826001400381800235e0005003520001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2906 : Good s t2906 := shift hs t2906 2233382993920 0xd0e00587b0010000c9c0057d7000a000cc00057fa0018000d3800583a0017000d6100585e000a00141e00349f000700123e00323f0012000df20031ac001d000d550031a80003000da70031920012000e740031cd0009000dfb0031ba0012000d390031a60018000d9d0031a5000d000e090031db0019000de10031f90002001054003290001e000d730031f4000f000d8e0032020016000da500320400100010ab0032a90003000dc600321e000d000de000324800180011c70033330008000ea90032ea000d0011ba0033b6001d001c320016ab00060017c200127c000300184a0012fc00060018420012d8001200187100130d0017001cca001a5b00090018ca0015e2001b001d19001a8900020018ff0013d10002001d120017f6000b001d1b0017f400010018e90013bb0003001d0e001826000b00228900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2907 : Good s t2907 := shift hs t2907 2233382993952 0xe7400587b0010000d8e0057d7000a000dc60057fa00180011c700583a0017000ea900585e000a00237500349f000700238400323f00120018d00031ac001d0018970031a800030019350031920012001d350031cd00090019260031ba00120017c20031a600180018420031a5000d001cca0031db00190018ca0031f90002001cee003290001e0017e80031f4000f001c9300320200160018ff0032040010001d400032a90003001d1b00321e000d0018e900324800180022890033330008001ed60032ea000d001ec60033b6001d0031cc0016ab00060031c400127c00030030810012fc00060031d10012d8001200308000130d0017003430001a5b000900322b0015e2001b00324c001a89000200325b0013d100020032520017f6000b0034490017f4000100324f0013bb0003003262001826000b00381800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2908 : Good s t2908 := shift hs t2908 2233382994976 0xdc60074e500030017e80057d7000e001d1b00583a00190018e900585e00130031d50031a5001a00320e003202001a0030a20032040015003449003333001a00324f0032ea00010032620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2909 : Good s t2909 := shift hs t2909 2233382994944 0xcc00074e50008000d730057d700050010ab0057fa001c000dc600583a0009000de000585e001200203800323f0015001f0b003192000a001f6f003290000f001ea60031f400180017e8003202000d001892003204001a0023210032a90007001d4000321e0005001ec80032480002001d1b00333300160018e90032ea000d001d0e0033b6000d0031be0016ab00180031d50012d8001700328c00130d000f00320e0017b800090030a20013d100130032450017f6001300346b0017f4001b0032a80013bb00130034ab001826001400344900235e000500324f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2910 : Good s t2910 := shift hs t2910 2233382994944 0xda700587b0010000d730057d7000a0010ab0057fa0018000dc600583a0017000de000585e000a001eaf00349f000700203800323f001200181e0031ac001d001a3d0031a80003001f0b00319200120019350031cd00090019730031ba00120017aa0031a60018001c680031a5000d0018420031db00190018710031f90002001f6f003290001e001ea60031f4000f0017e8003202001600189200320400100023210032a90003001d4000321e000d001ec80032480018001d1b00333300080018e90032ea000d001d0e0033b6001d0031be0016ab000600304d00127c000300307f0012fc00060031d50012d8001200328c00130d00170031d1001a5b00090030800015e2001b0031f5001a8900020030a20013d100020032450017f6000b00346b0017f400010032a80013bb00030034ab001826000b00344900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2911 : Good s t2911 := shift hs t2911 2233382994944 0xcc00074e50003000d730057d7000e000dc600583a0019000de000585e0013001c680031a5001a0017e8003202001a0018920032040015001d1b003333001a0018e90032ea0001001d0e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2912 : Good s t2912 := shift hs t2912 2233382995968 0x10ab0074e50003001ea60057d7000e001d4000583a0019001ec800585e00130034700031a5001a003284003202001a0032ba003204001500346b003333001a0032a80032ea00010034ab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2913 : Good s t2913 := shift hs t2913 2233382993920 0xf5d0074e50002000cc80057e4001c000c9c0057d70004000cc00057fa001b000d3800583a0016000d6100585e000d00141e00349f001500123e00323f000a000df20031ac000a000da70031920015000d390031a60018000e090031db0005000de10031f900020010540032900013000d730031f40009000d8e0032020018000da500320400110010ab0032a90014000dc600321e0002000de0003248000c0011c70033330006000ea90032ea000b0011ba0033b6000b001c320016ab0007001c680016fc0018001cca001a5b001b0018ca0015e20013001d19001a8900140017e800139a00180018920013970011001c930017b8000e0018ff0013d1000b001d120017f6000b001d1b0017f4001c0018e90013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2914 : Good s t2914 := shift hs t2914 2233382994944 0xcc00074e50002000d9d0057e4001c000d730057d700040010ab0057fa001b000dc600583a0016000de000585e000d001eaf00349f001500203800323f000a00181e0031ac000a001f0b00319200150017aa0031a600180018420031db00050018710031f90002001f6f0032900013001ea60031f400090017e8003202001800189200320400110023210032a90014001d4000321e0002001ec8003248000c001d1b00333300060018e90032ea000b001d0e0033b6000b0031be0016ab00070034700016fc00180031d1001a5b001b0030800015e200130031f5001a89001400328400139a00180032ba001397001100320e0017b8000e0030a20013d1000b0032450017f6000b00346b0017f4001c0032a80013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2915 : Good s t2915 := Bundle.recover ready fiveMask_ok wiredM21R21S0 0 (by decide) t2915 q2864 (by decide +kernel) (by decide +kernel)
lemma q2916 : Good s t2916 := shift hs t2916 2233383026688 0xc9c0074e500030010540057d7000e000d8e00583a0019000da500585e00130017aa0031a5001a001cee003202001a001cc00032040015001c93003333001a0018ff0032ea0001001d120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2917 : Good s t2917 := shift hs t2917 2233383026689 0xda50074e50003001cc00057d7000e0018ff00583a0019001d1200585e001300307f0031a5001a003269003202001a00345a003204001500325b003333001a0032520032ea000100342a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2918 : Good s t2918 := shift hs t2918 2233383026720 0xd8e0074e50003001cee0057d7000e001c9300583a00190018ff00585e001300304d0031a5001a003433003202001a003269003204001500341c003333001a00325b0032ea00010032520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2919 : Good s t2919 := shift hs t2919 2233383026688 0xc9c0074e500080010540057d70005000d730057fa001c000d8e00583a0009000da500585e0012001e3d00323f0015001a3d003192000a002311003290000f001f6f0031f40018001cee003202000d001cc0003204001a001ea60032a900070017e800321e00050018920032480002001c9300333300160018ff0032ea000d001d120033b6000d0033db0016ab001800304d0012d8001700307f00130d000f0034330017b800090032690013d1001300345a0017f6001300320e0017f4001b0030a20013bb0013003245001826001400341c00235e000500325b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2920 : Good s t2920 := shift hs t2920 2233383026688 0xd5500587b00100010540057d7000a000d730057fa0018000d8e00583a0017000da500585e000a001cac00349f0007001e3d00323f00120018a60031ac001d001efc0031a80003001a3d00319200120018970031cd00090018ee0031ba0012001ca30031a600180017aa0031a5000d0017c20031db001900184a0031f90002002311003290001e001f6f0031f4000f001cee0032020016001cc00032040010001ea60032a900030017e800321e000d0018920032480018001c9300333300080018ff0032ea000d001d120033b6001d0033db0016ab00060031d400127c00030031e90012fc000600304d0012d8001200307f00130d00170031c4001a5b00090030810015e2001b0031df001a8900020032690013d1000200345a0017f6000b00320e0017f400010030a20013bb0003003245001826000b00341c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2921 : Good s t2921 := shift hs t2921 2233383027712 0xd730074e50003001f6f0057d7000e0017e800583a001900189200585e00130032540031a5001a00328a003202001a00328e003204001500320e003333001a0030a20032ea00010032450033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2922 : Good s t2922 := shift hs t2922 2233383026688 0xc9c0074e50002000d390057e4001c0010540057d70004000d730057fa001b000d8e00583a0016000da500585e000d001cac00349f0015001e3d00323f000a0018a60031ac000a001a3d0031920015001ca30031a600180017c20031db000500184a0031f900020023110032900013001f6f0031f40009001cee0032020018001cc00032040011001ea60032a900140017e800321e0002001892003248000c001c9300333300060018ff0032ea000b001d120033b6000b0033db0016ab00070032540016fc00180031c4001a5b001b0030810015e200130031df001a89001400328a00139a001800328e00139700110034330017b8000e0032690013d1000b00345a0017f6000b00320e0017f4001c0030a20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2923 : Good s t2923 := Bundle.recover ready fiveMask_ok wiredM21R21S0 5 (by decide) t2923 q2872 (by decide +kernel) (by decide +kernel)
lemma q2924 : Good s t2924 := shift hs t2924 2233384042528 0xe090074e500030017c20057d7000e001cca00583a00190018ca00585e00130031c50031a5001a0031c4003202001a0030810032040015003430003333001a00322b0032ea000100324c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2925 : Good s t2925 := shift hs t2925 3298534883328 0x1c520074e5000300112c0057d7000e0012e800583a001900131f00585e00130015460031a5001a001338003202001a00133d0032040015001adb003333001a0015970032ea00010019650033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2926 : Good s t2926 := shift hs t2926 3298534883360 0x12e80074e500030013380057d7000e001adb00583a001900159700585e00130020cb0031a5001a002409003202001a001fdc00320400150029ee003333001a0026950032ea00010025400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2927 : Good s t2927 := shift hs t2927 3298534883361 0x15970074e50003001fdc0057d7000e00269500583a001900254000585e00130032ce0031a5001a003518003202001a00354800320400150038e0003333001a0038d60032ea00010038e20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2928 : Good s t2928 := shift hs t2928 3298534883392 0x1adb0074e500030024090057d7000e0029ee00583a001900269500585e00130034a00031a5001a0037f3003202001a0035180032040015003c38003333001a0038e00032ea00010038d60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2929 : Good s t2929 := shift hs t2929 3298534883328 0x1c520074e5000800112c0057d7000500118d0057fa001c0012e800583a000900131f00585e001200141e00323f0015001568003192000a0016b6003290000f0012970031f40018001338003202000d00133d003204001a0017830032a900070014ce00321e00050013ca0032480002001adb00333300160015970032ea000d0019650033b6000d0024770016ab00180020cb0012d800170021cd00130d000f0024090017b80009001fdc0013d100130023e30017f600130024b10017f4001b0020890013bb001300244400182600140029ee00235e0005002695001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2930 : Good s t2930 := shift hs t2930 3298534883360 0x12e80074e500080013380057d700050014ce0057fa001c001adb00583a000900159700585e001200237500323f001500228e003192000a00236e003290000f001f720031f40018002409003202000d001fdc003204001a0024430032a900070024b100321e000500208900324800020029ee00333300160026950032ea000d0025400033b6000d00357f0016ab00180034a00012d800170032ce00130d000f0037f30017b800090035180013d100130035480017f600130037fd0017f4001b00352f0013bb001300355a0018260014003c3800235e00050038e0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2931 : Good s t2931 := shift hs t2931 3298534883328 0x137b00587b001000112c0057d7000a00118d0057fa00180012e800583a001700131f00585e000a001fee00349f000700141e00323f0012001ae30031ac001d00133a0031a8000300156800319200120016ba0031cd00090015720031ba001200135e0031a600180015460031a5000d0015d50031db00190015700031f900020016b6003290001e0012970031f4000f001338003202001600133d00320400100017830032a900030014ce00321e000d0013ca0032480018001adb00333300080015970032ea000d0019650033b6001d0024770016ab0006001fc300127c000300201e0012fc00060020cb0012d800120021cd00130d00170024b7001a5b00090021740015e2001b0025ec001a890002001fdc0013d100020023e30017f6000b0024b10017f400010020890013bb0003002444001826000b0029ee00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2932 : Good s t2932 := shift hs t2932 3298534883360 0x16ba00587b00100013380057d7000a0014ce0057fa0018001adb00583a001700159700585e000a002c8700349f000700237500323f00120021b80031ac001d001fb70031a8000300228e003192001200258d0031cd00090022340031ba0012001fc30031a600180020cb0031a5000d0024b70031db00190021740031f9000200236e003290001e001f720031f4000f0024090032020016001fdc00320400100024430032a900030024b100321e000d00208900324800180029ee00333300080026950032ea000d0025400033b6001d00357f0016ab000600348b00127c00030032980012fc00060034a00012d800120032ce00130d00170037bd001a5b000900350f0015e2001b0035af001a8900020035180013d100020035480017f6000b0037fd0017f4000100352f0013bb000300355a001826000b003c3800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2933 : Good s t2933 := shift hs t2933 3298534884384 0x14ce0074e50003001f720057d7000e0024b100583a001900208900585e00130035030031a5001a0034fd003202001a0032ca00320400150037fd003333001a00352f0032ea000100355a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2934 : Good s t2934 := shift hs t2934 3298534884352 0x118d0074e500080012970057d700050017830057fa001c0014ce00583a00090013ca00585e0012001eaf00323f0015002576003192000a0024f8003290000f0025040031f40018001f72003202000d001f79003204001a0028d40032a9000700244300321e000500259d00324800020024b100333300160020890032ea000d0024440033b6000d0035190016ab00180035030012d800170037a900130d000f0034fd0017b800090032ca0013d1001300353d0017f600130037ff0017f4001b0035be0013bb001300387b00182600140037fd00235e000500352f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2935 : Good s t2935 := shift hs t2935 3298534884352 0x156800587b00100012970057d7000a0017830057fa00180014ce00583a00170013ca00585e000a002a1c00349f0007001eaf00323f001200242b0031ac001d001ff30031a80003002576003192001200228e0031cd00090021e20031ba0012001f390031a600180025690031a5000d0020cb0031db00190021cd0031f900020024f8003290001e0025040031f4000f001f720032020016001f7900320400100028d40032a9000300244300321e000d00259d00324800180024b100333300080020890032ea000d0024440033b6001d0035190016ab000600327b00127c00030032bd0012fc00060035030012d800120037a900130d00170034a0001a5b00090032ce0015e2001b0035b8001a8900020032ca0013d1000200353d0017f6000b0037ff0017f400010035be0013bb000300387b001826000b0037fd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2936 : Good s t2936 := shift hs t2936 3298534884352 0x118d0074e500030012970057d7000e0014ce00583a00190013ca00585e00130025690031a5001a001f72003202001a001f7900320400150024b1003333001a0020890032ea00010024440033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2937 : Good s t2937 := shift hs t2937 3298534885376 0x17830074e500030025040057d7000e00244300583a001900259d00585e0013003a470031a5001a0035d7003202001a0035f300320400150037ff003333001a0035be0032ea000100387b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2938 : Good s t2938 := shift hs t2938 3298534883328 0x1c520074e5000200127b0057e4001c00112c0057d7000400118d0057fa001b0012e800583a001600131f00585e000d001fee00349f001500141e00323f000a001ae30031ac000a001568003192001500135e0031a600180015d50031db00050015700031f900020016b600329000130012970031f40009001338003202001800133d00320400110017830032a900140014ce00321e00020013ca003248000c001adb00333300060015970032ea000b0019650033b6000b0024770016ab00070025690016fc00180024b7001a5b001b0021740015e200130025ec001a890014001f7200139a0018001f7900139700110024090017b8000e001fdc0013d1000b0023e30017f6000b0024b10017f4001c0020890013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2939 : Good s t2939 := shift hs t2939 3298534884352 0x118d0074e500020015460057e4001c0012970057d700040017830057fa001b0014ce00583a00160013ca00585e000d002a1c00349f0015001eaf00323f000a00242b0031ac000a0025760031920015001f390031a600180020cb0031db00050021cd0031f900020024f800329000130025040031f40009001f720032020018001f7900320400110028d40032a9001400244300321e000200259d003248000c0024b100333300060020890032ea000b0024440033b6000b0035190016ab0007003a470016fc00180034a0001a5b001b0032ce0015e200130035b8001a8900140035d700139a00180035f300139700110034fd0017b8000e0032ca0013d1000b00353d0017f6000b0037ff0017f4001c0035be0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2940 : Good s t2940 := Bundle.recover ready fiveMask_ok wiredM21R24S2 25 (by decide) t2940 q2864 (by decide +kernel) (by decide +kernel)
lemma q2941 : Good s t2941 := shift hs t2941 3298534916096 0x112c0074e500030016b60057d7000e00133800583a001900133d00585e0013001f390031a5001a00236e003202001a0023f60032040015002409003333001a001fdc0032ea00010023e30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2942 : Good s t2942 := shift hs t2942 3298534916097 0x133d0074e500030023f60057d7000e001fdc00583a00190023e300585e00130032bd0031a5001a003561003202001a0038070032040015003518003333001a0035480032ea00010037f50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2943 : Good s t2943 := shift hs t2943 3298534916128 0x13380074e5000300236e0057d7000e00240900583a0019001fdc00585e001300327b0031a5001a0037e3003202001a00356100320400150037f3003333001a0035180032ea00010035480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2944 : Good s t2944 := shift hs t2944 3298534916096 0x112c0074e500080016b60057d700050012970057fa001c00133800583a000900133d00585e0012001cac00323f0015001ff3003192000a002881003290000f0024f80031f4001800236e003202000d0023f6003204001a0025040032a90007001f7200321e0005001f7900324800020024090033330016001fdc0032ea000d0023e30033b6000d0037410016ab001800327b0012d800170032bd00130d000f0037e30017b800090035610013d100130038070017f600130034fd0017f4001b0032ca0013bb001300353d00182600140037f300235e0005003518001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2945 : Good s t2945 := shift hs t2945 3298534916096 0x133a00587b00100016b60057d7000a0012970057fa001800133800583a001700133d00585e000a00266a00349f0007001cac00323f0012001fca0031ac001d0023c50031a80003001ff30031920012001fb70031cd000900201a0031ba001200230d0031a60018001f390031a5000d001fc30031db001900201e0031f90002002881003290001e0024f80031f4000f00236e00320200160023f600320400100025040032a90003001f7200321e000d001f7900324800180024090033330008001fdc0032ea000d0023e30033b6001d0037410016ab00060034c000127c00030034d40012fc000600327b0012d800120032bd00130d001700348b001a5b00090032980015e2001b00356b001a8900020035610013d100020038070017f6000b0034fd0017f400010032ca0013bb000300353d001826000b0037f300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2946 : Good s t2946 := shift hs t2946 3298534917120 0x12970074e500030024f80057d7000e001f7200583a0019001f7900585e00130035980031a5001a003569003202001a0035c300320400150034fd003333001a0032ca0032ea000100353d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2947 : Good s t2947 := shift hs t2947 3298534916096 0x112c0074e5000200135e0057e4001c0016b60057d700040012970057fa001b00133800583a001600133d00585e000d00266a00349f0015001cac00323f000a001fca0031ac000a001ff3003192001500230d0031a60018001fc30031db000500201e0031f9000200288100329000130024f80031f4000900236e00320200180023f600320400110025040032a90014001f7200321e0002001f79003248000c0024090033330006001fdc0032ea000b0023e30033b6000b0037410016ab00070035980016fc001800348b001a5b001b0032980015e2001300356b001a89001400356900139a00180035c300139700110037e30017b8000e0035610013d1000b0038070017f6000b0034fd0017f4001c0032ca0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2948 : Good s t2948 := Bundle.recover ready fiveMask_ok wiredM21R24S2 30 (by decide) t2948 q2872 (by decide +kernel) (by decide +kernel)
lemma q2949 : Good s t2949 := shift hs t2949 3298535931936 0x15d50074e50003001fc30057d7000e0024b700583a001900217400585e00130035ff0031a5001a00348b003202001a00329800320400150037bd003333001a00350f0032ea00010035af0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2950 : Good s t2950 := shift hs t2950 35184372088836 0x77a0074e50003000adc0057d7000e000b5100583a0019000bc700585e00130029850031a5001a002a2a003202001a002cfd0032040015002fca003333001a002fa00032ea00010031810033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2951 : Good s t2951 := shift hs t2951 35184372088867 0x5c60074e50003000a530057d7000e000b5000583a0019000b5100585e00130028110031a5001a002a2b003202001a002a2a0032040015002fba003333001a002fca0032ea0001002fa00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2952 : Good s t2952 := shift hs t2952 35184372088898 0x5a90074e50003000a4f0057d7000e000b4e00583a0019000b5000585e001300280e0031a5001a002a6d003202001a002a2b0032040015002fb0003333001a002fba0032ea0001002fca0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2953 : Good s t2953 := shift hs t2953 35184372088929 0x5bf0074e50003000a4b0057d7000e000b5400583a0019000b4e00585e00130025ff0031a5001a002a59003202001a002a6d0032040015002fd3003333001a002fb00032ea0001002fba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2954 : Good s t2954 := shift hs t2954 35184372088960 0x71d0074e50003000ae60057d7000e000b8d00583a0019000b5400585e00130029510031a5001a002d15003202001a002a590032040015003125003333001a002fd30032ea0001002fb00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2955 : Good s t2955 := shift hs t2955 35184372088928 0x40b0074e500080004400057d7000500045a0057fa001c00071d00583a00090005bf00585e001200095b00323f0015000957003192000a000ad9003290000f000a3a0031f40018000ae6003202000d000a4b003204001a000ae70032a90007000b3600321e0005000a630032480002000b8d0033330016000b540032ea000d000b4e0033b6000d00293f0016ab00180029510012d800170025ff00130d000f002d150017b80009002a590013d10013002a6d0017f60013002d5f0017f4001b002a3e0013bb0013002a2f001826001400312500235e0005002fd3001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2956 : Good s t2956 := shift hs t2956 35184372088928 0x36b00587b00100004400057d7000a00045a0057fa001800071d00583a00170005bf00585e000a00073b00349f000700095b00323f00120009270031ac001d0009510031a800030009570031920012000a7c0031cd00090009860031ba0012000a160031a60018000a220031a5000d000b190031db0019000ab00031f90002000ad9003290001e000a3a0031f4000f000ae60032020016000a4b0032040010000ae70032a90003000b3600321e000d000a630032480018000b8d0033330008000b540032ea000d000b4e0033b6001d00293f0016ab000600293100127c00030025fc0012fc00060029510012d800120025ff00130d0017002e40001a5b0009002bc00015e2001b002b98001a890002002a590013d10002002a6d0017f6000b002d5f0017f40001002a3e0013bb0003002a2f001826000b00312500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2957 : Good s t2957 := shift hs t2957 35184372089859 0x4750074e50003000a410057d7000e000a4c00583a0019000af100585e001300298d0031a5001a0026c3003202001a0029c60032040015002a7d003333001a002a4d0032ea0001002d120033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2958 : Good s t2958 := shift hs t2958 35184372089890 0x34f0074e5000300092b0057d7000e000a6100583a0019000a4c00585e00130026340031a5001a002689003202001a0026c30032040015002a2f003333001a002a7d0032ea0001002a4d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells50 : List ℕ := [rawCell3200, rawCell3201, rawCell3202, rawCell3203, rawCell3204, rawCell3205, rawCell3206, rawCell3207, rawCell3208, rawCell3209, rawCell3210, rawCell3211, rawCell3212, rawCell3213, rawCell3214, rawCell3215, rawCell3216, rawCell3217, rawCell3218, rawCell3219, rawCell3220, rawCell3221, rawCell3222, rawCell3223, rawCell3224, rawCell3225, rawCell3226, rawCell3227, rawCell3228, rawCell3229, rawCell3230, rawCell3231, rawCell3232, rawCell3233, rawCell3234, rawCell3235, rawCell3236, rawCell3237, rawCell3238, rawCell3239, rawCell3240, rawCell3241, rawCell3242, rawCell3243, rawCell3244, rawCell3245, rawCell3246, rawCell3247, rawCell3248, rawCell3249, rawCell3250, rawCell3251, rawCell3252, rawCell3253, rawCell3254, rawCell3255, rawCell3256, rawCell3257, rawCell3258, rawCell3259, rawCell3260, rawCell3261, rawCell3262, rawCell3263]
def group50 : Short.Bucket s stream stride := ⟨cells50,by decide +kernel,directPush (x:=rawCell3200) (by decide +kernel) q2895 (directPush (x:=rawCell3201) (by decide +kernel) q2896 (directPush (x:=rawCell3202) (by decide +kernel) q2897 (directPush (x:=rawCell3203) (by decide +kernel) q2898 (directPush (x:=rawCell3204) (by decide +kernel) q2899 (directPush (x:=rawCell3205) (by decide +kernel) q2900 (directPush (x:=rawCell3206) (by decide +kernel) q2901 (directPush (x:=rawCell3207) (by decide +kernel) q2902 (directPush (x:=rawCell3208) (by decide +kernel) q2903 (directPush (x:=rawCell3209) (by decide +kernel) q2904 (directPush (x:=rawCell3210) (by decide +kernel) q2905 (directPush (x:=rawCell3211) (by decide +kernel) q2906 (directPush (x:=rawCell3212) (by decide +kernel) q2907 (directPush (x:=rawCell3213) (by decide +kernel) q2908 (directPush (x:=rawCell3214) (by decide +kernel) q2909 (directPush (x:=rawCell3215) (by decide +kernel) q2910 (directPush (x:=rawCell3216) (by decide +kernel) q2911 (directPush (x:=rawCell3217) (by decide +kernel) q2912 (directPush (x:=rawCell3218) (by decide +kernel) q2913 (directPush (x:=rawCell3219) (by decide +kernel) q2914 (directPush (x:=rawCell3220) (by decide +kernel) q2915 (directPush (x:=rawCell3221) (by decide +kernel) q2916 (directPush (x:=rawCell3222) (by decide +kernel) q2917 (directPush (x:=rawCell3223) (by decide +kernel) q2918 (directPush (x:=rawCell3224) (by decide +kernel) q2919 (directPush (x:=rawCell3225) (by decide +kernel) q2920 (directPush (x:=rawCell3226) (by decide +kernel) q2921 (directPush (x:=rawCell3227) (by decide +kernel) q2922 (directPush (x:=rawCell3228) (by decide +kernel) q2923 (directPush (x:=rawCell3229) (by decide +kernel) q2924 (directPush (x:=rawCell3230) (by decide +kernel) q2925 (directPush (x:=rawCell3231) (by decide +kernel) q2926 (directPush (x:=rawCell3232) (by decide +kernel) q2927 (directPush (x:=rawCell3233) (by decide +kernel) q2928 (directPush (x:=rawCell3234) (by decide +kernel) q2929 (directPush (x:=rawCell3235) (by decide +kernel) q2930 (directPush (x:=rawCell3236) (by decide +kernel) q2931 (directPush (x:=rawCell3237) (by decide +kernel) q2932 (directPush (x:=rawCell3238) (by decide +kernel) q2933 (directPush (x:=rawCell3239) (by decide +kernel) q2934 (directPush (x:=rawCell3240) (by decide +kernel) q2935 (directPush (x:=rawCell3241) (by decide +kernel) q2936 (directPush (x:=rawCell3242) (by decide +kernel) q2937 (directPush (x:=rawCell3243) (by decide +kernel) q2938 (directPush (x:=rawCell3244) (by decide +kernel) q2939 (directPush (x:=rawCell3245) (by decide +kernel) q2940 (directPush (x:=rawCell3246) (by decide +kernel) q2941 (directPush (x:=rawCell3247) (by decide +kernel) q2942 (directPush (x:=rawCell3248) (by decide +kernel) q2943 (directPush (x:=rawCell3249) (by decide +kernel) q2944 (directPush (x:=rawCell3250) (by decide +kernel) q2945 (directPush (x:=rawCell3251) (by decide +kernel) q2946 (directPush (x:=rawCell3252) (by decide +kernel) q2947 (directPush (x:=rawCell3253) (by decide +kernel) q2948 (directPush (x:=rawCell3254) (by decide +kernel) q2949 (directPush (x:=rawCell3255) (by decide +kernel) q2950 (directPush (x:=rawCell3256) (by decide +kernel) q2951 (directPush (x:=rawCell3257) (by decide +kernel) q2952 (directPush (x:=rawCell3258) (by decide +kernel) q2953 (directPush (x:=rawCell3259) (by decide +kernel) q2954 (directPush (x:=rawCell3260) (by decide +kernel) q2955 (directPush (x:=rawCell3261) (by decide +kernel) q2956 (directPush (x:=rawCell3262) (by decide +kernel) q2957 (directPush (x:=rawCell3263) (by decide +kernel) q2958 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q2959 : Good s t2959 := shift hs t2959 35184372089921 0x3420074e5000300092c0057d7000e000a6300583a0019000a6100585e00130026230031a5001a0026a3003202001a0026890032040015002a3e003333001a002a2f0032ea0001002a7d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2960 : Good s t2960 := shift hs t2960 35184372089952 0x45a0074e50003000a3a0057d7000e000b3600583a0019000a6300585e001300294a0031a5001a0029bd003202001a0026a30032040015002d5f003333001a002a3e0032ea0001002a2f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2961 : Good s t2961 := shift hs t2961 35184372089920 0x1ee0074e500080003130057d700050004430057fa001c00045a00583a000900034200585e001200079300323f001500098a003192000a000a36003290000f000a330031f40018000a3a003202000d00092c003204001a000b030032a90007000ae700321e0005000a700032480002000b360033330016000a630032ea000d000a610033b6000d0025670016ab001800294a0012d8001700262300130d000f0029bd0017b800090026a30013d100130026890017f60013002ce40017f4001b002a2c0013bb0013002a5a0018260014002d5f00235e0005002a3e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q2962 : Good s t2962 := shift hs t2962 35184372089920 0x26100587b00100003130057d7000a0004430057fa001800045a00583a001700034200585e000a00057800349f000700079300323f00120007e00031ac001d0008180031a8000300098a00319200120009570031cd00090008340031ba00120008ad0031a60018000a170031a5000d000a220031db00190009090031f90002000a36003290001e000a330031f4000f000a3a003202001600092c0032040010000b030032a90003000ae700321e000d000a700032480018000b360033330008000a630032ea000d000a610033b6001d0025670016ab000600254800127c00030021e50012fc000600294a0012d8001200262300130d0017002951001a5b00090025ff0015e2001b00280e001a8900020026a30013d100020026890017f6000b002ce40017f40001002a2c0013bb0003002a5a001826000b002d5f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
