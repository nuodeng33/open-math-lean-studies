module
public import FirstSliceBulk019M00080
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell9911 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7888)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8288 : ℕ := Short.expand stream stride rawCell9911
noncomputable def rawCell9912 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8142)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8289 : ℕ := Short.expand stream stride rawCell9912
noncomputable def rawCell9913 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8146)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8290 : ℕ := Short.expand stream stride rawCell9913
noncomputable def rawCell9914 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8291 : ℕ := Short.expand stream stride rawCell9914
noncomputable def rawCell9915 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8154)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8292 : ℕ := Short.expand stream stride rawCell9915
noncomputable def rawCell9916 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8158)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8293 : ℕ := Short.expand stream stride rawCell9916
noncomputable def rawCell9917 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8162)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8294 : ℕ := Short.expand stream stride rawCell9917
noncomputable def rawCell9918 : ℕ := by
  run_tac
    let w := short (thin 10 0x8e8018e94ae1c497269f2cd9145d06e0ba5c716abf02e97fc50d380a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8295 : ℕ := Short.expand stream stride rawCell9918
noncomputable def rawCell9919 : ℕ := by
  run_tac
    let w := short (thin 10 0x89c018cc4ae3449723892cd8345d2ce0ba0dc16b50e2e97e050aff8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8296 : ℕ := Short.expand stream stride rawCell9919
noncomputable def rawCell9920 : ℕ := by
  run_tac
    let w := short (thin 28 0x160104660148a40e11380923a0251572d659e55327caf1ab9703312b474a5d199ca718d94a383288d125b0e24ad34f95b50a2e18345bb228af59c1521b82cd71c59ad90bb0fa166b922d2a1c52afc0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8297 : ℕ := Short.expand stream stride rawCell9920
noncomputable def rawCell9921 : ℕ := by
  run_tac
    let w := short (thin 40 0x5570204660288a40c11381723a014a2729e2ae5913a15d9fa9472cf2ca90a54d334b23239706b92b52b25caa44a264f97c3572bc6625b0e94b033394631b2b47065c1a24a81c495a69f2f6a14533000a362314cc1a2c99145b80b5496b8176069508370512e38ab5b21421f428d72455d438a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8298 : ℕ := Short.expand stream stride rawCell9921
noncomputable def rawCell9922 : ℕ := by
  run_tac
    let w := short (thin 10 0x8a4018d5cae18d9723832ce93c5d0700ba0b316ab642e83e850ae48a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8299 : ℕ := Short.expand stream stride rawCell9922
noncomputable def rawCell9923 : ℕ := by
  run_tac
    let w := short (thin 35 0x2c008c840e11980422903644e0588e806a89cb58ab9544e852a59e5a991cb84ac94aa9128993e598d5ca91989703a52c4cce5a0c6ca21c1958689298712559a7caba8514f49e2e005aadb5c0b3034aa81c02e02cc58ace0ae0dc156b8e2ad6c85e07d0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8300 : ℕ := Short.expand stream stride rawCell9923
noncomputable def rawCell9924 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8172)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8301 : ℕ := Short.expand stream stride rawCell9924
noncomputable def rawCell9925 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8302 : ℕ := Short.expand stream stride rawCell9925
noncomputable def rawCell9926 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8180)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8303 : ℕ := Short.expand stream stride rawCell9926
noncomputable def rawCell9927 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8187)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8304 : ℕ := Short.expand stream stride rawCell9927
noncomputable def rawCell9928 : ℕ := by
  run_tac
    let w := short (thin 10 0x8cc01b27cae1989723a52cd6745d31b8ba63c16ab382e837050ae38a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8305 : ℕ := Short.expand stream stride rawCell9928
noncomputable def rawCell9929 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8188)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8306 : ℕ := Short.expand stream stride rawCell9929
noncomputable def rawCell9930 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8192)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8307 : ℕ := Short.expand stream stride rawCell9930
noncomputable def rawCell9931 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 8196)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8308 : ℕ := Short.expand stream stride rawCell9931
noncomputable def rawCell9932 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6773)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8309 : ℕ := Short.expand stream stride rawCell9932
noncomputable def rawCell9933 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7877)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8310 : ℕ := Short.expand stream stride rawCell9933
noncomputable def rawCell9934 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 6845)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8311 : ℕ := Short.expand stream stride rawCell9934
noncomputable def rawCell9935 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7016)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8312 : ℕ := Short.expand stream stride rawCell9935
noncomputable def rawCell9936 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7154)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8313 : ℕ := Short.expand stream stride rawCell9936
noncomputable def rawCell9937 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 4889)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8314 : ℕ := Short.expand stream stride rawCell9937
noncomputable def rawCell9938 : ℕ := by
  run_tac
    let w := short (thin 10 0x146401a0514e85b97312d2ce6805d3440ba69916b2f22e967c50cd58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8315 : ℕ := Short.expand stream stride rawCell9938
noncomputable def rawCell9939 : ℕ := by
  run_tac
    let w := short (thin 10 0x201801a3320e8892b216a84e826ad51655aa28aaa26d86a5daa0896601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8316 : ℕ := Short.expand stream stride rawCell9939
noncomputable def rawCell9940 : ℕ := by
  run_tac
    let w := short (thin 28 0x15e0110120161240e33b00975c0251608559190530820f3214302e2534740ad30da0791428b4245091ecab10d14d50929b05b560c86aba78d4f432a9211354d84aa9ba555b4bcaa6ed555207ea2a3ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8317 : ℕ := Short.expand stream stride rawCell9940
noncomputable def rawCell9941 : ℕ := by
  run_tac
    let w := short (thin 10 0xf1401b08cae248972b772cca485d3978ba124aaadc82e9a505087c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8318 : ℕ := Short.expand stream stride rawCell9941
noncomputable def rawCell9942 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7384)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8319 : ℕ := Short.expand stream stride rawCell9942
noncomputable def rawCell9943 : ℕ := by
  run_tac
    let w := short (thin 28 0x830106a8014d1c0e1fb009384024bcb2d59c255339caf2889705c72b4b225d27c4a71fe94a5d12895825b18ecad53295a28d5618105bb5e8af5b015215a2cd7c459ab10bb0cd166c3e2d286452af18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8320 : ℕ := Short.expand stream stride rawCell9943
noncomputable def rawCell9944 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5269)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8321 : ℕ := Short.expand stream stride rawCell9944
noncomputable def rawCell9945 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8322 : ℕ := Short.expand stream stride rawCell9945
noncomputable def rawCell9946 : ℕ := by
  run_tac
    let w := short (thin 10 0x1acc0184814e0a62b212254c7eead4950ba92116a47156a4b850916d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8323 : ℕ := Short.expand stream stride rawCell9946
noncomputable def rawCell9947 : ℕ := by
  run_tac
    let w := short (thin 28 0x580107c8014bcc0e1738092f8024fa12d68ea550cf94f8fd9707112b4de65d4634a71b494a3ef2889c25b0a94ad3d095afa02e22260bc7ec0f7041525002cdf24599440bb8eb8266b02d19e8528ff8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8324 : ℕ := Short.expand stream stride rawCell9947
noncomputable def rawCell9948 : ℕ := by
  run_tac
    let w := short (thin 40 0x700020aec0297a00c3b001762c014f9051e73a594ef4bd89c9474632c87dca4ccd4b25a3970ab12b630a5cb2dca28bd97cba12bde5a5b2974b00102872b92b58ce5c07c94888d95b0332f6308532c10a30c314cb182c83505bd478a95e4176bae2898cc5131c0ab0a5a82d9a28db4855a53541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8325 : ℕ := Short.expand stream stride rawCell9948
noncomputable def rawCell9949 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5458)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8326 : ℕ := Short.expand stream stride rawCell9949
noncomputable def rawCell9950 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5462)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8327 : ℕ := Short.expand stream stride rawCell9950
noncomputable def rawCell9951 : ℕ := by
  run_tac
    let w := short (thin 35 0x8b000a9000e44a00499803728c05a5d806863eb59272949a6828fd90a93b15800140a4ac809680a996994922d2b054e5447990a2a6942856298f905192aca5c2914b3cba8ec395606b6add0b8b360faa8e0c2e1e5c58d298ae64b15619b52c1f6ae3f00a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8328 : ℕ := Short.expand stream stride rawCell9951
noncomputable def rawCell9952 : ℕ := by
  run_tac
    let w := short (thin 35 0xc7e00a8980e54000403a9772fe05a92006adf4b5193294aca5286fd0aca71583ef28ad805090d509a29a0972f2b142c545c710a191a0231141957e519c38a582da0ba3ca8e85f862796adb5fd539dfaa81d38603a308801e0e785a9600182ce030e02b601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8329 : ℕ := Short.expand stream stride rawCell9952
noncomputable def rawCell9953 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5493)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8330 : ℕ := Short.expand stream stride rawCell9953
noncomputable def rawCell9954 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3381)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8331 : ℕ := Short.expand stream stride rawCell9954
noncomputable def rawCell9955 : ℕ := by
  run_tac
    let w := short (thin 10 0x208c0198114e5e697227c54c04aad4e80ba436aaac142e9b04508b0541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8332 : ℕ := Short.expand stream stride rawCell9955
noncomputable def rawCell9956 : ℕ := by
  run_tac
    let w := short (thin 10 0x230c01b7014e9fb97220a54cdfaad1ea55a3cdaab5782e99ec5087fd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8333 : ℕ := Short.expand stream stride rawCell9956
noncomputable def rawCell9957 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3509)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8334 : ℕ := Short.expand stream stride rawCell9957
noncomputable def rawCell9958 : ℕ := by
  run_tac
    let w := short (thin 40 0x89610d602a1e00c4ac0178a0014bc329c578a9196a1d96a28665e8486b904cb89521c92b04025353b0ac91e1425942bc4a453d578ab11f9506dc286a8c5349dcac46614858929ac18574896a312054396514c50d54a6785bb295492afab6509508a8aa113ad4b6e9a8256950c9daa5cecd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8335 : ℕ := Short.expand stream stride rawCell9958
noncomputable def rawCell9959 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5536)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8336 : ℕ := Short.expand stream stride rawCell9959
noncomputable def rawCell9960 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5548)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8337 : ℕ := Short.expand stream stride rawCell9960
noncomputable def rawCell9961 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ee5192ea0e9712b2afa84e592ad3b155aabdaab57156803b009ade01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8338 : ℕ := Short.expand stream stride rawCell9961
noncomputable def rawCell9962 : ℕ := by
  run_tac
    let w := short (thin 10 0x2251cb514e1ae4332e254e55ead55a55a762aaa6d786aae2a0807601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8339 : ℕ := Short.expand stream stride rawCell9962
noncomputable def rawCell9963 : ℕ := by
  run_tac
    let w := short (thin 28 0x8ab0100eb2941ea5e0044a907b964d56854e435551ca0f6634312d45349750d46020732f40ad488086b90b4b894d57d41a8b186255eabcb254fab4a92ec554eaf6a989361b989aa6203850daf02d5c541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8340 : ℕ := Short.expand stream stride rawCell9963
noncomputable def rawCell9964 : ℕ := by
  run_tac
    let w := short (thin 40 0x500d600eb2a81ea5c0044b707b95544a51daad091e0ebd4d5d46721ac934354a716b264a4304e8834cb50cb35202a3943ccc683e5a8ab12ea108c040665e835a910c0d720897129aafa87516303499543942a8d2af54a592ab862609927ab6199809d8aa155ed4b126c0331350c407059b5e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8341 : ℕ := Short.expand stream stride rawCell9964
noncomputable def rawCell9965 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ea51b31a0e32f432d4884c44b0d4a755a96baaa24d86a626a0880e01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8342 : ℕ := Short.expand stream stride rawCell9965
noncomputable def rawCell9966 : ℕ := by
  run_tac
    let w := short (thin 35 0x11560081ca5e03aca407a9760112d81ee56d129556ab414783aa8e435ab2521832d40acd480a8e509b31a0996a2b04ba8463010a197a026a441835c81a5c4a5abea0b458c0e2258603130dc93d530ccc2929d5625aea8d5a54e762a9757b52c49b0e4c4d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8343 : ℕ := Short.expand stream stride rawCell9966
noncomputable def rawCell9967 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5577)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8344 : ℕ := Short.expand stream stride rawCell9967
noncomputable def rawCell9968 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5578)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8345 : ℕ := Short.expand stream stride rawCell9968
noncomputable def rawCell9969 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5579)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8346 : ℕ := Short.expand stream stride rawCell9969
noncomputable def rawCell9970 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d651d1ca0e96a2b24ba84e586ad084e1a12bc2b569569d8aa0d5ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8347 : ℕ := Short.expand stream stride rawCell9970
noncomputable def rawCell9971 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5581)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8348 : ℕ := Short.expand stream stride rawCell9971
noncomputable def rawCell9972 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5582)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8349 : ℕ := Short.expand stream stride rawCell9972
noncomputable def rawCell9973 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5583)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8350 : ℕ := Short.expand stream stride rawCell9973
noncomputable def rawCell9974 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5584)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8351 : ℕ := Short.expand stream stride rawCell9974
noncomputable def rawCell9975 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5585)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8352 : ℕ := Short.expand stream stride rawCell9975
noncomputable def rawCell9976 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ca51b2520e32d432cd484c34f0d49955a942aaa18986a49ea0866601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8353 : ℕ := Short.expand stream stride rawCell9976
noncomputable def rawCell9977 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5587)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8354 : ℕ := Short.expand stream stride rawCell9977
noncomputable def rawCell9978 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5588)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8355 : ℕ := Short.expand stream stride rawCell9978
noncomputable def rawCell9979 : ℕ := by
  run_tac
    let w := short (thin 10 0x2264018dc94ea88972a2254e8545d4c78ba343aaa5bb568cbea0bb8d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8356 : ℕ := Short.expand stream stride rawCell9979
noncomputable def rawCell9980 : ℕ := by
  run_tac
    let w := short (thin 10 0x1be401b604aea579735112cd3545d4838ba98f16a541568b76a0997d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8357 : ℕ := Short.expand stream stride rawCell9980
noncomputable def rawCell9981 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f9801d1fcae30b2b35832ce2245d14555a92f16ae0f568b12a0950541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8358 : ℕ := Short.expand stream stride rawCell9981
noncomputable def rawCell9982 : ℕ := by
  run_tac
    let w := short (thin 28 0x2b3010d7a015afc0e3f30096d102517f2d66865551ecaf6be97147f2b5c025d186147a8294ae8f288c2cab560cada5795b1b02e22245ba2c8af28aa9325e2ce41c5994bd5b9551672be2d1c1ea2962541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8359 : ℕ := Short.expand stream stride rawCell9982
noncomputable def rawCell9983 : ℕ := by
  run_tac
    let w := short (thin 40 0x73e020d7a029afc0c3f30176d101462329e2fe594d44bd9819473432c89f4a4d11cb26ed970d272b69c25cb85ca2a3d97cd7d2be8fe5b3804b030c2875052b5d1e5c185948ac195b4af2f63605346b8a33f814d1122c91645b93bd4992b1771f228a4bc514838ab297a832aa28e57c55b83d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8360 : ℕ := Short.expand stream stride rawCell9983
noncomputable def rawCell9984 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d6401c4ecae7359722e054e9445d2518baa3116b2be2ea670509b7d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8361 : ℕ := Short.expand stream stride rawCell9984
noncomputable def rawCell9985 : ℕ := by
  run_tac
    let w := short (thin 10 0x165401a414ae747972e6b2cd5085d21b8ba4a316b2aa2ea57c50cce0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8362 : ℕ := Short.expand stream stride rawCell9985
noncomputable def rawCell9986 : ℕ := by
  run_tac
    let w := short (thin 10 0x1afc01b5f4aea82972e8f2ce5805d4a40ba43716a52f56a55450caf8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8363 : ℕ := Short.expand stream stride rawCell9986
noncomputable def rawCell9987 : ℕ := by
  run_tac
    let w := short (thin 28 0x22b010b4a015d0c0e35f809595024bbb2d4048a502414f0022b0d7d2b520a5d29414730c28a07450aa0a5b3a3cad73595a8982e25805baa10af94815286e2cd28c59b02d5b222aa748c2d0a5ea2caa8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8364 : ℕ := Short.expand stream stride rawCell9987
noncomputable def rawCell9988 : ℕ := by
  run_tac
    let w := short (thin 40 0x647020b4a029d0c0c35f81759501437129d776593524bd6e694602454a68654b83cb2406970dad2b5a4e5ca424a20482bc00453dafa5b2414b05282866185340e8ac5414a874795ae6b2f5130531f30a3a7880d2c02c95085bc448a94591769aa2890dc512518ab605a8244550e9185594bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8365 : ℕ := Short.expand stream stride rawCell9988
noncomputable def rawCell9989 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e540184b94e03a2b23fa54cc9ead4508ba330aaa44556a9185099ed41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8366 : ℕ := Short.expand stream stride rawCell9989
noncomputable def rawCell9990 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d0c0180114e30c2b207454c776ad0f3d5a8a116ac0b56888aa0d230a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8367 : ℕ := Short.expand stream stride rawCell9990
noncomputable def rawCell9991 : ℕ := by
  run_tac
    let w := short (thin 28 0x41c01110001664c0e3a1809795024432554779053cb94f7c02b000453425cad02b20752828a9e8508c30ab01d14d1fd29a559560776ab993d4f1e7a931422cccc2a9bd455b405aa6ecb551816a2911541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8368 : ℕ := Short.expand stream stride rawCell9991
noncomputable def rawCell9992 : ℕ := by
  run_tac
    let w := short (thin 40 0x8f102110002a64c0c3a181779501446f29c864a901c15d9962863bc848048a48c49520072b07e0535b5a5cc6bca27972bcf8053c008ab04b950056406a505353d0ac18614803a29a3fa574ab2a33e40a39b414c3bb548c9eabcb00a95421774a228a2845119854b7a8a8280b50dd96a5b02d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8369 : ℕ := Short.expand stream stride rawCell9992
noncomputable def rawCell9993 : ℕ := by
  run_tac
    let w := short (thin 10 0x264c01be014e5282b29e854df5ead1fdd5a450aaaf51569016a0bb2d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8370 : ℕ := Short.expand stream stride rawCell9993
noncomputable def rawCell9994 : ℕ := by
  run_tac
    let w := short (thin 35 0x838009cd40e440004993036e86059e540691bcb52192940705287790a8039586d694b1af289e5ca9be01490022b012e5441590a2941424f42986185180e8a58fe94b2aca8efaf5625805daa10b3a511687f7561142a88f3d4e8a115666152dea2ae202d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8371 : ℕ := Short.expand stream stride rawCell9994
noncomputable def rawCell9995 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3542)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8372 : ℕ := Short.expand stream stride rawCell9995
noncomputable def rawCell9996 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5589)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8373 : ℕ := Short.expand stream stride rawCell9996
noncomputable def rawCell9997 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5590)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8374 : ℕ := Short.expand stream stride rawCell9997
noncomputable def rawCell9998 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5591)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8375 : ℕ := Short.expand stream stride rawCell9998
noncomputable def rawCell9999 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d88018b914e6c097237254d7545d4c58ba329aab20e2ea63c509a1d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8376 : ℕ := Short.expand stream stride rawCell9999
noncomputable def rawCell10000 : ℕ := by
  run_tac
    let w := short (thin 10 0x15c801b81cae700972d812ce9e20d48c8ba98b16b25e2ea41c50cc78a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8377 : ℕ := Short.expand stream stride rawCell10000
noncomputable def rawCell10001 : ℕ := by
  run_tac
    let w := short (thin 10 0x1af401d1ecaea3f972e012ccf985d15bd5a91916a51556a4bc50c838a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8378 : ℕ := Short.expand stream stride rawCell10001
noncomputable def rawCell10002 : ℕ := by
  run_tac
    let w := short (thin 28 0x22a010da00156940e35e809572024b792d5b9a551e394f0482b147b2b5c0e5d0011476be94a90528a8fe5b3804ad6c095b2f62e0f985bd3c40f2b7a932322ce62c59ca40bb4371669462d0a2aa2c978a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8379 : ℕ := Short.expand stream stride rawCell10002
noncomputable def rawCell10003 : ℕ := by
  run_tac
    let w := short (thin 40 0x65d020da00296940c35e81757201430529d6f25935bcbd9fd946dcd2ca60654b61cb27d497080d2b5bb65ca324a23c72bc09053e8f65b381cb0002286d7d2b520a5c51fca870095ad812f65ec534a98a34ce14c7cc2ca9e20bc6b8a93f817691028a464514c58ab94814286e28d28c55945541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8380 : ℕ := Short.expand stream stride rawCell10003
noncomputable def rawCell10004 : ℕ := by
  run_tac
    let w := short (thin 10 0x19440187594e48297313b2ce6d05d3f18ba310aaa86e2e928c50d188a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8381 : ℕ := Short.expand stream stride rawCell10004
noncomputable def rawCell10005 : ℕ := by
  run_tac
    let w := short (thin 10 0x16940182414e6be9729052cdf205d0a5d5a7e316b2902e90dc50a518a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8382 : ℕ := Short.expand stream stride rawCell10005
noncomputable def rawCell10006 : ℕ := by
  run_tac
    let w := short (thin 28 0x3440111340162000e2d28096510247f32d6658a53ba14f7972b00905343acad3e014700228a12e509afa5b2414ad89d95a551561f205bcda0af14ba92fc62ccc42a98f3d5b8a116666155252052a1b8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8383 : ℕ := Short.expand stream stride rawCell10006
noncomputable def rawCell10007 : ℕ := by
  run_tac
    let w := short (thin 40 0x81402113402a2000c2d28176510141f529cfe6593f54bd9b528732c549b9a54c4bcb2ac597000e53501a5cac94a27742bcf2e53c120ab0759507c028600453425cac35f4a848295b13b2f4aa2a34100a39bf14cf902ca6d05b9f30a9a78836baa289f8c5118854b1e7a8314228ccc2a5ca40a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8384 : ℕ := Short.expand stream stride rawCell10007
noncomputable def rawCell10008 : ℕ := by
  run_tac
    let w := short (thin 10 0x220001bcb94e0022b212e54ceaaad1fc55a3dfaaa3cf56a28450998541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8385 : ℕ := Short.expand stream stride rawCell10008
noncomputable def rawCell10009 : ℕ := by
  run_tac
    let w := short (thin 35 0x6880097c40e44d004880036b4a0599440687d4b53f9954fd52aa658aad62cb840694ab25289dd0a9bcb9490482b01d6545f00aa001142097298d7d29920a55c4ecab2a8a8e755560f985dd3c4135d51687f1560f7ea88a5d4e7e315662152c79eae4508a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8386 : ℕ := Short.expand stream stride rawCell10009
noncomputable def rawCell10010 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3553)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8387 : ℕ := Short.expand stream stride rawCell10010
noncomputable def rawCell10011 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5592)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8388 : ℕ := Short.expand stream stride rawCell10011
noncomputable def rawCell10012 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5593)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8389 : ℕ := Short.expand stream stride rawCell10012
noncomputable def rawCell10013 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5594)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8390 : ℕ := Short.expand stream stride rawCell10013
noncomputable def rawCell10014 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d6801a2a94e7039722e454e6fc5d0d455a73aaab2322ea62c50994d41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8391 : ℕ := Short.expand stream stride rawCell10014
noncomputable def rawCell10015 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b40019e394ea3d972e072ce0805d2cfd5a1a8aaa56f56a46450cc58a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8392 : ℕ := Short.expand stream stride rawCell10015
noncomputable def rawCell10016 : ℕ := by
  run_tac
    let w := short (thin 28 0x4160112f60162680e36800975a024c6f2d66d4a500ba0f7742b078e535154ad3cb94704828a1d650a8f65b381cad17229addf5620805bcdf8af59fa9235154dceaa98a5d5b7e3166621550adea2c8c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8393 : ℕ := Short.expand stream stride rawCell10016
noncomputable def rawCell10017 : ℕ := by
  run_tac
    let w := short (thin 40 0x8d10212f602a2680c36801775a01437329d8de5905495d1f540736a54a7f65482c9524182b158b2b5f525cc404a201743cee853cf1cab22a9507972860905343acac51eca870395a2e4575bbea316dd432bda8d0402ca6fc5bca98a94ce1773ce2886a2a139d54b14ba82fc628cc42a595bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8394 : ℕ := Short.expand stream stride rawCell10017
noncomputable def rawCell10018 : ℕ := by
  run_tac
    let w := short (thin 10 0x226801bba14e0482b21d654ce06ad1ec55a3e4aaa297569f8c50988541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8395 : ℕ := Short.expand stream stride rawCell10018
noncomputable def rawCell10019 : ℕ := by
  run_tac
    let w := short (thin 35 0x82c009cb00e4bd80489a036da0059d68068dccb563795415252a6d4aaa0c1587d494b10128805d09bba1493c72b08aa545e5caa0241420eb29947b299c0e558b914b6efa8e70356254c5da670b39e71687b1560f92a8acfd4e1a8a96e7552c52eae3f18a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8396 : ℕ := Short.expand stream stride rawCell10019
noncomputable def rawCell10020 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3560)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8397 : ℕ := Short.expand stream stride rawCell10020
noncomputable def rawCell10021 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3561)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8398 : ℕ := Short.expand stream stride rawCell10021
noncomputable def rawCell10022 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5595)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8399 : ℕ := Short.expand stream stride rawCell10022
noncomputable def rawCell10023 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5596)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8400 : ℕ := Short.expand stream stride rawCell10023
noncomputable def rawCell10024 : ℕ := by
  run_tac
    let w := short (thin 10 0x25ec0180ba0e3c72b28aa54cdf6ad3d5d5a79faaab3f5686a2a0b9d541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8401 : ℕ := Short.expand stream stride rawCell10024
noncomputable def rawCell10025 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3562)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8402 : ℕ := Short.expand stream stride rawCell10025
noncomputable def rawCell10026 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3563)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8403 : ℕ := Short.expand stream stride rawCell10026
noncomputable def rawCell10027 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3564)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8404 : ℕ := Short.expand stream stride rawCell10027
noncomputable def rawCell10028 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5597)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8405 : ℕ := Short.expand stream stride rawCell10028
noncomputable def rawCell10029 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5598)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8406 : ℕ := Short.expand stream stride rawCell10029
noncomputable def rawCell10030 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3565)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8407 : ℕ := Short.expand stream stride rawCell10030
noncomputable def rawCell10031 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5599)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8408 : ℕ := Short.expand stream stride rawCell10031
noncomputable def rawCell10032 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5600)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8409 : ℕ := Short.expand stream stride rawCell10032
noncomputable def rawCell10033 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5601)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8410 : ℕ := Short.expand stream stride rawCell10033
noncomputable def rawCell10034 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d1c01c3dcae6e997228454e7ec5d2440ba9e216b1f22ea51850991541)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8411 : ℕ := Short.expand stream stride rawCell10034
noncomputable def rawCell10035 : ℕ := by
  run_tac
    let w := short (thin 10 0x165c01a324ae70b972dd32cd5985d1fc0ba48816b2562ea3e450ca30a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8412 : ℕ := Short.expand stream stride rawCell10035
noncomputable def rawCell10036 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b0c01b76caea70972e172ce3e85d46b8ba3f816a4ef56a4ac50c7c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8413 : ℕ := Short.expand stream stride rawCell10036
noncomputable def rawCell10037 : ℕ := by
  run_tac
    let w := short (thin 28 0x20c010a8a0155680e3618095970248752d5a92553ea4af406970ddb2b51925d36b4a769394a90928a9c25b385cad6e995b2d42e23e85bab30af8d71527f02cd22059c448bb4591669aa2d09dea2c958a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8414 : ℕ := Short.expand stream stride rawCell10037
noncomputable def rawCell10038 : ℕ := by
  run_tac
    let w := short (thin 40 0x664020a8a0295680c36181759701426929d0ea5953f4bd6b7946d492ca6a254b77cb26b3970cf12b4260acc214a27d497c80d2bdbb65b2324b06d6946d272b52125c5384a870b95add32f65a85346c0a352014d1f42c95985b95f549a011773b0288fe0512440ab8891428b228d3545593bd41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8415 : ℕ := Short.expand stream stride rawCell10038
noncomputable def rawCell10039 : ℕ := by
  run_tac
    let w := short (thin 10 0x187c01ac94ae48497313f2ce90c5d53c41a5d516a8b22e935450d0a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8416 : ℕ := Short.expand stream stride rawCell10039
noncomputable def rawCell10040 : ℕ := by
  run_tac
    let w := short (thin 10 0x156801a034ae6939729092ce28c5d1f30baa7882b1122e916450a6a8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8417 : ℕ := Short.expand stream stride rawCell10040
noncomputable def rawCell10041 : ℕ := by
  run_tac
    let w := short (thin 28 0x26c010be2015cd40e2ad00961f02461b2d40e0a5562caf0072b080d2b564a5d1f81476d694b1af289a4e5b2424ad89f95b3582e228c5bd218af3e61534f104d75459cb00bb5421674a22d222452a2c8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8418 : ℕ := Short.expand stream stride rawCell10041
noncomputable def rawCell10042 : ℕ := by
  run_tac
    let w := short (thin 40 0x78a020be2029cd40c2ad01761f0141ad29cc365903115d7ea946070549a9254c134b287097062e5359e25cc2bca2ac597c00e53d01a5b2c94b03f0286dad2b635e5c349ca848495b13f2f66b0532260a35c414d1462ca90c5bc7d0a95661773f628a9e2012ea8ab960142a8428e94455c448a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8419 : ℕ := Short.expand stream stride rawCell10042
noncomputable def rawCell10043 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cd40180394e6d69731af2cdceead3e40ba9b416b2c02e950850d288a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8420 : ℕ := Short.expand stream stride rawCell10043
noncomputable def rawCell10044 : ℕ := by
  run_tac
    let w := short (thin 35 0x4d8009cb40e2f8804735036ab405987c0686b4b530d9540c45280e0aac384b867894b0af28ab1659803949406970b252c4fc0aa36b4a28d7958d2729921255c4fcab9ac14ee775623e85dab30b39fb168f902e26d0589f30aea78816baa2ae5805e2a10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8421 : ℕ := Short.expand stream stride rawCell10044
noncomputable def rawCell10045 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 6984)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8422 : ℕ := Short.expand stream stride rawCell10045
noncomputable def rawCell10046 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 3578)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8423 : ℕ := Short.expand stream stride rawCell10046
noncomputable def rawCell10047 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5602)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8424 : ℕ := Short.expand stream stride rawCell10047
noncomputable def rawCell10048 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5603)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8425 : ℕ := Short.expand stream stride rawCell10048
noncomputable def rawCell10049 : ℕ := by
  run_tac
    let w := short (thin 10 0x17e001c404ae4649730f72cd7105d2670ba9e716a7f02e922050cf10a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8426 : ℕ := Short.expand stream stride rawCell10049
noncomputable def rawCell10050 : ℕ := by
  run_tac
    let w := short (thin 10 0x151401bea4ae6ed9728c92cd1305d4a98ba4ce16b1ae2e8fe050a440a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8427 : ℕ := Short.expand stream stride rawCell10050
noncomputable def rawCell10051 : ℕ := by
  run_tac
    let w := short (thin 28 0x25d010e580157c40e2a28095f80244a52d5faa5520c14fac5970fa92b62025d00394740694ab25289bb65b2324ad87b95a4f35611305bae20af95315299c2ce79c599f30bba78826baa2d235c529fc0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8428 : ℕ := Short.expand stream stride rawCell10051
noncomputable def rawCell10052 : ℕ := by
  run_tac
    let w := short (thin 40 0x763020e580297c40c2a28175f801415729c94a5904995d0a9286fd52c9ade54c1a4b20ec2b10e12b5ace5cc444a24182bd58b2bdf525b4404b000728680d2b564a5c376ca846495b0f72f49e6a34bd8a39fc14c8982c97105bc6c0a9520177404289338514f38ab3e61434f100d75455c6b8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8429 : ℕ := Short.expand stream stride rawCell10052
noncomputable def rawCell10053 : ℕ := by
  run_tac
    let w := short (thin 10 0x17c401d62cae406972b252ccab2ad4100ba9bf16a7cc2ea9e200aea8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8430 : ℕ := Short.expand stream stride rawCell10053
noncomputable def rawCell10054 : ℕ := by
  run_tac
    let w := short (thin 35 0x4ba009c240e3960045f1036a8a0597e006855cb5252954126529faa5a8761586b394b111289060a9d62ca97d49711012c401caa2034a2592958ddb29919255c3dcab279a8e5595623605da900b3a021690402e26fc58ca98ae4ce1573ce2acf985e53c401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8431 : ℕ := Short.expand stream stride rawCell10054
private noncomputable def wireM81R24S0 : ℕ × ℕ := ⟨(t6576 + ((t6578 + ((t6580 + ((t6582 + ((t6584 + ((t6586 + ((t6594 + ((t6596 + ((t6598 + ((t6602 + ((t6603 + ((t6605 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8289 + ((t8290 + ((t8291 + ((t8292 + ((t8293 + ((t8294 + ((t8301 + ((t8302 + ((t8303 + ((t8304 + ((t8306 + ((t8307 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM81R24S0 : Bundle.Follows s 1099511627776 wireM81R24S0.1 wireM81R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM81R28S0 : ℕ × ℕ := ⟨(v1200 + ((v1229 + ((v1240 + ((v1300 + ((v603 + ((v1390 + ((v740 + ((v747 + ((v812 + ((v814 + ((t4671 + ((t3076 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8309 + ((t8311 + ((t8312 + ((t8313 + ((t8314 + ((t8319 + ((t8321 + ((t8322 + ((t8326 + ((t8327 + ((t8330 + ((t8331 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM81R28S0 : Bundle.Follows s 35184372088832 wireM81R28S0.1 wireM81R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM81R28S1 : ℕ × ℕ := ⟨(t3204 + ((t4714 + ((t4726 + ((t4755 + ((t4756 + ((t4757 + ((t4759 + ((t4760 + ((t4761 + ((t4762 + ((t4763 + ((t4765 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8334 + ((t8336 + ((t8337 + ((t8344 + ((t8345 + ((t8346 + ((t8348 + ((t8349 + ((t8350 + ((t8351 + ((t8352 + ((t8354 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM81R28S1 : Bundle.Follows s 35184372088832 wireM81R28S1.1 wireM81R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM81R28S2 : ℕ × ℕ := ⟨(t4766 + ((t3237 + ((t4767 + ((t4768 + ((t4769 + ((t3248 + ((t4770 + ((t4771 + ((t4772 + ((t3255 + ((t3256 + ((t4773 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8355 + ((t8372 + ((t8373 + ((t8374 + ((t8375 + ((t8387 + ((t8388 + ((t8389 + ((t8390 + ((t8397 + ((t8398 + ((t8399 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM81R28S2 : Bundle.Follows s 35184372088832 wireM81R28S2.1 wireM81R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM81R28S3 : ℕ × ℕ := ⟨(t4774 + ((t3257 + ((t3258 + ((t3259 + ((t4775 + ((t4776 + ((t3260 + ((t4777 + ((t4778 + ((t4779 + ((t3273 + ((t4780 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8400 + ((t8402 + ((t8403 + ((t8404 + ((t8405 + ((t8406 + ((t8407 + ((t8408 + ((t8409 + ((t8410 + ((t8423 + ((t8424 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM81R28S3 : Bundle.Follows s 35184372088832 wireM81R28S3.1 wireM81R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM81R18S0 : ℕ × ℕ := ⟨(t6333 + ((t5753 + (0 <<< 5)) <<< 5)), (t8310 + ((t8422 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM81R18S0 : Bundle.Follows s 1073741824 wireM81R18S0.1 wireM81R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

lemma q8288 : Good s t8288 := Quick.move hs ready readyGate15 t8288 q6344 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8289 : Good s t8289 := Bundle.recover ready fiveMask_ok wiredM81R24S0 0 (by decide) t8289 q6576 (by decide +kernel) (by decide +kernel)
lemma q8290 : Good s t8290 := Bundle.recover ready fiveMask_ok wiredM81R24S0 5 (by decide) t8290 q6578 (by decide +kernel) (by decide +kernel)
lemma q8291 : Good s t8291 := Bundle.recover ready fiveMask_ok wiredM81R24S0 10 (by decide) t8291 q6580 (by decide +kernel) (by decide +kernel)
lemma q8292 : Good s t8292 := Bundle.recover ready fiveMask_ok wiredM81R24S0 15 (by decide) t8292 q6582 (by decide +kernel) (by decide +kernel)
lemma q8293 : Good s t8293 := Bundle.recover ready fiveMask_ok wiredM81R24S0 20 (by decide) t8293 q6584 (by decide +kernel) (by decide +kernel)
lemma q8294 : Good s t8294 := Bundle.recover ready fiveMask_ok wiredM81R24S0 25 (by decide) t8294 q6586 (by decide +kernel) (by decide +kernel)
lemma q8295 : Good s t8295 := shift hs t8295 36318278057985 0x23a0074e50003000c9e0057d7000e000c9000583a0019000e1b00585e00130051d40031a5001a004c6b003202001a0051560032040015005187003333001a00518e0032ea00010055ff0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8296 : Good s t8296 := shift hs t8296 36318278058016 0x2270074e50003000c640057d7000e000e1000583a0019000c9000585e001300519c0031a5001a00512b003202001a004c6b0032040015005616003333001a0051870032ea000100518e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells154 : List ℕ := [rawCell9856, rawCell9857, rawCell9858, rawCell9859, rawCell9860, rawCell9861, rawCell9862, rawCell9863, rawCell9864, rawCell9865, rawCell9866, rawCell9867, rawCell9868, rawCell9869, rawCell9870, rawCell9871, rawCell9872, rawCell9873, rawCell9874, rawCell9875, rawCell9876, rawCell9877, rawCell9878, rawCell9879, rawCell9880, rawCell9881, rawCell9882, rawCell9883, rawCell9884, rawCell9885, rawCell9886, rawCell9887, rawCell9888, rawCell9889, rawCell9890, rawCell9891, rawCell9892, rawCell9893, rawCell9894, rawCell9895, rawCell9896, rawCell9897, rawCell9898, rawCell9899, rawCell9900, rawCell9901, rawCell9902, rawCell9903, rawCell9904, rawCell9905, rawCell9906, rawCell9907, rawCell9908, rawCell9909, rawCell9910, rawCell9911, rawCell9912, rawCell9913, rawCell9914, rawCell9915, rawCell9916, rawCell9917, rawCell9918, rawCell9919]
noncomputable def group154 : Short.Bucket s stream stride := ⟨cells154,by decide +kernel,directPush (x:=rawCell9856) (by decide +kernel) q8233 (directPush (x:=rawCell9857) (by decide +kernel) q8234 (directPush (x:=rawCell9858) (by decide +kernel) q8235 (directPush (x:=rawCell9859) (by decide +kernel) q8236 (directPush (x:=rawCell9860) (by decide +kernel) q8237 (directPush (x:=rawCell9861) (by decide +kernel) q8238 (directPush (x:=rawCell9862) (by decide +kernel) q8239 (directPush (x:=rawCell9863) (by decide +kernel) q8240 (directPush (x:=rawCell9864) (by decide +kernel) q8241 (directPush (x:=rawCell9865) (by decide +kernel) q8242 (directPush (x:=rawCell9866) (by decide +kernel) q8243 (directPush (x:=rawCell9867) (by decide +kernel) q8244 (directPush (x:=rawCell9868) (by decide +kernel) q8245 (directPush (x:=rawCell9869) (by decide +kernel) q8246 (directPush (x:=rawCell9870) (by decide +kernel) q8247 (directPush (x:=rawCell9871) (by decide +kernel) q8248 (directPush (x:=rawCell9872) (by decide +kernel) q8249 (directPush (x:=rawCell9873) (by decide +kernel) q8250 (directPush (x:=rawCell9874) (by decide +kernel) q8251 (directPush (x:=rawCell9875) (by decide +kernel) q8252 (directPush (x:=rawCell9876) (by decide +kernel) q8253 (directPush (x:=rawCell9877) (by decide +kernel) q8254 (directPush (x:=rawCell9878) (by decide +kernel) q8255 (directPush (x:=rawCell9879) (by decide +kernel) q8256 (directPush (x:=rawCell9880) (by decide +kernel) q8257 (directPush (x:=rawCell9881) (by decide +kernel) q8258 (directPush (x:=rawCell9882) (by decide +kernel) q8259 (directPush (x:=rawCell9883) (by decide +kernel) q8260 (directPush (x:=rawCell9884) (by decide +kernel) q8261 (directPush (x:=rawCell9885) (by decide +kernel) q8262 (directPush (x:=rawCell9886) (by decide +kernel) q8263 (directPush (x:=rawCell9887) (by decide +kernel) q8264 (directPush (x:=rawCell9888) (by decide +kernel) q8265 (directPush (x:=rawCell9889) (by decide +kernel) q8266 (directPush (x:=rawCell9890) (by decide +kernel) q8267 (directPush (x:=rawCell9891) (by decide +kernel) q8268 (directPush (x:=rawCell9892) (by decide +kernel) q8269 (directPush (x:=rawCell9893) (by decide +kernel) q8270 (directPush (x:=rawCell9894) (by decide +kernel) q8271 (directPush (x:=rawCell9895) (by decide +kernel) q8272 (directPush (x:=rawCell9896) (by decide +kernel) q8273 (directPush (x:=rawCell9897) (by decide +kernel) q8274 (directPush (x:=rawCell9898) (by decide +kernel) q8275 (directPush (x:=rawCell9899) (by decide +kernel) q8276 (directPush (x:=rawCell9900) (by decide +kernel) q8277 (directPush (x:=rawCell9901) (by decide +kernel) q8278 (directPush (x:=rawCell9902) (by decide +kernel) q8279 (directPush (x:=rawCell9903) (by decide +kernel) q8280 (directPush (x:=rawCell9904) (by decide +kernel) q8281 (directPush (x:=rawCell9905) (by decide +kernel) q8282 (directPush (x:=rawCell9906) (by decide +kernel) q8283 (directPush (x:=rawCell9907) (by decide +kernel) q8284 (directPush (x:=rawCell9908) (by decide +kernel) q8285 (directPush (x:=rawCell9909) (by decide +kernel) q8286 (directPush (x:=rawCell9910) (by decide +kernel) q8287 (directPush (x:=rawCell9911) (by decide +kernel) q8288 (directPush (x:=rawCell9912) (by decide +kernel) q8289 (directPush (x:=rawCell9913) (by decide +kernel) q8290 (directPush (x:=rawCell9914) (by decide +kernel) q8291 (directPush (x:=rawCell9915) (by decide +kernel) q8292 (directPush (x:=rawCell9916) (by decide +kernel) q8293 (directPush (x:=rawCell9917) (by decide +kernel) q8294 (directPush (x:=rawCell9918) (by decide +kernel) q8295 (directPush (x:=rawCell9919) (by decide +kernel) q8296 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8297 : Good s t8297 := shift hs t8297 36318278057984 0x160074e500080002330057d700050002290057fa001c00022700583a000900023a00585e001200137700323f0015001433003192000a00111b003290000f000c770031f40018000c64003202000d000c9e003204001a000dff0032a90007000c5900321e0005000c8d0032480002000e100033330016000c900032ea000d000e1b0033b6000d0056140016ab001800519c0012d800170051d400130d000f00512b0017b80009004c6b0013d100130051560017f600130051410017f4001b004c890013bb0013005158001826001400561600235e0005005187001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8298 : Good s t8298 := shift hs t8298 36318278057984 0x55700587b00100002330057d7000a0002290057fa001800022700583a001700023a00585e000a000fdf00349f000700137700323f001200180b0031ac001d0014c60031a80003001433003192001200150e0031cd00090015320031ba0012000def0031a60018000e280031a5000d000f780031db00190010140031f9000200111b003290001e000c770031f4000f000c640032020016000c9e0032040010000dff0032a90003000c5900321e000d000c8d0032480018000e100033330008000c900032ea000d000e1b0033b6001d0056140016ab000600518f00127c00030051b20012fc000600519c0012d800120051d400130d0017005671001a5b00090052470015e2001b00568f001a890002004c6b0013d100020051560017f6000b0051410017f40001004c890013bb0003005158001826000b00561600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8299 : Good s t8299 := shift hs t8299 36318278059008 0x2290074e50003000c770057d7000e000c5900583a0019000c8d00585e00130055de0031a5001a004c6f003202001a004c420032040015005141003333001a004c890032ea00010051580033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8300 : Good s t8300 := shift hs t8300 36318278057984 0x160074e500020003210057e4001c0002330057d700040002290057fa001b00022700583a001600023a00585e000d000fdf00349f001500137700323f000a00180b0031ac000a0014330031920015000def0031a60018000f780031db00050010140031f9000200111b0032900013000c770031f40009000c640032020018000c9e0032040011000dff0032a90014000c5900321e0002000c8d003248000c000e100033330006000c900032ea000b000e1b0033b6000b0056140016ab00070055de0016fc0018005671001a5b001b0052470015e2001300568f001a890014004c6f00139a0018004c42001397001100512b0017b8000e004c6b0013d1000b0051560017f6000b0051410017f4001c004c890013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8301 : Good s t8301 := Bundle.recover ready fiveMask_ok wiredM81R24S0 30 (by decide) t8301 q6594 (by decide +kernel) (by decide +kernel)
lemma q8302 : Good s t8302 := Bundle.recover ready fiveMask_ok wiredM81R24S0 35 (by decide) t8302 q6596 (by decide +kernel) (by decide +kernel)
lemma q8303 : Good s t8303 := Bundle.recover ready fiveMask_ok wiredM81R24S0 40 (by decide) t8303 q6598 (by decide +kernel) (by decide +kernel)
lemma q8304 : Good s t8304 := Bundle.recover ready fiveMask_ok wiredM81R24S0 45 (by decide) t8304 q6602 (by decide +kernel) (by decide +kernel)
lemma q8305 : Good s t8305 := shift hs t8305 36318278090752 0x2330074e5000300111b0057d7000e000c6400583a0019000c9e00585e001300512c0031a5001a0051c6003202001a0051cb003204001500512b003333001a004c6b0032ea00010051560033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8306 : Good s t8306 := Bundle.recover ready fiveMask_ok wiredM81R24S0 50 (by decide) t8306 q6603 (by decide +kernel) (by decide +kernel)
lemma q8307 : Good s t8307 := Bundle.recover ready fiveMask_ok wiredM81R24S0 55 (by decide) t8307 q6605 (by decide +kernel) (by decide +kernel)
lemma q8308 : Good s t8308 := Quick.move hs ready readyGate24 t8308 q6607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8309 : Good s t8309 := Bundle.recover ready fiveMask_ok wiredM81R28S0 0 (by decide) t8309 p1200 (by decide +kernel) (by decide +kernel)
lemma q8310 : Good s t8310 := Bundle.recover ready fiveMask_ok wiredM81R18S0 0 (by decide) t8310 q6333 (by decide +kernel) (by decide +kernel)
lemma q8311 : Good s t8311 := Bundle.recover ready fiveMask_ok wiredM81R28S0 5 (by decide) t8311 p1229 (by decide +kernel) (by decide +kernel)
lemma q8312 : Good s t8312 := Bundle.recover ready fiveMask_ok wiredM81R28S0 10 (by decide) t8312 p1240 (by decide +kernel) (by decide +kernel)
lemma q8313 : Good s t8313 := Bundle.recover ready fiveMask_ok wiredM81R28S0 15 (by decide) t8313 p1300 (by decide +kernel) (by decide +kernel)
lemma q8314 : Good s t8314 := Bundle.recover ready fiveMask_ok wiredM81R28S0 20 (by decide) t8314 p603 (by decide +kernel) (by decide +kernel)
lemma q8315 : Good s t8315 := shift hs t8315 36353677983744 0x5190074e500030019a10057d7000e00132700583a001900136200585e001300552f0031a5001a005217003202001a0052280032040015005508003333001a00512e0032ea000100553a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8316 : Good s t8316 := shift hs t8316 36354750676992 0x8060074e500030024c80057d7000e001e2000583a001900211700585e00130060640031a5001a006087003202001a006083003204001500625c003333001a005fd10032ea00010062520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8317 : Good s t8317 := shift hs t8317 36386962931712 0x15e0074e500080008090057d700050008490057fa001c00067600583a000900075c00585e001200291200323f00150026a8003192000a002672003290000f0023830031f40018001708003202000d001767003204001a00267d0032a90007001eab00321e0005001fa90032480002001a1200333300160017b10032ea000d001aa00033b6000d005e880016ab001800597c0012d80017005b4c00130d000f005a8d0017b800090056e40013d10013005c6d0017f60013005da50017f4001b005b170013bb0013005dc50018260014005e7a00235e0005005ad8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8318 : Good s t8318 := shift hs t8318 37383428931585 0x3c50074e500030010dd0057d7000e000d1400583a001900108700585e0013004e210031a5001a0052be003202001a00577f0032040015005273003333001a0052230032ea00010057530033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8319 : Good s t8319 := Bundle.recover ready fiveMask_ok wiredM81R28S0 25 (by decide) t8319 p1390 (by decide +kernel) (by decide +kernel)
lemma q8320 : Good s t8320 := shift hs t8320 37384470134784 0x830074e500080003540057d700050003470057fa001c0003f600583a000900038400585e00120010b100323f001500113c003192000a00113f003290000f000d540031f40018000daf003202000d000d94003204001a000fc40032a90007000cca00321e0005000db4003248000200102c0033330016000de90032ea000d000ffe0033b6000d0057a10016ab00180051930012d8001700524c00130d000f00513f0017b80009004c3c0013d100130051800017f600130050f10017f4001b004c5c0013bb00130051ae00182600140055a800235e0005005172001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8321 : Good s t8321 := Bundle.recover ready fiveMask_ok wiredM81R28S0 30 (by decide) t8321 p740 (by decide +kernel) (by decide +kernel)
lemma q8322 : Good s t8322 := Bundle.recover ready fiveMask_ok wiredM81R28S0 35 (by decide) t8322 p747 (by decide +kernel) (by decide +kernel)
lemma q8323 : Good s t8323 := shift hs t8323 37385542829056 0x6b30074e500030016270057d7000e00163d00583a001900162800585e00130058560031a5001a0054b9003202001a0054b00032040015005893003333001a0054bd0032ea00010058880033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8324 : Good s t8324 := shift hs t8324 37417755115520 0x580074e500080003e40057d700050002f30057fa001c0002e700583a00090002f800585e001200129c00323f0015001506003192000a001736003290000f0013c90031f40018000e54003202000d000e45003204001a0013920032a90007000c8000321e0005000cc30032480002000d3c0033330016000c1e0032ea000d000e9c0033b6000d00535f0016ab001800494d0012d800170049c100130d000f0052930017b80009004e0f0013d100130053580017f60013004e170017f4001b0049af0013bb0013004ee7001826001400520900235e0005004d8e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8325 : Good s t8325 := shift hs t8325 38482906972192 0x70000587b00100005760057d7000a0005e80057fa001800076000583a001700062c00585e000a001d5f00349f000700149a00323f00120014aa0031ac001d0013680031a800030014fd003192001200178e0031cd00090014660031ba001200106f0031a600180010240031a5000d00138e0031db00190011270031f90002001389003290001e00109c0031f4000f0012620032020016000ffa00320400100015a70032a9000300142800321e000d0010ff003248001800169000333300080013590032ea000d0012e50033b6001d0054510016ab000600511100127c0003004c520012fc000600511b0012d80012004c6300130d001700561e001a5b00090051730015e2001b005166001a8900020051c20013d100020051c70017f6000b0057000017f4000100525c0013bb0003005261001826000b005b0100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8326 : Good s t8326 := Bundle.recover ready fiveMask_ok wiredM81R28S0 40 (by decide) t8326 p812 (by decide +kernel) (by decide +kernel)
lemma q8327 : Good s t8327 := Bundle.recover ready fiveMask_ok wiredM81R28S0 45 (by decide) t8327 p814 (by decide +kernel) (by decide +kernel)
lemma q8328 : Good s t8328 := shift hs t8328 39582418599936 0x4580074e50002000a400057e4001c0008940057d700040009980057fa001b00094600583a001600097600585e000d002bf500349f0015001ebe00323f000a0025350031ac000a002458003192001500180d0031a600180020630031db00050022b80031f90002001b37003290001300186a0031f400090017c4003202001800183e00320400110022480032a90014001ae400321e0002001ded003248000c001d5f0033330006001a420032ea000b001de90033b6000b005a260016ab0007005c770016fc0018005808001a5b001b0055a60015e20013005c6a001a89001400529500139a001800532600139700110055e20017b8000e0051da0013d1000b0057280017f6000b0056d80017f4001c00536f0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8329 : Good s t8329 := shift hs t8329 70368744180736 0x63f0074e50002000a260057e4001c000a800057d70004000b060057fa001b00097f00583a0016000a4800585e000d00108a00349f001500172a00323f000a001afc0031ac000a0022210031920015001ee50031a600180019860031db0005001c570031f9000200249700329000130024b50031f40009001cc60032020018001fad003204001100277e0032a9001400238500321e0002002373003248000c0020560033330006001ca50032ea000b0020bd0033b6000b0060970016ab00070065550016fc0018006040001a5b001b005d1a0015e2001300603a001a89001400620f00139a001800620e00139700110061290017b8000e005de00013d1000b0061260017f6000b0064a60017f4001c00617c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8330 : Good s t8330 := Bundle.recover ready fiveMask_ok wiredM81R28S0 50 (by decide) t8330 q4671 (by decide +kernel) (by decide +kernel)
lemma q8331 : Good s t8331 := Bundle.recover ready fiveMask_ok wiredM81R28S0 55 (by decide) t8331 q3076 (by decide +kernel) (by decide +kernel)
lemma q8332 : Good s t8332 := shift hs t8332 70368777765889 0x8230074e500030018990057d7000e0010b200583a00190016d500585e001300566d0031a5001a00555f003202001a005a910032040015005199003333001a0052500032ea00010057bb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8333 : Good s t8333 := shift hs t8333 70368778846208 0x8c30074e50003001c770057d7000e0014c700583a001900169c00585e00130059d90031a5001a005a2f003202001a005a28003204001500564b003333001a00520a0032ea000100575a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8334 : Good s t8334 := Bundle.recover ready fiveMask_ok wiredM81R28S1 0 (by decide) t8334 q3204 (by decide +kernel) (by decide +kernel)
lemma q8335 : Good s t8335 := shift hs t8335 70368811286560 0xad400587b001000086b0057d7000a0008780057fa001800095800583a00170008a000585e000a0010ad00349f00070016f500323f001200238f0031ac001d001f010031a8000300239100319200120022100031cd0009001f080031ba00120017600031a600180017980031a5000d001a830031db00190017d30031f90002001b2b003290001e0017e90031f4000f001af500320200160017d60032040010001c730032a90003001add00321e000d00180e0032480018001e630033330008001b200032ea000d001ba30033b6001d0058800016ab000600589b00127c00030054f40012fc00060058e10012d8001200552d00130d0017005cad001a5b000900590a0015e2001b0058df001a8900020058fd0013d100020058d00017f6000b005d440017f4000100590f0013bb00030058d1001826000b00603400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8336 : Good s t8336 := Bundle.recover ready fiveMask_ok wiredM81R28S1 5 (by decide) t8336 q4714 (by decide +kernel) (by decide +kernel)
lemma q8337 : Good s t8337 := Bundle.recover ready fiveMask_ok wiredM81R28S1 10 (by decide) t8337 q4726 (by decide +kernel) (by decide +kernel)
lemma q8338 : Good s t8338 := shift hs t8338 70368844840961 0xb470074e500030022bf0057d7000e001f0800583a00190025df00585e0013005fbf0031a5001a005dbd003202001a0061180032040015006113003333001a0061340032ea00010064810033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8339 : Good s t8339 := shift hs t8339 70368844840992 0xad40074e50003001f010057d7000e00221000583a0019001f0800585e0013005fb20031a5001a00610f003202001a005dbd0032040015006491003333001a0061130032ea00010061340033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8340 : Good s t8340 := shift hs t8340 70368844840960 0x8ab0074e50008000b410057d70005000b460057fa001c000ad400583a0009000b4700585e001200270d00323f0015002ebe003192000a002a9b003290000f0026c50031f40018001f01003202000d0022bf003204001a0029220032a9000700239100321e000500270600324800020022100033330016001f080032ea000d0025df0033b6000d00657e0016ab0018005fb20012d80017005fbf00130d000f00610f0017b80009005dbd0013d100130061180017f6001300624c0017f4001b005fe40013bb0013006227001826001400649100235e0005006113001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8341 : Good s t8341 := shift hs t8341 70368844840960 0x302e00587b0010000b410057d7000a000b460057fa0018000ad400583a0017000b4700585e000a001fbc00349f000700270d00323f0012002eef0031ac001d0030030031a80003002ebe0031920012002ffe0031cd00090030100031ba00120026ac0031a600180022d60031a5000d00238f0031db00190026cc0031f90002002a9b003290001e0026c50031f4000f001f0100320200160022bf00320400100029220032a9000300239100321e000d00270600324800180022100033330008001f080032ea000d0025df0033b6001d00657e0016ab0006005f8d00127c0003005f9d0012fc0006005fb20012d80012005fbf00130d00170061ea001a5b0009005f820015e2001b0061f2001a890002005dbd0013d100020061180017f6000b00624c0017f40001005fe40013bb0003006227001826000b00649100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8342 : Good s t8342 := shift hs t8342 70368844841984 0xb460074e500030026c50057d7000e00239100583a001900270600585e00130062380031a5001a005fa9003202001a005fc6003204001500624c003333001a005fe40032ea00010062270033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8343 : Good s t8343 := shift hs t8343 70368844840960 0x8ab0074e50002000b3e0057e4001c000b410057d70004000b460057fa001b000ad400583a0016000b4700585e000d001fbc00349f001500270d00323f000a002eef0031ac000a002ebe00319200150026ac0031a6001800238f0031db00050026cc0031f90002002a9b00329000130026c50031f40009001f0100320200180022bf00320400110029220032a9001400239100321e0002002706003248000c0022100033330006001f080032ea000b0025df0033b6000b00657e0016ab00070062380016fc00180061ea001a5b001b005f820015e200130061f2001a890014005fa900139a0018005fc6001397001100610f0017b8000e005dbd0013d1000b0061180017f6000b00624c0017f4001c005fe40013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8344 : Good s t8344 := Bundle.recover ready fiveMask_ok wiredM81R28S1 15 (by decide) t8344 q4755 (by decide +kernel) (by decide +kernel)
lemma q8345 : Good s t8345 := Bundle.recover ready fiveMask_ok wiredM81R28S1 20 (by decide) t8345 q4756 (by decide +kernel) (by decide +kernel)
lemma q8346 : Good s t8346 := Bundle.recover ready fiveMask_ok wiredM81R28S1 25 (by decide) t8346 q4757 (by decide +kernel) (by decide +kernel)
lemma q8347 : Good s t8347 := shift hs t8347 70368844873728 0xb410074e50003002a9b0057d7000e001f0100583a00190022bf00585e0013005fbc0031a5001a00622f003202001a006251003204001500610f003333001a005dbd0032ea00010061180033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8348 : Good s t8348 := Bundle.recover ready fiveMask_ok wiredM81R28S1 30 (by decide) t8348 q4759 (by decide +kernel) (by decide +kernel)
lemma q8349 : Good s t8349 := Bundle.recover ready fiveMask_ok wiredM81R28S1 35 (by decide) t8349 q4760 (by decide +kernel) (by decide +kernel)
lemma q8350 : Good s t8350 := Bundle.recover ready fiveMask_ok wiredM81R28S1 40 (by decide) t8350 q4761 (by decide +kernel) (by decide +kernel)
lemma q8351 : Good s t8351 := Bundle.recover ready fiveMask_ok wiredM81R28S1 45 (by decide) t8351 q4762 (by decide +kernel) (by decide +kernel)
lemma q8352 : Good s t8352 := Bundle.recover ready fiveMask_ok wiredM81R28S1 50 (by decide) t8352 q4763 (by decide +kernel) (by decide +kernel)
lemma q8353 : Good s t8353 := shift hs t8353 70368845889536 0xb3e0074e500030026ac0057d7000e00238f00583a00190026cc00585e00130061f90031a5001a005f8d003202001a005f9d00320400150061ea003333001a005f820032ea00010061f20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8354 : Good s t8354 := Bundle.recover ready fiveMask_ok wiredM81R28S1 55 (by decide) t8354 q4765 (by decide +kernel) (by decide +kernel)
lemma q8355 : Good s t8355 := Bundle.recover ready fiveMask_ok wiredM81R28S2 0 (by decide) t8355 q4766 (by decide +kernel) (by decide +kernel)
lemma q8356 : Good s t8356 := shift hs t8356 70369817919491 0x8990074e500030017500057d7000e00155400583a0019001aa800585e00130055a40031a5001a00551e003202001a00599e0032040015005938003333001a00598a0032ea0001005dcc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8357 : Good s t8357 := shift hs t8357 70369817919522 0x6f90074e5000300118c0057d7000e00152300583a001900155400585e00130050640031a5001a005496003202001a00551e00320400150058fb003333001a0059380032ea000100598a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8358 : Good s t8358 := shift hs t8358 70369817919584 0x7e60074e5000300150b0057d7000e0018a200583a001900158d00585e00130054180031a5001a0058e5003202001a0054be0032040015005d62003333001a00591f0032ea00010058fb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8359 : Good s t8359 := shift hs t8359 70369817919552 0x2b30074e500080006bd0057d700050006bf0057fa001c0007e600583a00090006d100585e001200138b00323f001500146d003192000a001509003290000f00118a0031f4001800150b003202000d0011cc003204001a0018a30032a9000700154e00321e000500121300324800020018a2003333001600158d0032ea000d0015230033b6000d0054670016ab00180054180012d80017004fe800130d000f0058e50017b800090054be0013d100130054960017f600130058f20017f4001b0054e40013bb00130054ee0018260014005d6200235e000500591f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8360 : Good s t8360 := shift hs t8360 70369817919552 0x73e00587b00100006bd0057d7000a0006bf0057fa00180007e600583a00170006d100585e000a000ddd00349f000700138b00323f00120014740031ac001d00144d0031a8000300146d00319200120018140031cd00090014ef0031ba00120011b90031a6001800115f0031a5000d00153c0031db00190011d70031f90002001509003290001e00118a0031f4000f00150b00320200160011cc00320400100018a30032a9000300154e00321e000d00121300324800180018a2003333000800158d0032ea000d0015230033b6001d0054670016ab000600546600127c0003004f870012fc00060054180012d80012004fe800130d00170058d2001a5b00090054ba0015e2001b005488001a8900020054be0013d100020054960017f6000b0058f20017f400010054e40013bb00030054ee001826000b005d6200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells155 : List ℕ := [rawCell9920, rawCell9921, rawCell9922, rawCell9923, rawCell9924, rawCell9925, rawCell9926, rawCell9927, rawCell9928, rawCell9929, rawCell9930, rawCell9931, rawCell9932, rawCell9933, rawCell9934, rawCell9935, rawCell9936, rawCell9937, rawCell9938, rawCell9939, rawCell9940, rawCell9941, rawCell9942, rawCell9943, rawCell9944, rawCell9945, rawCell9946, rawCell9947, rawCell9948, rawCell9949, rawCell9950, rawCell9951, rawCell9952, rawCell9953, rawCell9954, rawCell9955, rawCell9956, rawCell9957, rawCell9958, rawCell9959, rawCell9960, rawCell9961, rawCell9962, rawCell9963, rawCell9964, rawCell9965, rawCell9966, rawCell9967, rawCell9968, rawCell9969, rawCell9970, rawCell9971, rawCell9972, rawCell9973, rawCell9974, rawCell9975, rawCell9976, rawCell9977, rawCell9978, rawCell9979, rawCell9980, rawCell9981, rawCell9982, rawCell9983]
noncomputable def group155 : Short.Bucket s stream stride := ⟨cells155,by decide +kernel,directPush (x:=rawCell9920) (by decide +kernel) q8297 (directPush (x:=rawCell9921) (by decide +kernel) q8298 (directPush (x:=rawCell9922) (by decide +kernel) q8299 (directPush (x:=rawCell9923) (by decide +kernel) q8300 (directPush (x:=rawCell9924) (by decide +kernel) q8301 (directPush (x:=rawCell9925) (by decide +kernel) q8302 (directPush (x:=rawCell9926) (by decide +kernel) q8303 (directPush (x:=rawCell9927) (by decide +kernel) q8304 (directPush (x:=rawCell9928) (by decide +kernel) q8305 (directPush (x:=rawCell9929) (by decide +kernel) q8306 (directPush (x:=rawCell9930) (by decide +kernel) q8307 (directPush (x:=rawCell9931) (by decide +kernel) q8308 (directPush (x:=rawCell9932) (by decide +kernel) q8309 (directPush (x:=rawCell9933) (by decide +kernel) q8310 (directPush (x:=rawCell9934) (by decide +kernel) q8311 (directPush (x:=rawCell9935) (by decide +kernel) q8312 (directPush (x:=rawCell9936) (by decide +kernel) q8313 (directPush (x:=rawCell9937) (by decide +kernel) q8314 (directPush (x:=rawCell9938) (by decide +kernel) q8315 (directPush (x:=rawCell9939) (by decide +kernel) q8316 (directPush (x:=rawCell9940) (by decide +kernel) q8317 (directPush (x:=rawCell9941) (by decide +kernel) q8318 (directPush (x:=rawCell9942) (by decide +kernel) q8319 (directPush (x:=rawCell9943) (by decide +kernel) q8320 (directPush (x:=rawCell9944) (by decide +kernel) q8321 (directPush (x:=rawCell9945) (by decide +kernel) q8322 (directPush (x:=rawCell9946) (by decide +kernel) q8323 (directPush (x:=rawCell9947) (by decide +kernel) q8324 (directPush (x:=rawCell9948) (by decide +kernel) q8325 (directPush (x:=rawCell9949) (by decide +kernel) q8326 (directPush (x:=rawCell9950) (by decide +kernel) q8327 (directPush (x:=rawCell9951) (by decide +kernel) q8328 (directPush (x:=rawCell9952) (by decide +kernel) q8329 (directPush (x:=rawCell9953) (by decide +kernel) q8330 (directPush (x:=rawCell9954) (by decide +kernel) q8331 (directPush (x:=rawCell9955) (by decide +kernel) q8332 (directPush (x:=rawCell9956) (by decide +kernel) q8333 (directPush (x:=rawCell9957) (by decide +kernel) q8334 (directPush (x:=rawCell9958) (by decide +kernel) q8335 (directPush (x:=rawCell9959) (by decide +kernel) q8336 (directPush (x:=rawCell9960) (by decide +kernel) q8337 (directPush (x:=rawCell9961) (by decide +kernel) q8338 (directPush (x:=rawCell9962) (by decide +kernel) q8339 (directPush (x:=rawCell9963) (by decide +kernel) q8340 (directPush (x:=rawCell9964) (by decide +kernel) q8341 (directPush (x:=rawCell9965) (by decide +kernel) q8342 (directPush (x:=rawCell9966) (by decide +kernel) q8343 (directPush (x:=rawCell9967) (by decide +kernel) q8344 (directPush (x:=rawCell9968) (by decide +kernel) q8345 (directPush (x:=rawCell9969) (by decide +kernel) q8346 (directPush (x:=rawCell9970) (by decide +kernel) q8347 (directPush (x:=rawCell9971) (by decide +kernel) q8348 (directPush (x:=rawCell9972) (by decide +kernel) q8349 (directPush (x:=rawCell9973) (by decide +kernel) q8350 (directPush (x:=rawCell9974) (by decide +kernel) q8351 (directPush (x:=rawCell9975) (by decide +kernel) q8352 (directPush (x:=rawCell9976) (by decide +kernel) q8353 (directPush (x:=rawCell9977) (by decide +kernel) q8354 (directPush (x:=rawCell9978) (by decide +kernel) q8355 (directPush (x:=rawCell9979) (by decide +kernel) q8356 (directPush (x:=rawCell9980) (by decide +kernel) q8357 (directPush (x:=rawCell9981) (by decide +kernel) q8358 (directPush (x:=rawCell9982) (by decide +kernel) q8359 (directPush (x:=rawCell9983) (by decide +kernel) q8360 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8361 : Good s t8361 := shift hs t8361 70369817920514 0x7590074e500030013690057d7000e00120100583a001900170700585e00130055e00031a5001a005032003202001a0055c000320400150054ee003333001a00552b0032ea00010059ca0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8362 : Good s t8362 := shift hs t8362 70369817920545 0x5950074e50003000f4e0057d7000e00121300583a001900120100585e00130050d10031a5001a004fc6003202001a00503200320400150054e4003333001a0054ee0032ea000100552b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8363 : Good s t8363 := shift hs t8363 70369817920576 0x6bf0074e5000300118a0057d7000e00154e00583a001900121300585e00130054ef0031a5001a0054d7003202001a004fc600320400150058f2003333001a0054e40032ea00010054ee0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8364 : Good s t8364 := shift hs t8364 70369817920544 0x22b0074e500080005a50057d700050007430057fa001c0006bf00583a000900059500585e00120010a900323f00150015a9003192000a0015df003290000f0015990031f4001800118a003202000d000f4e003204001a001abf0032a900070018a300321e00050015d1003248000200154e00333300160012130032ea000d0012010033b6000d004fdb0016ab00180054ef0012d800170050d100130d000f0054d70017b80009004fc60013d100130050320017f60013005c600017f4001b00587d0013bb00130055d500182600140058f200235e00050054e4001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8365 : Good s t8365 := shift hs t8365 70369817920544 0x64700587b00100005a50057d7000a0007430057fa00180006bf00583a001700059500585e000a000c8400349f00070010a900323f00120011700031ac001d0011b20031a800030015a9003192001200146d0031cd00090011d30031ba0012000ed20031a600180011a20031a5000d00115f0031db0019000f500031f900020015df003290001e0015990031f4000f00118a0032020016000f4e0032040010001abf0032a900030018a300321e000d0015d1003248001800154e00333300080012130032ea000d0012010033b6001d004fdb0016ab0006004f7500127c0003004b3c0012fc00060054ef0012d800120050d100130d0017005418001a5b0009004fe80015e2001b005064001a890002004fc60013d100020050320017f6000b005c600017f4000100587d0013bb00030055d5001826000b0058f200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8366 : Good s t8366 := shift hs t8366 70369817921537 0x7950074e5000300162e0057d7000e0015d100583a001900179400585e00130059820031a5001a005430003202001a00598b003204001500587d003333001a0055d50032ea00010059980033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8367 : Good s t8367 := shift hs t8367 70369817921568 0x7430074e500030015990057d7000e0018a300583a00190015d100585e00130058380031a5001a005842003202001a0054300032040015005c60003333001a00587d0032ea00010055d50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8368 : Good s t8368 := shift hs t8368 70369817921536 0x41c0074e500080008800057d700050009930057fa001c00074300583a000900079500585e00120017b000323f0015002240003192000a001d2e003290000f001d570031f40018001599003202000d00162e003204001a0020b80032a90007001abf00321e0005001a8b00324800020018a300333300160015d10032ea000d0017940033b6000d0059070016ab00180058380012d8001700598200130d000f0058420017b800090054300013d1001300598b0017f60013005e030017f4001b005a600013bb0013005dc00018260014005c6000235e000500587d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8369 : Good s t8369 := shift hs t8369 70369817921536 0x8f100587b00100008800057d7000a0009930057fa001800074300583a001700079500585e000a000d0300349f00070017b000323f00120015cf0031ac001d001f2d0031a8000300224000319200120015a90031cd00090017200031ba001200159e0031a600180019870031a5000d0011a20031db00190013a30031f90002001d2e003290001e001d570031f4000f001599003202001600162e00320400100020b80032a90003001abf00321e000d001a8b00324800180018a300333300080015d10032ea000d0017940033b6001d0059070016ab000600535700127c00030055430012fc00060058380012d8001200598200130d00170054ef001a5b00090050d10015e2001b0055e0001a8900020054300013d1000200598b0017f6000b005e030017f40001005a600013bb0003005dc0001826000b005c6000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8370 : Good s t8370 := shift hs t8370 70369817922560 0x9930074e50003001d570057d7000e001abf00583a0019001a8b00585e0013005e320031a5001a005a56003202001a005aab0032040015005e03003333001a005a600032ea0001005dc00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8371 : Good s t8371 := shift hs t8371 70369817921536 0x41c0074e500020007350057e4001c0008800057d700040009930057fa001b00074300583a001600079500585e000d000d0300349f00150017b000323f000a0015cf0031ac000a002240003192001500159e0031a600180011a20031db00050013a30031f90002001d2e0032900013001d570031f40009001599003202001800162e00320400110020b80032a90014001abf00321e0002001a8b003248000c0018a300333300060015d10032ea000b0017940033b6000b0059070016ab0007005e320016fc00180054ef001a5b001b0050d10015e200130055e0001a890014005a5600139a0018005aab00139700110058420017b8000e0054300013d1000b00598b0017f6000b005e030017f4001c005a600013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8372 : Good s t8372 := Bundle.recover ready fiveMask_ok wiredM81R28S2 5 (by decide) t8372 q3237 (by decide +kernel) (by decide +kernel)
lemma q8373 : Good s t8373 := Bundle.recover ready fiveMask_ok wiredM81R28S2 10 (by decide) t8373 q4767 (by decide +kernel) (by decide +kernel)
lemma q8374 : Good s t8374 := Bundle.recover ready fiveMask_ok wiredM81R28S2 15 (by decide) t8374 q4768 (by decide +kernel) (by decide +kernel)
lemma q8375 : Good s t8375 := Bundle.recover ready fiveMask_ok wiredM81R28S2 20 (by decide) t8375 q4769 (by decide +kernel) (by decide +kernel)
lemma q8376 : Good s t8376 := shift hs t8376 70369817952258 0x7620074e500030017090057d7000e00118c00583a001900175000585e00130051640031a5001a00551a003202001a0059840032040015005496003333001a00551e0032ea000100599e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8377 : Good s t8377 := shift hs t8377 70369817952289 0x5720074e500030011cf0057d7000e0011cc00583a001900118c00585e0013004b3c0031a5001a0054a8003202001a00551a00320400150054be003333001a0054960032ea000100551e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8378 : Good s t8378 := shift hs t8378 70369817952320 0x6bd0074e500030015090057d7000e00150b00583a00190011cc00585e0013004f750031a5001a005912003202001a0054a800320400150058e5003333001a0054be0032ea00010054960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8379 : Good s t8379 := shift hs t8379 70369817952288 0x22a0074e500080006d00057d700050005a50057fa001c0006bd00583a000900057200585e001200108800323f00150011b2003192000a00195e003290000f0015df0031f40018001509003202000d0011cf003204001a0015990032a9000700118a00321e0005000f4e003248000200150b00333300160011cc0032ea000d00118c0033b6000d00550a0016ab0018004f750012d80017004b3c00130d000f0059120017b800090054a80013d1001300551a0017f600130054d70017f4001b004fc60013bb001300503200182600140058e500235e00050054be001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8380 : Good s t8380 := shift hs t8380 70369817952288 0x65d00587b00100006d00057d7000a0005a50057fa00180006bd00583a001700057200585e000a000c4e00349f000700108800323f00120011830031ac001d0014c90031a800030011b2003192001200144d0031cd000900118f0031ba00120012a00031a60018000ed20031a5000d0011b90031db0019000f300031f9000200195e003290001e0015df0031f4000f00150900320200160011cf00320400100015990032a9000300118a00321e000d000f4e003248001800150b00333300080011cc0032ea000d00118c0033b6001d00550a0016ab00060054e200127c000300505d0012fc0006004f750012d80012004b3c00130d0017005466001a5b0009004f870015e2001b005017001a8900020054a80013d1000200551a0017f6000b0054d70017f40001004fc60013bb0003005032001826000b0058e500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8381 : Good s t8381 := shift hs t8381 70369817953281 0x6510074e500030016820057d7000e000f4e00583a001900136900585e00130055430031a5001a005372003202001a00596b0032040015004fc6003333001a0050320032ea00010055c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8382 : Good s t8382 := shift hs t8382 70369817953312 0x5a50074e500030015df0057d7000e00118a00583a0019000f4e00585e00130053570031a5001a0057a6003202001a00537200320400150054d7003333001a004fc60032ea00010050320033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8383 : Good s t8383 := shift hs t8383 70369817953280 0x3440074e5000800089a0057d700050008800057fa001c0005a500583a000900065100585e0012000ec500323f0015001f2d003192000a001d0b003290000f001d2e0031f400180015df003202000d001682003204001a001d570032a9000700159900321e000500162e003248000200118a0033330016000f4e0032ea000d0013690033b6000d0059030016ab00180053570012d8001700554300130d000f0057a60017b800090053720013d1001300596b0017f600130058420017f4001b0054300013bb001300598b00182600140054d700235e0005004fc6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8384 : Good s t8384 := shift hs t8384 70369817953280 0x81400587b001000089a0057d7000a0008800057fa00180005a500583a001700065100585e000a000bc600349f0007000ec500323f00120012b60031ac001d001f4c0031a80003001f2d00319200120011b20031cd00090013630031ba00120015910031a6001800159e0031a5000d000ed20031db001900105e0031f90002001d0b003290001e001d2e0031f4000f0015df00320200160016820032040010001d570032a9000300159900321e000d00162e003248001800118a0033330008000f4e0032ea000d0013690033b6001d0059030016ab00060053af00127c000300554e0012fc00060053570012d8001200554300130d0017004f75001a5b0009004b3c0015e2001b005164001a8900020053720013d1000200596b0017f6000b0058420017f400010054300013bb000300598b001826000b0054d700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8385 : Good s t8385 := shift hs t8385 70369817954304 0x8800074e50003001d2e0057d7000e00159900583a001900162e00585e0013005a050031a5001a005a53003202001a005a3a0032040015005842003333001a0054300032ea000100598b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8386 : Good s t8386 := shift hs t8386 70369817953280 0x3440074e500020005f10057e4001c00089a0057d700040008800057fa001b0005a500583a001600065100585e000d000bc600349f0015000ec500323f000a0012b60031ac000a001f2d00319200150015910031a60018000ed20031db000500105e0031f90002001d0b0032900013001d2e0031f400090015df00320200180016820032040011001d570032a9001400159900321e000200162e003248000c00118a0033330006000f4e0032ea000b0013690033b6000b0059030016ab0007005a050016fc0018004f75001a5b001b004b3c0015e20013005164001a890014005a5300139a0018005a3a00139700110057a60017b8000e0053720013d1000b00596b0017f6000b0058420017f4001c0054300013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8387 : Good s t8387 := Bundle.recover ready fiveMask_ok wiredM81R28S2 25 (by decide) t8387 q3248 (by decide +kernel) (by decide +kernel)
lemma q8388 : Good s t8388 := Bundle.recover ready fiveMask_ok wiredM81R28S2 30 (by decide) t8388 q4770 (by decide +kernel) (by decide +kernel)
lemma q8389 : Good s t8389 := Bundle.recover ready fiveMask_ok wiredM81R28S2 35 (by decide) t8389 q4771 (by decide +kernel) (by decide +kernel)
lemma q8390 : Good s t8390 := Bundle.recover ready fiveMask_ok wiredM81R28S2 40 (by decide) t8390 q4772 (by decide +kernel) (by decide +kernel)
lemma q8391 : Good s t8391 := shift hs t8391 70369817985025 0x75a0074e500030019ec0057d7000e0011cf00583a001900170900585e001300554e0031a5001a005803003202001a005d9500320400150054a8003333001a00551a0032ea00010059840033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8392 : Good s t8392 := shift hs t8392 70369817985056 0x6d00074e5000300195e0057d7000e00150900583a00190011cf00585e00130053af0031a5001a005bfa003202001a0058030032040015005912003333001a0054a80032ea000100551a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8393 : Good s t8393 := shift hs t8393 70369817985024 0x4160074e5000800097b0057d7000500089a0057fa001c0006d000583a000900075a00585e001200110300323f0015001f4c003192000a002079003290000f001d0b0031f4001800195e003202000d0019ec003204001a001d2e0032a900070015df00321e0005001682003248000200150900333300160011cf0032ea000d0017090033b6000d005d4a0016ab00180053af0012d8001700554e00130d000f005bfa0017b800090058030013d10013005d950017f600130057a60017f4001b0053720013bb001300596b001826001400591200235e00050054a8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8394 : Good s t8394 := shift hs t8394 70369817985024 0x8d100587b001000097b0057d7000a00089a0057fa00180006d000583a001700075a00585e000a000c8500349f000700110300323f00120016400031ac001d0022570031a80003001f4c00319200120014c90031cd00090015f00031ba00120019af0031a600180015910031a5000d0012a00031db001900134c0031f90002002079003290001e001d0b0031f4000f00195e00320200160019ec0032040010001d2e0032a900030015df00321e000d001682003248001800150900333300080011cf0032ea000d0017090033b6001d005d4a0016ab000600593600127c00030059180012fc00060053af0012d8001200554e00130d00170054e2001a5b000900505d0015e2001b005576001a8900020058030013d10002005d950017f6000b0057a60017f400010053720013bb000300596b001826000b00591200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8395 : Good s t8395 := shift hs t8395 70369817986048 0x89a0074e50003001d0b0057d7000e0015df00583a001900168200585e00130059dc0031a5001a005a33003202001a005a3f00320400150057a6003333001a0053720032ea000100596b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8396 : Good s t8396 := shift hs t8396 70369817985024 0x4160074e5000200072c0057e4001c00097b0057d7000400089a0057fa001b0006d000583a001600075a00585e000d000c8500349f001500110300323f000a0016400031ac000a001f4c00319200150019af0031a600180012a00031db000500134c0031f900020020790032900013001d0b0031f4000900195e00320200180019ec0032040011001d2e0032a900140015df00321e0002001682003248000c00150900333300060011cf0032ea000b0017090033b6000b005d4a0016ab00070059dc0016fc00180054e2001a5b001b00505d0015e20013005576001a890014005a3300139a0018005a3f0013970011005bfa0017b8000e0058030013d1000b005d950017f6000b0057a60017f4001c0053720013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8397 : Good s t8397 := Bundle.recover ready fiveMask_ok wiredM81R28S2 45 (by decide) t8397 q3255 (by decide +kernel) (by decide +kernel)
lemma q8398 : Good s t8398 := Bundle.recover ready fiveMask_ok wiredM81R28S2 50 (by decide) t8398 q3256 (by decide +kernel) (by decide +kernel)
lemma q8399 : Good s t8399 := Bundle.recover ready fiveMask_ok wiredM81R28S2 55 (by decide) t8399 q4773 (by decide +kernel) (by decide +kernel)
lemma q8400 : Good s t8400 := Bundle.recover ready fiveMask_ok wiredM81R28S3 0 (by decide) t8400 q4774 (by decide +kernel) (by decide +kernel)
lemma q8401 : Good s t8401 := shift hs t8401 70369818017792 0x97b0074e500030020790057d7000e00195e00583a00190019ec00585e00130059d80031a5001a005e06003202001a005dfa0032040015005bfa003333001a0058030032ea0001005d950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8402 : Good s t8402 := Bundle.recover ready fiveMask_ok wiredM81R28S3 5 (by decide) t8402 q3257 (by decide +kernel) (by decide +kernel)
lemma q8403 : Good s t8403 := Bundle.recover ready fiveMask_ok wiredM81R28S3 10 (by decide) t8403 q3258 (by decide +kernel) (by decide +kernel)
lemma q8404 : Good s t8404 := Bundle.recover ready fiveMask_ok wiredM81R28S3 15 (by decide) t8404 q3259 (by decide +kernel) (by decide +kernel)
lemma q8405 : Good s t8405 := Bundle.recover ready fiveMask_ok wiredM81R28S3 20 (by decide) t8405 q4775 (by decide +kernel) (by decide +kernel)
lemma q8406 : Good s t8406 := Bundle.recover ready fiveMask_ok wiredM81R28S3 25 (by decide) t8406 q4776 (by decide +kernel) (by decide +kernel)
lemma q8407 : Good s t8407 := Bundle.recover ready fiveMask_ok wiredM81R28S3 30 (by decide) t8407 q3260 (by decide +kernel) (by decide +kernel)
lemma q8408 : Good s t8408 := Bundle.recover ready fiveMask_ok wiredM81R28S3 35 (by decide) t8408 q4777 (by decide +kernel) (by decide +kernel)
lemma q8409 : Good s t8409 := Bundle.recover ready fiveMask_ok wiredM81R28S3 40 (by decide) t8409 q4778 (by decide +kernel) (by decide +kernel)
lemma q8410 : Good s t8410 := Bundle.recover ready fiveMask_ok wiredM81R28S3 45 (by decide) t8410 q4779 (by decide +kernel) (by decide +kernel)
lemma q8411 : Good s t8411 := shift hs t8411 70369818968066 0x7470074e500030013470057d7000e0011b500583a00190016d900585e001300558a0031a5001a005017003202001a0055710032040015005488003333001a0054d50032ea000100597d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8412 : Good s t8412 := shift hs t8412 70369818968097 0x5970074e50003000f300057d7000e0011d700583a00190011b500585e00130050f50031a5001a004f87003202001a00501700320400150054ba003333001a0054880032ea00010054d50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8413 : Good s t8413 := shift hs t8413 70369818968128 0x6c30074e500030011b90057d7000e00153c00583a00190011d700585e00130054890031a5001a005466003202001a004f8700320400150058d2003333001a0054ba0032ea00010054880033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8414 : Good s t8414 := shift hs t8414 70369818968096 0x20c0074e500080005450057d7000500055a0057fa001c0006c300583a000900059700585e0012000f0600323f0015001170003192000a0012a0003290000f000ed20031f400180011b9003202000d000f30003204001a0011a20032a9000700115f00321e0005000f50003248000200153c00333300160011d70032ea000d0011b50033b6000d0054f90016ab00180054890012d800170050f500130d000f0054660017b80009004f870013d100130050170017f600130054180017f4001b004fe80013bb001300506400182600140058d200235e00050054ba001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8415 : Good s t8415 := shift hs t8415 70369818968096 0x66400587b00100005450057d7000a00055a0057fa00180006c300583a001700059700585e000a000c0000349f0007000f0600323f001200154a0031ac001d0011830031a8000300117000319200120014740031cd00090011bb0031ba001200117f0031a600180011440031a5000d00162f0031db001900130e0031f900020012a0003290001e000ed20031f4000f0011b90032020016000f3000320400100011a20032a9000300115f00321e000d000f50003248001800153c00333300080011d70032ea000d0011b50033b6001d0054f90016ab000600546700127c00030050af0012fc00060054890012d800120050f500130d0017005919001a5b00090055900015e2001b005567001a890002004f870013d100020050170017f6000b0054180017f40001004fe80013bb0003005064001826000b0058d200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8416 : Good s t8416 := shift hs t8416 70369818969089 0x61f0074e5000300105e0057d7000e000f5000583a001900136b00585e00130055d20031a5001a004b3c003202001a0051640032040015004fe8003333001a0050640032ea00010055a40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8417 : Good s t8417 := shift hs t8417 70369818969120 0x55a0074e50003000ed20057d7000e00115f00583a0019000f5000585e00130054320031a5001a004f75003202001a004b3c0032040015005418003333001a004fe80032ea00010050640033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8418 : Good s t8418 := shift hs t8418 70369818969088 0x26c0074e500080005f10057d700050007350057fa001c00055a00583a000900061f00585e0012000dd900323f00150015cf003192000a001591003290000f00159e0031f40018000ed2003202000d00105e003204001a0019870032a900070011a200321e00050013a3003248000200115f0033330016000f500032ea000d00136b0033b6000d00553b0016ab00180054320012d800170055d200130d000f004f750017b80009004b3c0013d100130051640017f600130054ef0017f4001b0050d10013bb00130055e0001826001400541800235e0005004fe8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8419 : Good s t8419 := shift hs t8419 70369818969088 0x78a00587b00100005f10057d7000a0007350057fa001800055a00583a001700061f00585e000a000ba200349f0007000dd900323f00120015f90031ac001d0012b60031a800030015cf00319200120011700031cd00090012f20031ba001200133c0031a600180018ae0031a5000d0011440031db00190013230031f90002001591003290001e00159e0031f4000f000ed2003202001600105e00320400100019870032a900030011a200321e000d0013a3003248001800115f0033330008000f500032ea000d00136b0033b6001d00553b0016ab0006004fdb00127c00030051530012fc00060054320012d800120055d200130d0017005489001a5b00090050f50015e2001b00558a001a890002004b3c0013d100020051640017f6000b0054ef0017f400010050d10013bb00030055e0001826000b00541800235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8420 : Good s t8420 := shift hs t8420 70369818970112 0x7350074e5000300159e0057d7000e0011a200583a00190013a300585e0013005d960031a5001a005357003202001a00554300320400150054ef003333001a0050d10032ea00010055e00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8421 : Good s t8421 := shift hs t8421 70369818969088 0x26c0074e5000200072d0057e4001c0005f10057d700040007350057fa001b00055a00583a001600061f00585e000d000ba200349f0015000dd900323f000a0015f90031ac000a0015cf003192001500133c0031a600180011440031db00050013230031f90002001591003290001300159e0031f40009000ed2003202001800105e00320400110019870032a900140011a200321e00020013a3003248000c00115f0033330006000f500032ea000b00136b0033b6000b00553b0016ab0007005d960016fc0018005489001a5b001b0050f50015e2001300558a001a89001400535700139a00180055430013970011004f750017b8000e004b3c0013d1000b0051640017f6000b0054ef0017f4001c0050d10013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8422 : Good s t8422 := Bundle.recover ready fiveMask_ok wiredM81R18S0 5 (by decide) t8422 q5753 (by decide +kernel) (by decide +kernel)
lemma q8423 : Good s t8423 := Bundle.recover ready fiveMask_ok wiredM81R28S3 50 (by decide) t8423 q3273 (by decide +kernel) (by decide +kernel)
lemma q8424 : Good s t8424 := Bundle.recover ready fiveMask_ok wiredM81R28S3 55 (by decide) t8424 q4780 (by decide +kernel) (by decide +kernel)
noncomputable def cells156 : List ℕ := [rawCell9984, rawCell9985, rawCell9986, rawCell9987, rawCell9988, rawCell9989, rawCell9990, rawCell9991, rawCell9992, rawCell9993, rawCell9994, rawCell9995, rawCell9996, rawCell9997, rawCell9998, rawCell9999, rawCell10000, rawCell10001, rawCell10002, rawCell10003, rawCell10004, rawCell10005, rawCell10006, rawCell10007, rawCell10008, rawCell10009, rawCell10010, rawCell10011, rawCell10012, rawCell10013, rawCell10014, rawCell10015, rawCell10016, rawCell10017, rawCell10018, rawCell10019, rawCell10020, rawCell10021, rawCell10022, rawCell10023, rawCell10024, rawCell10025, rawCell10026, rawCell10027, rawCell10028, rawCell10029, rawCell10030, rawCell10031, rawCell10032, rawCell10033, rawCell10034, rawCell10035, rawCell10036, rawCell10037, rawCell10038, rawCell10039, rawCell10040, rawCell10041, rawCell10042, rawCell10043, rawCell10044, rawCell10045, rawCell10046, rawCell10047]
noncomputable def group156 : Short.Bucket s stream stride := ⟨cells156,by decide +kernel,directPush (x:=rawCell9984) (by decide +kernel) q8361 (directPush (x:=rawCell9985) (by decide +kernel) q8362 (directPush (x:=rawCell9986) (by decide +kernel) q8363 (directPush (x:=rawCell9987) (by decide +kernel) q8364 (directPush (x:=rawCell9988) (by decide +kernel) q8365 (directPush (x:=rawCell9989) (by decide +kernel) q8366 (directPush (x:=rawCell9990) (by decide +kernel) q8367 (directPush (x:=rawCell9991) (by decide +kernel) q8368 (directPush (x:=rawCell9992) (by decide +kernel) q8369 (directPush (x:=rawCell9993) (by decide +kernel) q8370 (directPush (x:=rawCell9994) (by decide +kernel) q8371 (directPush (x:=rawCell9995) (by decide +kernel) q8372 (directPush (x:=rawCell9996) (by decide +kernel) q8373 (directPush (x:=rawCell9997) (by decide +kernel) q8374 (directPush (x:=rawCell9998) (by decide +kernel) q8375 (directPush (x:=rawCell9999) (by decide +kernel) q8376 (directPush (x:=rawCell10000) (by decide +kernel) q8377 (directPush (x:=rawCell10001) (by decide +kernel) q8378 (directPush (x:=rawCell10002) (by decide +kernel) q8379 (directPush (x:=rawCell10003) (by decide +kernel) q8380 (directPush (x:=rawCell10004) (by decide +kernel) q8381 (directPush (x:=rawCell10005) (by decide +kernel) q8382 (directPush (x:=rawCell10006) (by decide +kernel) q8383 (directPush (x:=rawCell10007) (by decide +kernel) q8384 (directPush (x:=rawCell10008) (by decide +kernel) q8385 (directPush (x:=rawCell10009) (by decide +kernel) q8386 (directPush (x:=rawCell10010) (by decide +kernel) q8387 (directPush (x:=rawCell10011) (by decide +kernel) q8388 (directPush (x:=rawCell10012) (by decide +kernel) q8389 (directPush (x:=rawCell10013) (by decide +kernel) q8390 (directPush (x:=rawCell10014) (by decide +kernel) q8391 (directPush (x:=rawCell10015) (by decide +kernel) q8392 (directPush (x:=rawCell10016) (by decide +kernel) q8393 (directPush (x:=rawCell10017) (by decide +kernel) q8394 (directPush (x:=rawCell10018) (by decide +kernel) q8395 (directPush (x:=rawCell10019) (by decide +kernel) q8396 (directPush (x:=rawCell10020) (by decide +kernel) q8397 (directPush (x:=rawCell10021) (by decide +kernel) q8398 (directPush (x:=rawCell10022) (by decide +kernel) q8399 (directPush (x:=rawCell10023) (by decide +kernel) q8400 (directPush (x:=rawCell10024) (by decide +kernel) q8401 (directPush (x:=rawCell10025) (by decide +kernel) q8402 (directPush (x:=rawCell10026) (by decide +kernel) q8403 (directPush (x:=rawCell10027) (by decide +kernel) q8404 (directPush (x:=rawCell10028) (by decide +kernel) q8405 (directPush (x:=rawCell10029) (by decide +kernel) q8406 (directPush (x:=rawCell10030) (by decide +kernel) q8407 (directPush (x:=rawCell10031) (by decide +kernel) q8408 (directPush (x:=rawCell10032) (by decide +kernel) q8409 (directPush (x:=rawCell10033) (by decide +kernel) q8410 (directPush (x:=rawCell10034) (by decide +kernel) q8411 (directPush (x:=rawCell10035) (by decide +kernel) q8412 (directPush (x:=rawCell10036) (by decide +kernel) q8413 (directPush (x:=rawCell10037) (by decide +kernel) q8414 (directPush (x:=rawCell10038) (by decide +kernel) q8415 (directPush (x:=rawCell10039) (by decide +kernel) q8416 (directPush (x:=rawCell10040) (by decide +kernel) q8417 (directPush (x:=rawCell10041) (by decide +kernel) q8418 (directPush (x:=rawCell10042) (by decide +kernel) q8419 (directPush (x:=rawCell10043) (by decide +kernel) q8420 (directPush (x:=rawCell10044) (by decide +kernel) q8421 (directPush (x:=rawCell10045) (by decide +kernel) q8422 (directPush (x:=rawCell10046) (by decide +kernel) q8423 (directPush (x:=rawCell10047) (by decide +kernel) q8424 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8425 : Good s t8425 := Quick.move hs ready readyGate28 t8425 q4781 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8426 : Good s t8426 := shift hs t8426 70369819000833 0x5f80074e5000300134c0057d7000e000f3000583a001900134700585e00130051530031a5001a00505d003202001a0055760032040015004f87003333001a0050170032ea00010055710033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8427 : Good s t8427 := shift hs t8427 70369819000864 0x5450074e500030012a00057d7000e0011b900583a0019000f3000585e0013004fdb0031a5001a0054e2003202001a00505d0032040015005466003333001a004f870032ea00010050170033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8428 : Good s t8428 := shift hs t8428 70369819000832 0x25d0074e5000800072c0057d700050005f10057fa001c00054500583a00090005f800585e0012000d1e00323f00150012b6003192000a0019af003290000f0015910031f400180012a0003202000d00134c003204001a00159e0032a90007000ed200321e000500105e00324800020011b90033330016000f300032ea000d0013470033b6000d0058d40016ab0018004fdb0012d8001700515300130d000f0054e20017b8000900505d0013d100130055760017f60013004f750017f4001b004b3c0013bb0013005164001826001400546600235e0005004f87001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8429 : Good s t8429 := shift hs t8429 70369819000832 0x76300587b001000072c0057d7000a0005f10057fa001800054500583a00170005f800585e000a000b7700349f0007000d1e00323f001200162a0031ac001d0016400031a800030012b600319200120011830031cd00090013000031ba00120016830031a6001800133c0031a5000d00117f0031db00190013540031f900020019af003290001e0015910031f4000f0012a0003202001600134c003204001000159e0032a90003000ed200321e000d00105e00324800180011b90033330008000f300032ea000d0013470033b6001d0058d40016ab000600550a00127c000300558b0012fc0006004fdb0012d8001200515300130d0017005467001a5b00090050af0015e2001b005591001a89000200505d0013d100020055760017f6000b004f750017f40001004b3c0013bb0003005164001826000b00546600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8430 : Good s t8430 := shift hs t8430 70369819001856 0x5f10074e500030015910057d7000e000ed200583a001900105e00585e00130059070031a5001a0053af003202001a00554e0032040015004f75003333001a004b3c0032ea00010051640033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8431 : Good s t8431 := shift hs t8431 70369819000832 0x25d0074e500020007090057e4001c00072c0057d700040005f10057fa001b00054500583a00160005f800585e000d000b7700349f0015000d1e00323f000a00162a0031ac000a0012b600319200150016830031a6001800117f0031db00050013540031f900020019af00329000130015910031f400090012a0003202001800134c003204001100159e0032a90014000ed200321e000200105e003248000c0011b90033330006000f300032ea000b0013470033b6000b0058d40016ab00070059070016fc0018005467001a5b001b0050af0015e20013005591001a8900140053af00139a001800554e00139700110054e20017b8000e00505d0013d1000b0055760017f6000b004f750017f4001c004b3c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
