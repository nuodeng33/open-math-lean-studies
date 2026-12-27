module
public import FirstSliceBulk019M00084
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell10487 : ℕ := by
  run_tac
    let w := short (thin 40 0x3e50206b00293d40c22c8173750144f929c482590784bd1099464d52c8776548934b209a9702472b43ce5c84e4a227197c53d2bc3fe5b0504b05be9468a92b49965c10a4a811095a23b2f5eb9a33aa34349a68c24304a2adab84fc097c86b70c8d0a099a1443b4b8a080292300c8ee05aa4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8864 : ℕ := Short.expand stream stride rawCell10487
noncomputable def rawCell10488 : ℕ := by
  run_tac
    let w := short (thin 10 0x147401961cae2659726fd2cd7720d06ac1a5ac82a9230688ee00b0b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8865 : ℕ := Short.expand stream stride rawCell10488
noncomputable def rawCell10489 : ℕ := by
  run_tac
    let w := short (thin 10 0x13d40194f4ae4549724cb2cd1ea0d24741a0d582b1410692460091dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8866 : ℕ := Short.expand stream stride rawCell10489
noncomputable def rawCell10490 : ℕ := by
  run_tac
    let w := short (thin 28 0x1e8010b3c015b980e27a80951d02499f2d4890a53cbcaf75d97053d2b4b0e5d526ca75be94ab6f2891525b132cad37e95ab270611ea0baee40f48e8121ab04d6b20988a0bb88082747b05228202a48c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8867 : ℕ := Short.expand stream stride rawCell10490
noncomputable def rawCell10491 : ℕ := by
  run_tac
    let w := short (thin 40 0x61c020b3c029b980c27a81751d0146a929d33e591824bda039464485489aa54a45cb229f9709d12b448e5c8d8ca279797cebb2bca7a5b161cb0a4d946b7d2b56de5c22a4a826595a6fd2f564e03557b431d080c8f50497720b890c098ab6b6447008356012d640b11414310100e8f605c50401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8868 : ℕ := Short.expand stream stride rawCell10491
noncomputable def rawCell10492 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b9801baecae5be972b6f2cc5545d482c1a8f882a2282ea20200d1ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8869 : ℕ := Short.expand stream stride rawCell10492
noncomputable def rawCell10493 : ℕ := by
  run_tac
    let w := short (thin 35 0x3d000936c0e2cf0046e60369ea059474069aa4b54cf9546092a8890aa94fcb812394a363289e5e59baeca929e9705872c69365a2df4a25b79588a9298996559bf4ab59380e2aa2e04860dc55b5322382920b0623e208a4740e0d5816b5902c4505e440401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8870 : ℕ := Short.expand stream stride rawCell10493
noncomputable def rawCell10494 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 7982)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8871 : ℕ := Short.expand stream stride rawCell10494
noncomputable def rawCell10495 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8872 : ℕ := Short.expand stream stride rawCell10495
noncomputable def rawCell10496 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8873 : ℕ := Short.expand stream stride rawCell10496
noncomputable def rawCell10497 : ℕ := by
  run_tac
    let w := short (thin 10 0x147c019a84ae1159726b52ce51dad0b1c1a60982a21706867e00b00c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8874 : ℕ := Short.expand stream stride rawCell10497
noncomputable def rawCell10498 : ℕ := by
  run_tac
    let w := short (thin 10 0xe0001882cae11897222b2cd269ad095c1a16382a23f06842e008cfc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8875 : ℕ := Short.expand stream stride rawCell10498
noncomputable def rawCell10499 : ℕ := by
  run_tac
    let w := short (thin 10 0x117c019114ae1ef9722312cdd51ad279c1a12b82aa3706847e00885c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8876 : ℕ := Short.expand stream stride rawCell10499
noncomputable def rawCell10500 : ℕ := by
  run_tac
    let w := short (thin 28 0xe101090a014d600e22f8093800241ef2d4426552764af2719704452b44165d14f4a70ff94a1412887be5b08c4ad11595a2bd061d51aba4d34f4f381225704c58e0987fc1b8266a710ed5146e0288fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8877 : ℕ := Short.expand stream stride rawCell10500
noncomputable def rawCell10501 : ℕ := by
  run_tac
    let w := short (thin 40 0x3c102090a028d600c22f8173800143f529c3de5905b4bd2009462132c8786548804b213f9701352b43f25c84eca24ec97c4e32bc88a5b082cb029e9461ff2b42825c0f7ca811895a22b2f457a03086c0386668cea8d49269ab8484097da6b703ad084ae010b1c0b0ff80304cd0e21da5a8dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8878 : ℕ := Short.expand stream stride rawCell10501
noncomputable def rawCell10502 : ℕ := by
  run_tac
    let w := short (thin 10 0xff80196bcae0a09723932cc7420d01041a5ea82b04cd6a21da092dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8879 : ℕ := Short.expand stream stride rawCell10502
noncomputable def rawCell10503 : ℕ := by
  run_tac
    let w := short (thin 10 0xd6001938cae0ff9721412ceabdad20441a02082a1ff06a099a0c43b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8880 : ℕ := Short.expand stream stride rawCell10503
noncomputable def rawCell10504 : ℕ := by
  run_tac
    let w := short (thin 28 0x155010b460156780e1ac0093fe0241652d680e553bf4af7979704e32b4b5e5d3aeca729e94a5872883fe5b0504ad1c995ab75062abdab8e840f40881204104d7aa09a4741b0d5826b590503fe02c13341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8881 : ℕ := Short.expand stream stride rawCell10504
noncomputable def rawCell10505 : ℕ := by
  run_tac
    let w := short (thin 40 0x539020b460296780c1ac0173fe01427b29c2ca590d44bda099474072c842654913cb229297053f2b426a5c8754a277e97cf2f2bc9c65b16bcb075d94653d2b4b0e5c07fca80a095a3932f56ea0303040321280d55ed487420bbaa34949a6b728ed08082012f540b48e8021ab00d6b20587fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8882 : ℕ := Short.expand stream stride rawCell10505
noncomputable def rawCell10506 : ℕ := by
  run_tac
    let w := short (thin 10 0x167801bcbcae29e9725872cdfae0d46241a88182a91d06835600ad6401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8883 : ℕ := Short.expand stream stride rawCell10506
noncomputable def rawCell10507 : ℕ := by
  run_tac
    let w := short (thin 35 0x2aa008ee00e2d180459e0366b0058ff80689ecb50b29543512aa80e5a9494b809a94a1d5289dfa59bcbca92719705af2c5d765a14f4a22c39581ff298282558e4cab5ba80efd7061d51ada4d3539476a918906220608a0440e020816bd502d23a0e06ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8884 : ℕ := Short.expand stream stride rawCell10507
noncomputable def rawCell10508 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7982)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8885 : ℕ := Short.expand stream stride rawCell10508
noncomputable def rawCell10509 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8886 : ℕ := Short.expand stream stride rawCell10509
noncomputable def rawCell10510 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7785)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8887 : ℕ := Short.expand stream stride rawCell10510
noncomputable def rawCell10511 : ℕ := by
  run_tac
    let w := short (thin 10 0x145001a91cae1059726a12cc84a0d24841a9fa82a25706858e00b04c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8888 : ℕ := Short.expand stream stride rawCell10511
noncomputable def rawCell10512 : ℕ := by
  run_tac
    let w := short (thin 10 0x121401a764ae22297220b2cc1820d43ac1a49082a9e70684ae008b1c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8889 : ℕ := Short.expand stream stride rawCell10512
noncomputable def rawCell10513 : ℕ := by
  run_tac
    let w := short (thin 28 0x1da010dde01568c0e24280951402421d2d6826555134af77e9709d92b548e5d3cbca727194a5af28888a5b082cad35095b3a10601820b90940f87581292104e7ea09a0441b020826bd50513ce02895c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8890 : ℕ := Short.expand stream stride rawCell10513
noncomputable def rawCell10514 : ℕ := by
  run_tac
    let w := short (thin 40 0x639020dde02968c0c2428175140144a329c43a591db4bd20d2874132c8802549ddcb250e9705252b44fe5c8cb4a2a2697cefd2bd3b25b291cb07979464e32b4b5e5c1114a810595a6a12f6742032d240357980c0c104884a0b886c098666b63c9009242014fd40b40880204100d7aa05a79c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8891 : ℕ := Short.expand stream stride rawCell10514
noncomputable def rawCell10515 : ℕ := by
  run_tac
    let w := short (thin 10 0x168c01bbf4ae2719725af2cdfce0d42f41a87b82a81106808200af5401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8892 : ℕ := Short.expand stream stride rawCell10515
noncomputable def rawCell10516 : ℕ := by
  run_tac
    let w := short (thin 35 0x3b40093ec0e3778045a303690a05945006928cb510e95476d2aa8265aa874b813f94a32d28a89a59bbf4a94ec970a472c5e5e5a138ca22d7958445298416559a84ab9d080efe70604360dc333531e48290bd0621ee08c3ac0e4908173f502d0220e010401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8893 : ℕ := Short.expand stream stride rawCell10516
noncomputable def rawCell10517 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 7990)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8894 : ℕ := Short.expand stream stride rawCell10517
noncomputable def rawCell10518 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8895 : ℕ := Short.expand stream stride rawCell10518
noncomputable def rawCell10519 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7786)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8896 : ℕ := Short.expand stream stride rawCell10519
noncomputable def rawCell10520 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bbc01d134ae4ec972a472ce05e0d0ce0ba0fc16b0eb06924200cfd401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8897 : ℕ := Short.expand stream stride rawCell10520
noncomputable def rawCell10521 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5785)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8898 : ℕ := Short.expand stream stride rawCell10521
noncomputable def rawCell10522 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5786)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8899 : ℕ := Short.expand stream stride rawCell10522
noncomputable def rawCell10523 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5787)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8900 : ℕ := Short.expand stream stride rawCell10523
noncomputable def rawCell10524 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7787)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8901 : ℕ := Short.expand stream stride rawCell10524
noncomputable def rawCell10525 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5854)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8902 : ℕ := Short.expand stream stride rawCell10525
noncomputable def rawCell10526 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7788)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8903 : ℕ := Short.expand stream stride rawCell10526
noncomputable def rawCell10527 : ℕ := by
  run_tac
    let w := short (thin 10 0x1428018d94ae11497266b2cc6be0d40eb5a22782a1b90684ba00ae4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8904 : ℕ := Short.expand stream stride rawCell10527
noncomputable def rawCell10528 : ℕ := by
  run_tac
    let w := short (thin 10 0xdbc0184ecae1079722292ce17dad3ed35a81d6aa1bb06837200897401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8905 : ℕ := Short.expand stream stride rawCell10528
noncomputable def rawCell10529 : ℕ := by
  run_tac
    let w := short (thin 10 0x11300187e4ae1f197220f2cc30a0d04841a7da6aa9af0683760086e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8906 : ℕ := Short.expand stream stride rawCell10529
noncomputable def rawCell10530 : ℕ := by
  run_tac
    let w := short (thin 28 0xdd010632014d480e22600936f0241672d43c25509fcaf09a9701f92b42765d091ca70f394a1392887c65b083cad11495a31d06030a0bc2fb4f090812fb4d4e075a984fc1b7c86a70c8d5135e0286ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8907 : ℕ := Short.expand stream stride rawCell10530
noncomputable def rawCell10531 : ℕ := by
  run_tac
    let w := short (thin 40 0x3dd020632028d480c22601736f01431129c2ce5912f4bd0b69461e12c8542548604b20e19702052b4a3e5c8a7ca213f97c1352bc3f25b04ecb01239461e72b42725c0f8ca810795a2292f463a03074c0388e68c18504a17dabaa740917483630b009f69a140eb4b09f802f90d0e191a5a6bc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8908 : ℕ := Short.expand stream stride rawCell10531
noncomputable def rawCell10532 : ℕ := by
  run_tac
    let w := short (thin 10 0xfdc018754ae09c9723292cc9960d24d35a9476aaf90d6a191a08fd401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8909 : ℕ := Short.expand stream stride rawCell10532
noncomputable def rawCell10533 : ℕ := by
  run_tac
    let w := short (thin 10 0xd480184d4ae0f39721392cc3c60d3aa35a49a6aa13f069f21a0c32341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8910 : ℕ := Short.expand stream stride rawCell10533
noncomputable def rawCell10534 : ℕ := by
  run_tac
    let w := short (thin 28 0xfb01077001536c0e1a90093f702413d2d4c12551494af29f9701352b43aa5d2744a712394a3632883ce5b04e4ad19495a34b0603c60b932c0f754692934d4e51da9890c1b8ab6a644705027e02be4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8911 : ℕ := Short.expand stream stride rawCell10534
noncomputable def rawCell10535 : ℕ := by
  run_tac
    let w := short (thin 40 0x4be02077002936c0c1a90173f701423f29c27a59134cbd1a89466092c83c2548cdcb21999708812b440a5c8e04a229297c53f2bc26a5b0754b04e89462472b46c65c079ca809c95a3292f4696033d734391b68c1e30489960b86140985f6b635f009269a14a3b4b121803156d0c88e0584fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8912 : ℕ := Short.expand stream stride rawCell10535
noncomputable def rawCell10536 : ℕ := by
  run_tac
    let w := short (thin 10 0x136c0194fcae1239723632cc3a85d557b5a1d082a24306a2ada0911c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8913 : ℕ := Short.expand stream stride rawCell10536
noncomputable def rawCell10537 : ℕ := by
  run_tac
    let w := short (thin 35 0x1f60093100e1dc0044db0366a4058fdc0688fcb509e9544d32a8c125a8cccb810294a381288a4a5994fca909a9701d52c53a25a091ca21b19581e7298272558ca4ab1a580e1d42e030a0dc2fb531af82955ed6074208baa34e49a69728ed2c4860e455b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8914 : ℕ := Short.expand stream stride rawCell10537
noncomputable def rawCell10538 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7982)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8915 : ℕ := Short.expand stream stride rawCell10538
noncomputable def rawCell10539 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5799)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8916 : ℕ := Short.expand stream stride rawCell10539
noncomputable def rawCell10540 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7789)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8917 : ℕ := Short.expand stream stride rawCell10540
noncomputable def rawCell10541 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7790)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8918 : ℕ := Short.expand stream stride rawCell10541
noncomputable def rawCell10542 : ℕ := by
  run_tac
    let w := short (thin 10 0xef8018cb4ae09d9723652ce46dad43335a1e482afb4d6a075a0913c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8919 : ℕ := Short.expand stream stride rawCell10542
noncomputable def rawCell10543 : ℕ := by
  run_tac
    let w := short (thin 10 0xc640189fcae0fc97213b2cdeb9ad086c1a8666aa121069f69a0c0eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8920 : ℕ := Short.expand stream stride rawCell10543
noncomputable def rawCell10544 : ℕ := by
  run_tac
    let w := short (thin 28 0xf10109f6014ee00e18c8093be02410d2d46a2552874af29297027f2b465a5d14fca709a94a1d52883f25b04ecad1b295aa95061eb9abc8db4f10d8130ccd4c79209baa35b49a6a728ed5024202bed341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8921 : ℕ := Short.expand stream stride rawCell10544
noncomputable def rawCell10545 : ℕ := by
  run_tac
    let w := short (thin 40 0x4e30209f6028ee00c18c8173be01418b29c21a5917dcbd3b69463512c82da54892cb23079703332b43865c8bcca250e97c5252bc4fe5b0cb4b029f9461352b43aa5c07e4a809d95a3652f552a030af4031f780cf5cd4a46dab874c0988e6b634f00a199a10f240b754682934d0e51da5848401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8922 : ℕ := Short.expand stream stride rawCell10545
noncomputable def rawCell10546 : ℕ := by
  run_tac
    let w := short (thin 10 0xee0019494ae09a9721d52cd64e0d03041a21282aea8d69269a0ca3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8923 : ℕ := Short.expand stream stride rawCell10546
noncomputable def rawCell10547 : ℕ := by
  run_tac
    let w := short (thin 35 0x1e20093740e27d8043b8036632058ef806862cb50869545f72a86a25a983cb80e194a2f328943a599494a913f97032d2c4a7e5a04d4a20ea9581f9298276558d94ab54a80eb270603a60dc473531a78280c106084a08886c0e8666963c902dd51ae24d341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8924 : ℕ := Short.expand stream stride rawCell10547
noncomputable def rawCell10548 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 7990)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8925 : ℕ := Short.expand stream stride rawCell10548
noncomputable def rawCell10549 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5807)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8926 : ℕ := Short.expand stream stride rawCell10549
noncomputable def rawCell10550 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7791)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8927 : ℕ := Short.expand stream stride rawCell10550
noncomputable def rawCell10551 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7792)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8928 : ℕ := Short.expand stream stride rawCell10551
noncomputable def rawCell10552 : ℕ := by
  run_tac
    let w := short (thin 10 0x13ec01a874ae13f97232d2cd6ea0d2d241a57982a21b06a199a08f2401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8929 : ℕ := Short.expand stream stride rawCell10552
noncomputable def rawCell10553 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5809)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8930 : ℕ := Short.expand stream stride rawCell10553
noncomputable def rawCell10554 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5810)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8931 : ℕ := Short.expand stream stride rawCell10554
noncomputable def rawCell10555 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5811)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8932 : ℕ := Short.expand stream stride rawCell10555
noncomputable def rawCell10556 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5812)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8933 : ℕ := Short.expand stream stride rawCell10556
noncomputable def rawCell10557 : ℕ := by
  run_tac
    let w := short (thin 10 0x1438018bccae14f9726032ccb020d44735a1a782a2e906861600ae3c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8934 : ℕ := Short.expand stream stride rawCell10557
noncomputable def rawCell10558 : ℕ := by
  run_tac
    let w := short (thin 10 0x11f001870cae28f97229f2cc6460d074c1a88e6aaa9d0685d2008c2c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8935 : ℕ := Short.expand stream stride rawCell10558
noncomputable def rawCell10559 : ℕ := by
  run_tac
    let w := short (thin 28 0x1910109ba0153100e23e00950e02426b2d49a655183caf1999701c32b45e65d2204a710294a381288a3e5b0a7cad30195ad0d0606460b96040f0e981311cd4c69e0986141b85f6a635f05153a028ba401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8936 : ℕ := Short.expand stream stride rawCell10559
noncomputable def rawCell10560 : ℕ := by
  run_tac
    let w := short (thin 40 0x65b0209ba0293100c23e01750e014a3d29c4d65902895d2fb9464d32c897a549fb4b22f59708b32b562e5cb07ca230797c3332bc3865b0bccb04409462052b47025c147ca814f95a6032f5a1a030c74031dc80c323048b020bb4cc09321836c5b00a239a10d3c0b0c28030bed0c6be05aa7401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8937 : ℕ := Short.expand stream stride rawCell10560
noncomputable def rawCell10561 : ℕ := by
  run_tac
    let w := short (thin 10 0x1310018cccae1029723812cc0d85d3d735a91b6aa18506a17da08d7c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8938 : ℕ := Short.expand stream stride rawCell10561
noncomputable def rawCell10562 : ℕ := by
  run_tac
    let w := short (thin 35 0x322009d340e26e8044c40368f805943806a8f4b51359540a25289a65a97acb858b94ac1f288c1e598ccca90e19702f32c51025a0814a21c095851f29853e55980cab68680e06c2e1a660d990c1362d828f5cd6246da8874c0e88e69634f02c30a0e42fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8939 : ℕ := Short.expand stream stride rawCell10562
noncomputable def rawCell10563 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8940 : ℕ := Short.expand stream stride rawCell10563
noncomputable def rawCell10564 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5820)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8941 : ℕ := Short.expand stream stride rawCell10564
noncomputable def rawCell10565 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5821)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8942 : ℕ := Short.expand stream stride rawCell10565
noncomputable def rawCell10566 : ℕ := by
  run_tac
    let w := short (thin 10 0x137401983cae0e19722f32cc6960d0af41a1f782a1d306a239a08d3c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8943 : ℕ := Short.expand stream stride rawCell10566
noncomputable def rawCell10567 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5823)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8944 : ℕ := Short.expand stream stride rawCell10567
noncomputable def rawCell10568 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8945 : ℕ := Short.expand stream stride rawCell10568
noncomputable def rawCell10569 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5825)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8946 : ℕ := Short.expand stream stride rawCell10569
noncomputable def rawCell10570 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5826)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8947 : ℕ := Short.expand stream stride rawCell10570
noncomputable def rawCell10571 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5827)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8948 : ℕ := Short.expand stream stride rawCell10571
noncomputable def rawCell10572 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5828)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8949 : ℕ := Short.expand stream stride rawCell10572
noncomputable def rawCell10573 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d340197acae58b972c1f2ccac05d0c741a1dc82ad33068c8600b16c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8950 : ℕ := Short.expand stream stride rawCell10573
noncomputable def rawCell10574 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5830)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8951 : ℕ := Short.expand stream stride rawCell10574
noncomputable def rawCell10575 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5831)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8952 : ℕ := Short.expand stream stride rawCell10575
noncomputable def rawCell10576 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5832)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8953 : ℕ := Short.expand stream stride rawCell10576
noncomputable def rawCell10577 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5833)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8954 : ℕ := Short.expand stream stride rawCell10577
noncomputable def rawCell10578 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5834)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8955 : ℕ := Short.expand stream stride rawCell10578
noncomputable def rawCell10579 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5835)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8956 : ℕ := Short.expand stream stride rawCell10579
noncomputable def rawCell10580 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5836)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8957 : ℕ := Short.expand stream stride rawCell10580
noncomputable def rawCell10581 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5837)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8958 : ℕ := Short.expand stream stride rawCell10581
noncomputable def rawCell10582 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5838)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8959 : ℕ := Short.expand stream stride rawCell10582
noncomputable def rawCell10583 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 5856)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8960 : ℕ := Short.expand stream stride rawCell10583
noncomputable def rawCell10584 : ℕ := by
  run_tac
    let w := short (thin 10 0x17e4019774ae21a972b1d2cc4720d4a935a5e682a43906897200cedc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8961 : ℕ := Short.expand stream stride rawCell10584
noncomputable def rawCell10585 : ℕ := by
  run_tac
    let w := short (thin 10 0x100c018804ae2179724352cd735ad4b7b5a9526aa4a50688720092e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8962 : ℕ := Short.expand stream stride rawCell10585
noncomputable def rawCell10586 : ℕ := by
  run_tac
    let w := short (thin 10 0x1360018f0cae37097242f2ce38dad0f441a96f6aab7706894a0090e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8963 : ℕ := Short.expand stream stride rawCell10586
noncomputable def rawCell10587 : ℕ := by
  run_tac
    let w := short (thin 28 0x130010782014f940e26c0094030242f12d5f0a551004af1099703c32b44025d1354a71dd94a24d288dc25b10bcad21a95b09ed6238dabae6b4f1e88132ded4e549a994641b9736a7304d516ee02929401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8964 : ℕ := Short.expand stream stride rawCell10587
noncomputable def rawCell10588 : ℕ := by
  run_tac
    let w := short (thin 40 0x76a020782028f940c26c0174030146db29c5e2593ca4bd397946f852c9786549fe4b20b69701e12b45425c8604a220097c2132bc7865b0804b026a9463bb2b449a5c1b84a821795a4352f613da3433b434ef68d1c6d49735ab88bc0986c6b7098d0a5bda14a934b28c8032e6d0e609a5addc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8965 : ℕ := Short.expand stream stride rawCell10588
noncomputable def rawCell10589 : ℕ := by
  run_tac
    let w := short (thin 10 0x152401913cae12697268d2cc8a20d32435a26182b2e6d6a609a0ac3401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8966 : ℕ := Short.expand stream stride rawCell10589
noncomputable def rawCell10590 : ℕ := by
  run_tac
    let w := short (thin 10 0xf9401884cae1dd97224d2ce3f5ad49f35a6486aa51906a5cda0cc1341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8967 : ℕ := Short.expand stream stride rawCell10590
noncomputable def rawCell10591 : ℕ := by
  run_tac
    let w := short (thin 28 0x1bb010a720158700e1f28095490244f12d4f00a5504cafa039702132b489e5d11214726a94a9172887765b0934ad34695a17d0623f5ab91440f93e692c90d4c98609b9c41b3ad826bf3050a3202cb9b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8968 : ℕ := Short.expand stream stride rawCell10591
noncomputable def rawCell10592 : ℕ := by
  run_tac
    let w := short (thin 40 0x7ce020a720298700c1f2817549014a2329c9e259300cbd0d9286780549f0a548771521a89706092b43c25c8cdca2a0997d4072bc4265b113cb02242864d52b522e5c0eeca812695a68d2f42fa032c1b438a768d1fad488a20bc71b495cd6b6239009921a1130c0b73880275b00d7e605946401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8969 : ℕ := Short.expand stream stride rawCell10592
noncomputable def rawCell10593 : ℕ := by
  run_tac
    let w := short (thin 10 0x187001d01cae26a9729172ce2be0d261c1a4e182ae71068eb600afcc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8970 : ℕ := Short.expand stream stride rawCell10593
noncomputable def rawCell10594 : ℕ := by
  run_tac
    let w := short (thin 35 0x3760092f80e29c80461c0367ca05952406a88cb5278954c032a8f00aa8d44b80f094a33728a82659d01ca910997044f2c4890aa1354a248b9583bb29849a559a34ab0be80f15f06238dadae6b5311c82898706138608c9f34e6486964c302dce20e1d6c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8971 : ℕ := Short.expand stream stride rawCell10594
noncomputable def rawCell10595 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7982)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8972 : ℕ := Short.expand stream stride rawCell10595
noncomputable def rawCell10596 : ℕ := by
  run_tac
    let w := short (thin 10 0x1318019ddcae1009725dd2ce29dad49d35a60d82b2ded6a549a0af3401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8973 : ℕ := Short.expand stream stride rawCell10596
noncomputable def rawCell10597 : ℕ := by
  run_tac
    let w := short (thin 10 0xf04019004ae1e19722012cd60dad0f2c1a93a6aa3d106a5bda0ca9341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8974 : ℕ := Short.expand stream stride rawCell10597
noncomputable def rawCell10598 : ℕ := by
  run_tac
    let w := short (thin 28 0x1b3010c720154e40e1e08094c60241b12d4364a510694fa099704012b4eee5d501ca710994a44f2887865b0804ad2ee95aa7906160dabc53b4f1e5813274d4d83609c9f35b6486a64c30507a202cb7b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8975 : ℕ := Short.expand stream stride rawCell10598
noncomputable def rawCell10599 : ℕ := by
  run_tac
    let w := short (thin 40 0x7c3020c720294e40c1e08174c60143a729c36259538cbd4882861b2548e5e54b1dcb23b69703512b42da5c892ca220d2bd4132bc8025b1ddcb0a039462132b489e5c0f0ca810095a5dd2f54f20309340310680cb06d4a29dabc33b494ef6b60e900a4e9a1306c0b93e682c90d0c986058f4401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8976 : ℕ := Short.expand stream stride rawCell10599
noncomputable def rawCell10600 : ℕ := by
  run_tac
    let w := short (thin 10 0x14e401d04cae10997244f2cd2160d26ec1a4d482b27cd69921a0930c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8977 : ℕ := Short.expand stream stride rawCell10600
noncomputable def rawCell10601 : ℕ := by
  run_tac
    let w := short (thin 35 0x36600938c0e31c804539036782059318068e9cb50d89554e32a8364aa9db4b80b694a24b288834a9d04ca92009707772c680e5a084ca22279583c3298402559774ab53c80e90b06219dada77b530748289bb061352088f2c0e93a696c1b02e4f9ae324341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8978 : ℕ := Short.expand stream stride rawCell10601
noncomputable def rawCell10602 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 7990)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8979 : ℕ := Short.expand stream stride rawCell10602
noncomputable def rawCell10603 : ℕ := by
  run_tac
    let w := short (thin 10 0x18e40190694e2009727772cd29e0d499c1a8e882a3cb06a4e9a0b06c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8980 : ℕ := Short.expand stream stride rawCell10603
noncomputable def rawCell10604 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7820)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8981 : ℕ := Short.expand stream stride rawCell10604
noncomputable def rawCell10605 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8018)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8982 : ℕ := Short.expand stream stride rawCell10605
noncomputable def rawCell10606 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7822)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8983 : ℕ := Short.expand stream stride rawCell10606
noncomputable def rawCell10607 : ℕ := by
  run_tac
    let w := short (thin 10 0x137801892cae0c09724672cc48a0d277b5a07482b0d8d6a131a0a5ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8984 : ℕ := Short.expand stream stride rawCell10607
noncomputable def rawCell10608 : ℕ := by
  run_tac
    let w := short (thin 10 0xf740185b4ae1509721812ce1a1ad433b5a4ef6aa22f06a1b1a0c26341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8985 : ℕ := Short.expand stream stride rawCell10608
noncomputable def rawCell10609 : ℕ := by
  run_tac
    let w := short (thin 28 0x1b50109c60152f80e1ee8094de0244a12d5806551db4af1a897016d2b44965d1824a70f094a3372885425b0604ad23395aa310621a1ab89140f8676929ded4c1d209c71b5b5cd6a623905045e02c36341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8986 : ℕ := Short.expand stream stride rawCell10609
noncomputable def rawCell10610 : ℕ := by
  run_tac
    let w := short (thin 40 0x7e70209c60292f80c1ee8174de01492729c942591d115da71946c032c9e5254d484b22fb9704d32b497a5c9fb4a23b697c3512bc2da5b092cb03049461e12b466e5c0a84a80c095a4672f546203427b4307c80d0d0d4848a0ba624090f983696d0093bda103a40b8e3682b9ad0c4720588bc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8987 : ℕ := Short.expand stream stride rawCell10610
noncomputable def rawCell10611 : ℕ := by
  run_tac
    let w := short (thin 10 0x12f8018d44ae0f09723372cd7de0d2c1b5a8a76ab1c6d69735a088e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8988 : ℕ := Short.expand stream stride rawCell10611
noncomputable def rawCell10612 : ℕ := by
  run_tac
    let w := short (thin 10 0x138c019db4ae0b697224b2cc2fa0d09341a10682b0ced693bda083a401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8989 : ℕ := Short.expand stream stride rawCell10612
noncomputable def rawCell10613 : ℕ := by
  run_tac
    let w := short (thin 10 0x196c0197dcae25e9727ed2cd92e0d427b5a07c82a9890683e600a5b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8990 : ℕ := Short.expand stream stride rawCell10613
noncomputable def rawCell10614 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ef401b1dcae3fc9731a32cde8a0d26c41a91a82b24d06a5860091c0a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8991 : ℕ := Short.expand stream stride rawCell10614
noncomputable def rawCell10615 : ℕ := by
  run_tac
    let w := short (thin 10 0x1da8019cbcae5e19727f92cdc420d487c1a4d882a4222ea49a00cb0c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8992 : ℕ := Short.expand stream stride rawCell10615
noncomputable def rawCell10616 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f380186c94e7c29721dc54e8720d3a041a74982b49b069e7200d3cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8993 : ℕ := Short.expand stream stride rawCell10616
noncomputable def rawCell10617 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f0c01a4414e397972c772cdbce0d501c1aa2c82b21f06936200c8d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8994 : ℕ := Short.expand stream stride rawCell10617
noncomputable def rawCell10618 : ℕ := by
  run_tac
    let w := short (thin 10 0x1f9c01d38cae7949735212ce3160d2f7c1a5ee82b28906986e00c80401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8995 : ℕ := Short.expand stream stride rawCell10618
noncomputable def rawCell10619 : ℕ := by
  run_tac
    let w := short (thin 10 0x1314018c7cae18c9725ef2cea55ad3e3b5a45582a0f306811200bfcc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8996 : ℕ := Short.expand stream stride rawCell10619
noncomputable def rawCell10620 : ℕ := by
  run_tac
    let w := short (thin 10 0xf2c0186dcae1b79723192cd1f1ad3f735a7c76aa0e10681e600822401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8997 : ℕ := Short.expand stream stride rawCell10620
noncomputable def rawCell10621 : ℕ := by
  run_tac
    let w := short (thin 10 0x12b0018c14ae31197236f2cdcddad02fc1a7ee6aa7f90681c20083cc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8998 : ℕ := Short.expand stream stride rawCell10621
noncomputable def rawCell10622 : ℕ := by
  run_tac
    let w := short (thin 28 0x11a01076e0150240e2560093cb0242c12d4eea550dccaf0fa9703052b436e5d11bca71b894a209288c465b0dbcad18c95ae0ad61cddaba3e34f05f812fdcd4df1da984bc1b80e6a6ff8d50ff202838401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t8999 : ℕ := Short.expand stream stride rawCell10622
noncomputable def rawCell10623 : ℕ := by
  run_tac
    let w := short (thin 40 0x52202076e0290240c2560173cb01470929c582591d2cbd1549467752c898e548aacb20ab9701ad2b44d25c858ca21b997c1f52bc60a5b06dcb02379463712b44125c188ca81b795a3192f5c15a33613433c968ce6ed491f1abd643496cc6b6daad09fb9a13e3b4b09780301cd0dff1a59fe401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9000 : ℕ := Short.expand stream stride rawCell10623
noncomputable def rawCell10624 : ℕ := by
  run_tac
    let w := short (thin 10 0x10980187c4ae1049723792cc1460d28e35a06c82b01cd69ff1a0a0fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9001 : ℕ := Short.expand stream stride rawCell10624
noncomputable def rawCell10625 : ℕ := by
  run_tac
    let w := short (thin 10 0x10240187d4ae1b89722092cddfdad3ee35a51c6aa12f06a039a0bfe341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9002 : ℕ := Short.expand stream stride rawCell10625
noncomputable def rawCell10626 : ℕ := by
  run_tac
    let w := short (thin 28 0x17e0108c20155500e2048094260248bb2d649255430caf8109701f52b43e25d04194723794a4a72886e25b0824ad1bc95b41cd61dfdab828c0f7dc692a38d4c1b209ad5c1b2148268ad05025e02c07341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9003 : ℕ := Short.expand stream stride rawCell10626
noncomputable def rawCell10627 : ℕ := by
  run_tac
    let w := short (thin 40 0x5800208c20295500c204817426014d7f29d176590ea4bd6799472492c8eea54b13cb20d39703152b435a5c8794a286197d0212bc3ea5b07c4b008328646f2b494e5c0dc4a810495a3792f6839a3229b4374a68cefed481460bb9bb4947c6b752ad09471a103640b5ab80242900d15a0584bc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9004 : ℕ := Short.expand stream stride rawCell10627
noncomputable def rawCell10628 : ℕ := by
  run_tac
    let w := short (thin 10 0x155001c084ae2379724a72cdef60d226c1a48082ab5706885200a2b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9005 : ℕ := Short.expand stream stride rawCell10628
noncomputable def rawCell10629 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7982)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9006 : ℕ := Short.expand stream stride rawCell10629
noncomputable def rawCell10630 : ℕ := by
  run_tac
    let w := short (thin 10 0xefc018decae0db97231f2cdd29ad3e6b5a43482afdcd69f1da0a2ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9007 : ℕ := Short.expand stream stride rawCell10630
private noncomputable def wireM85R28S0 : ℕ × ℕ := ⟨(t6238 + ((t6239 + ((t6240 + ((t6241 + ((t4958 + ((t6242 + ((t4960 + ((t4961 + ((t4962 + ((t6243 + ((t5022 + ((t6244 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8872 + ((t8873 + ((t8886 + ((t8887 + ((t8895 + ((t8896 + ((t8898 + ((t8899 + ((t8900 + ((t8901 + ((t8902 + ((t8903 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM85R28S0 : Bundle.Follows s 35184372088832 wireM85R28S0.1 wireM85R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM85R28S1 : ℕ × ℕ := ⟨(t4974 + ((t6245 + ((t6246 + ((t4982 + ((t6247 + ((t6248 + ((t4984 + ((t4985 + ((t4986 + ((t4987 + ((t4994 + ((t4995 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8916 + ((t8917 + ((t8918 + ((t8926 + ((t8927 + ((t8928 + ((t8930 + ((t8931 + ((t8932 + ((t8933 + ((t8940 + ((t8941 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM85R28S1 : Bundle.Follows s 35184372088832 wireM85R28S1.1 wireM85R28S1.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM85R28S2 : ℕ × ℕ := ⟨(t4996 + ((t4998 + ((t4999 + ((t5000 + ((t5001 + ((t5002 + ((t5003 + ((t5005 + ((t5006 + ((t5007 + ((t5008 + ((t5009 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8942 + ((t8944 + ((t8945 + ((t8946 + ((t8947 + ((t8948 + ((t8949 + ((t8951 + ((t8952 + ((t8953 + ((t8954 + ((t8955 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM85R28S2 : Bundle.Follows s 35184372088832 wireM85R28S2.1 wireM85R28S2.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM85R28S3 : ℕ × ℕ := ⟨(t5010 + ((t5011 + ((t5012 + ((v825 + ((v832 + ((t6276 + ((t6472 + ((t6278 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t8956 + ((t8957 + ((t8958 + ((t8959 + ((t8960 + ((t8981 + ((t8982 + ((t8983 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM85R28S3 : Bundle.Follows s 35184372088832 wireM85R28S3.1 wireM85R28S3.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM85R9S0 : ℕ × ℕ := ⟨(t6438 + ((t6446 + (0 <<< 5)) <<< 5)), (t8885 + ((t8894 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM85R9S0 : Bundle.Follows s 32768 wireM85R9S0.1 wireM85R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM85R12S0 : ℕ × ℕ := ⟨(t6438 + ((t6446 + (0 <<< 5)) <<< 5)), (t8915 + ((t8925 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM85R12S0 : Bundle.Follows s 1048576 wireM85R12S0.1 wireM85R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM85R15S0 : ℕ × ℕ := ⟨(t6438 + ((t6446 + (0 <<< 5)) <<< 5)), (t8972 + ((t8979 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM85R15S0 : Bundle.Follows s 33554432 wireM85R15S0.1 wireM85R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

lemma q8864 : Good s t8864 := shift hs t8864 71468255806496 0x3e500587b00100003580057d7000a0004f50057fa001800045900583a001700037500585e000a000d4800349f0007000bec00323f0012000bbc0031ac001d000bd50031a80003000d360031920012000ca90031cd0009000bf20031ba0012000b660031a60018000bef0031a5000d000bbf0031db0019000b680031f90002000d3d003290001e000d6a0031f4000f000bcb0032020016000b6c003204001000108a0032a90003000f2000321e000d000d310032480018000ce00033330008000bdc0032ea000d000be90033b6001d003da70016ab0006003d4d00127c0003003a930012fc00060041e50012d80012003ea400130d0017004163001a5b0009003dc10015e2001b003e5d001a890002003e1f0013d10002003e800017f6000b0049640017f400010045550013bb00030042ff001826000b00460d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8865 : Good s t8865 := shift hs t8865 71468255807489 0x51d0074e50003000d8f0057d7000e000d3100583a0019000e4a00585e00130046a00031a5001a004199003202001a0046700032040015004555003333001a0042ff0032ea00010046da0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8866 : Good s t8866 := shift hs t8866 71468255807520 0x4f50074e50003000d6a0057d7000e000f2000583a0019000d3100585e001300453e0031a5001a004552003202001a0041990032040015004964003333001a0045550032ea00010042ff0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8867 : Good s t8867 := shift hs t8867 71468255807488 0x1e80074e5000800059e0057d700050006e60057fa001c0004f500583a000900051d00585e0012000f9b00323f00150017bb003192000a001263003290000f0012290031f40018000d6a003202000d000d8f003204001a0015190032a9000700108a00321e00050010830032480002000f200033330016000d310032ea000d000e4a0033b6000d0046570016ab001800453e0012d800170046a000130d000f0045520017b800090041990013d100130046700017f60013004ca30017f4001b0049440013bb0013004b01001826001400496400235e0005004555001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8868 : Good s t8868 := shift hs t8868 71468255807488 0x61c00587b001000059e0057d7000a0006e60057fa00180004f500583a001700051d00585e000a000e2000349f0007000f9b00323f0012000dd00031ac001d0014cf0031a800030017bb0031920012000d360031cd0009000f570031ba0012000d6b0031a60018000fb40031a5000d000bef0031db0019000c7d0031f90002001263003290001e0012290031f4000f000d6a0032020016000d8f00320400100015190032a9000300108a00321e000d0010830032480018000f200033330008000d310032ea000d000e4a0033b6001d0046570016ab00060040a800127c00030042940012fc000600453e0012d800120046a000130d00170041e5001a5b0009003ea40015e2001b0042e7001a8900020041990013d100020046700017f6000b004ca30017f400010049440013bb0003004b01001826000b00496400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8869 : Good s t8869 := shift hs t8869 71468255808512 0x6e60074e500030012290057d7000e00108a00583a001900108300585e0013004ce40031a5001a0049c9003202001a0049bc0032040015004ca3003333001a0049440032ea0001004b010033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8870 : Good s t8870 := shift hs t8870 71468255807488 0x1e80074e500020004db0057e4001c00059e0057d700040006e60057fa001b0004f500583a001600051d00585e000d000e2000349f0015000f9b00323f000a000dd00031ac000a0017bb0031920015000d6b0031a60018000bef0031db0005000c7d0031f9000200126300329000130012290031f40009000d6a0032020018000d8f00320400110015190032a9001400108a00321e0002001083003248000c000f200033330006000d310032ea000b000e4a0033b6000b0046570016ab0007004ce40016fc00180041e5001a5b001b003ea40015e200130042e7001a8900140049c900139a00180049bc00139700110045520017b8000e0041990013d1000b0046700017f6000b004ca30017f4001c0049440013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8871 : Good s t8871 := Quick.move hs ready readyGate6 t8871 q6438 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8872 : Good s t8872 := Bundle.recover ready fiveMask_ok wiredM85R28S0 0 (by decide) t8872 q6238 (by decide +kernel) (by decide +kernel)
noncomputable def cells163 : List ℕ := [rawCell10432, rawCell10433, rawCell10434, rawCell10435, rawCell10436, rawCell10437, rawCell10438, rawCell10439, rawCell10440, rawCell10441, rawCell10442, rawCell10443, rawCell10444, rawCell10445, rawCell10446, rawCell10447, rawCell10448, rawCell10449, rawCell10450, rawCell10451, rawCell10452, rawCell10453, rawCell10454, rawCell10455, rawCell10456, rawCell10457, rawCell10458, rawCell10459, rawCell10460, rawCell10461, rawCell10462, rawCell10463, rawCell10464, rawCell10465, rawCell10466, rawCell10467, rawCell10468, rawCell10469, rawCell10470, rawCell10471, rawCell10472, rawCell10473, rawCell10474, rawCell10475, rawCell10476, rawCell10477, rawCell10478, rawCell10479, rawCell10480, rawCell10481, rawCell10482, rawCell10483, rawCell10484, rawCell10485, rawCell10486, rawCell10487, rawCell10488, rawCell10489, rawCell10490, rawCell10491, rawCell10492, rawCell10493, rawCell10494, rawCell10495]
noncomputable def group163 : Short.Bucket s stream stride := ⟨cells163,by decide +kernel,directPush (x:=rawCell10432) (by decide +kernel) q8809 (directPush (x:=rawCell10433) (by decide +kernel) q8810 (directPush (x:=rawCell10434) (by decide +kernel) q8811 (directPush (x:=rawCell10435) (by decide +kernel) q8812 (directPush (x:=rawCell10436) (by decide +kernel) q8813 (directPush (x:=rawCell10437) (by decide +kernel) q8814 (directPush (x:=rawCell10438) (by decide +kernel) q8815 (directPush (x:=rawCell10439) (by decide +kernel) q8816 (directPush (x:=rawCell10440) (by decide +kernel) q8817 (directPush (x:=rawCell10441) (by decide +kernel) q8818 (directPush (x:=rawCell10442) (by decide +kernel) q8819 (directPush (x:=rawCell10443) (by decide +kernel) q8820 (directPush (x:=rawCell10444) (by decide +kernel) q8821 (directPush (x:=rawCell10445) (by decide +kernel) q8822 (directPush (x:=rawCell10446) (by decide +kernel) q8823 (directPush (x:=rawCell10447) (by decide +kernel) q8824 (directPush (x:=rawCell10448) (by decide +kernel) q8825 (directPush (x:=rawCell10449) (by decide +kernel) q8826 (directPush (x:=rawCell10450) (by decide +kernel) q8827 (directPush (x:=rawCell10451) (by decide +kernel) q8828 (directPush (x:=rawCell10452) (by decide +kernel) q8829 (directPush (x:=rawCell10453) (by decide +kernel) q8830 (directPush (x:=rawCell10454) (by decide +kernel) q8831 (directPush (x:=rawCell10455) (by decide +kernel) q8832 (directPush (x:=rawCell10456) (by decide +kernel) q8833 (directPush (x:=rawCell10457) (by decide +kernel) q8834 (directPush (x:=rawCell10458) (by decide +kernel) q8835 (directPush (x:=rawCell10459) (by decide +kernel) q8836 (directPush (x:=rawCell10460) (by decide +kernel) q8837 (directPush (x:=rawCell10461) (by decide +kernel) q8838 (directPush (x:=rawCell10462) (by decide +kernel) q8839 (directPush (x:=rawCell10463) (by decide +kernel) q8840 (directPush (x:=rawCell10464) (by decide +kernel) q8841 (directPush (x:=rawCell10465) (by decide +kernel) q8842 (directPush (x:=rawCell10466) (by decide +kernel) q8843 (directPush (x:=rawCell10467) (by decide +kernel) q8844 (directPush (x:=rawCell10468) (by decide +kernel) q8845 (directPush (x:=rawCell10469) (by decide +kernel) q8846 (directPush (x:=rawCell10470) (by decide +kernel) q8847 (directPush (x:=rawCell10471) (by decide +kernel) q8848 (directPush (x:=rawCell10472) (by decide +kernel) q8849 (directPush (x:=rawCell10473) (by decide +kernel) q8850 (directPush (x:=rawCell10474) (by decide +kernel) q8851 (directPush (x:=rawCell10475) (by decide +kernel) q8852 (directPush (x:=rawCell10476) (by decide +kernel) q8853 (directPush (x:=rawCell10477) (by decide +kernel) q8854 (directPush (x:=rawCell10478) (by decide +kernel) q8855 (directPush (x:=rawCell10479) (by decide +kernel) q8856 (directPush (x:=rawCell10480) (by decide +kernel) q8857 (directPush (x:=rawCell10481) (by decide +kernel) q8858 (directPush (x:=rawCell10482) (by decide +kernel) q8859 (directPush (x:=rawCell10483) (by decide +kernel) q8860 (directPush (x:=rawCell10484) (by decide +kernel) q8861 (directPush (x:=rawCell10485) (by decide +kernel) q8862 (directPush (x:=rawCell10486) (by decide +kernel) q8863 (directPush (x:=rawCell10487) (by decide +kernel) q8864 (directPush (x:=rawCell10488) (by decide +kernel) q8865 (directPush (x:=rawCell10489) (by decide +kernel) q8866 (directPush (x:=rawCell10490) (by decide +kernel) q8867 (directPush (x:=rawCell10491) (by decide +kernel) q8868 (directPush (x:=rawCell10492) (by decide +kernel) q8869 (directPush (x:=rawCell10493) (by decide +kernel) q8870 (directPush (x:=rawCell10494) (by decide +kernel) q8871 (directPush (x:=rawCell10495) (by decide +kernel) q8872 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8873 : Good s t8873 := Bundle.recover ready fiveMask_ok wiredM85R28S0 5 (by decide) t8873 q6239 (by decide +kernel) (by decide +kernel)
lemma q8874 : Good s t8874 := shift hs t8874 71468255838210 0x51f0074e50003000e1c0057d7000e000be100583a0019000e2600585e0013003f400031a5001a004227003202001a0046cd00320400150041cf003333001a0042630032ea00010046c50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8875 : Good s t8875 := shift hs t8875 71468255838241 0x3800074e50003000bd10057d7000e000be400583a0019000be100585e0013003a930031a5001a0041ef003202001a00422700320400150041e3003333001a0041cf0032ea00010042630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8876 : Good s t8876 := shift hs t8876 71468255838272 0x45f0074e50003000cee0057d7000e000cbb00583a0019000be400585e0013003d4d0031a5001a0045b7003202001a0041ef00320400150045df003333001a0041e30032ea00010041cf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8877 : Good s t8877 := shift hs t8877 71468255838240 0xe10074e500080004850057d700050003580057fa001c00045f00583a000900038000585e0012000bc300323f0015000bd5003192000a000fb8003290000f000d3d0031f40018000cee003202000d000bd1003204001a000d6a0032a90007000bcb00321e0005000b6c0032480002000cbb0033330016000be40032ea000d000be10033b6000d0042220016ab0018003d4d0012d80017003a9300130d000f0045b70017b800090041ef0013d100130042270017f600130041c30017f4001b003e1f0013bb0013003e8000182600140045df00235e00050041e3001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8878 : Good s t8878 := shift hs t8878 71468255838240 0x3c100587b00100004850057d7000a0003580057fa001800045f00583a001700038000585e000a000cc600349f0007000bc300323f0012000b820031ac001d000ccc0031a80003000bd50031920012000cad0031cd0009000bcc0031ba0012000c0b0031a60018000b660031a5000d000bc80031db0019000b690031f90002000fb8003290001e000d3d0031f4000f000cee0032020016000bd10032040010000d6a0032a90003000bcb00321e000d000b6c0032480018000cbb0033330008000be40032ea000d000be10033b6001d0042220016ab00060041d100127c0003003e5f0012fc0006003d4d0012d80012003a9300130d0017004154001a5b0009003dd30015e2001b003e16001a8900020041ef0013d100020042270017f6000b0041c30017f40001003e1f0013bb0003003e80001826000b0045df00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8879 : Good s t8879 := shift hs t8879 71468255839233 0x3fe0074e50003000da30057d7000e000b6c00583a0019000c9500585e00130042940031a5001a0040e4003202001a0046ae0032040015003e1f003333001a003e800032ea000100431f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8880 : Good s t8880 := shift hs t8880 71468255839264 0x3580074e50003000d3d0057d7000e000bcb00583a0019000b6c00585e00130040a80031a5001a0044cc003202001a0040e400320400150041c3003333001a003e1f0032ea0001003e800033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8881 : Good s t8881 := shift hs t8881 71468255839232 0x1550074e500080005a30057d7000500059e0057fa001c00035800583a00090003fe00585e0012000b7e00323f00150014cf003192000a00124a003290000f0012630031f40018000d3d003202000d000da3003204001a0012290032a90007000d6a00321e0005000d8f0032480002000bcb0033330016000b6c0032ea000d000c950033b6000d00467e0016ab00180040a80012d8001700429400130d000f0044cc0017b800090040e40013d100130046ae0017f600130045520017f4001b0041990013bb001300467000182600140041c300235e0005003e1f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8882 : Good s t8882 := shift hs t8882 71468255839232 0x53900587b00100005a30057d7000a00059e0057fa001800035800583a00170003fe00585e000a000c0900349f0007000b7e00323f0012000c740031ac001d0014d50031a800030014cf0031920012000bd50031cd0009000cf30031ba0012000d5e0031a60018000d6b0031a5000d000b660031db0019000bb60031f9000200124a003290001e0012630031f4000f000d3d0032020016000da300320400100012290032a90003000d6a00321e000d000d8f0032480018000bcb0033330008000b6c0032ea000d000c950033b6001d00467e0016ab000600412400127c00030042d60012fc00060040a80012d8001200429400130d0017003d4d001a5b0009003a930015e2001b003f40001a8900020040e40013d100020046ae0017f6000b0045520017f400010041990013bb0003004670001826000b0041c300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8883 : Good s t8883 := shift hs t8883 71468255840256 0x59e0074e500030012630057d7000e000d6a00583a0019000d8f00585e00130048af0031a5001a004988003202001a0049450032040015004552003333001a0041990032ea00010046700033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8884 : Good s t8884 := shift hs t8884 71468255839232 0x1550074e500020003b80057e4001c0005a30057d7000400059e0057fa001b00035800583a00160003fe00585e000d000c0900349f0015000b7e00323f000a000c740031ac000a0014cf0031920015000d5e0031a60018000b660031db0005000bb60031f9000200124a00329000130012630031f40009000d3d0032020018000da300320400110012290032a90014000d6a00321e0002000d8f003248000c000bcb0033330006000b6c0032ea000b000c950033b6000b00467e0016ab00070048af0016fc0018003d4d001a5b001b003a930015e20013003f40001a89001400498800139a001800494500139700110044cc0017b8000e0040e40013d1000b0046ae0017f6000b0045520017f4001c0041990013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8885 : Good s t8885 := Bundle.recover ready fiveMask_ok wiredM85R9S0 0 (by decide) t8885 q6438 (by decide +kernel) (by decide +kernel)
lemma q8886 : Good s t8886 := Bundle.recover ready fiveMask_ok wiredM85R28S0 10 (by decide) t8886 q6240 (by decide +kernel) (by decide +kernel)
lemma q8887 : Good s t8887 := Bundle.recover ready fiveMask_ok wiredM85R28S0 15 (by decide) t8887 q6241 (by decide +kernel) (by decide +kernel)
lemma q8888 : Good s t8888 := shift hs t8888 71468255870977 0x5140074e50003000fef0057d7000e000bd100583a0019000e1c00585e00130042d60031a5001a004554003202001a004abe00320400150041ef003333001a0042270032ea00010046cd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8889 : Good s t8889 := shift hs t8889 71468255871008 0x4850074e50003000fb80057d7000e000cee00583a0019000bd100585e00130041240031a5001a004939003202001a00455400320400150045b7003333001a0041ef0032ea00010042270033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8890 : Good s t8890 := shift hs t8890 71468255870976 0x1da0074e500080006ef0057d700050005a30057fa001c00048500583a000900051400585e0012000bda00323f00150014d5003192000a0014f2003290000f00124a0031f40018000fb8003202000d000fef003204001a0012630032a90007000d3d00321e0005000da30032480002000cee0033330016000bd10032ea000d000e1c0033b6000d004a940016ab00180041240012d800170042d600130d000f0049390017b800090045540013d10013004abe0017f600130044cc0017f4001b0040e40013bb00130046ae00182600140045b700235e00050041ef001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8891 : Good s t8891 := shift hs t8891 71468255870976 0x63900587b00100006ef0057d7000a0005a30057fa001800048500583a001700051400585e000a000d1d00349f0007000bda00323f0012000e820031ac001d0017a40031a800030014d50031920012000ccc0031cd0009000e870031ba0012000fda0031a60018000d5e0031a5000d000c0b0031db0019000c620031f900020014f2003290001e00124a0031f4000f000fb80032020016000fef00320400100012630032a90003000d3d00321e000d000da30032480018000cee0033330008000bd10032ea000d000e1c0033b6001d004a940016ab000600466800127c000300463d0012fc00060041240012d800120042d600130d00170041d1001a5b0009003e5f0015e2001b0042a8001a8900020045540013d10002004abe0017f6000b0044cc0017f400010040e40013bb00030046ae001826000b0045b700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8892 : Good s t8892 := shift hs t8892 71468255872000 0x5a30074e5000300124a0057d7000e000d3d00583a0019000da300585e00130048b70031a5001a004922003202001a00493f00320400150044cc003333001a0040e40032ea00010046ae0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8893 : Good s t8893 := shift hs t8893 71468255870976 0x1da0074e500020004fb0057e4001c0006ef0057d700040005a30057fa001b00048500583a001600051400585e000d000d1d00349f0015000bda00323f000a000e820031ac000a0014d50031920015000fda0031a60018000c0b0031db0005000c620031f900020014f2003290001300124a0031f40009000fb80032020018000fef00320400110012630032a90014000d3d00321e0002000da3003248000c000cee0033330006000bd10032ea000b000e1c0033b6000b004a940016ab00070048b70016fc00180041d1001a5b001b003e5f0015e200130042a8001a89001400492200139a001800493f00139700110049390017b8000e0045540013d1000b004abe0017f6000b0044cc0017f4001c0040e40013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8894 : Good s t8894 := Bundle.recover ready fiveMask_ok wiredM85R9S0 5 (by decide) t8894 q6446 (by decide +kernel) (by decide +kernel)
lemma q8895 : Good s t8895 := Bundle.recover ready fiveMask_ok wiredM85R28S0 20 (by decide) t8895 q4958 (by decide +kernel) (by decide +kernel)
lemma q8896 : Good s t8896 := Bundle.recover ready fiveMask_ok wiredM85R28S0 25 (by decide) t8896 q6242 (by decide +kernel) (by decide +kernel)
lemma q8897 : Good s t8897 := shift hs t8897 71468255903744 0x6ef0074e500030014f20057d7000e000fb800583a0019000fef00585e00130048db0031a5001a004d2b003202001a004c8b0032040015004939003333001a0045540032ea0001004abe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8898 : Good s t8898 := Bundle.recover ready fiveMask_ok wiredM85R28S0 30 (by decide) t8898 q4960 (by decide +kernel) (by decide +kernel)
lemma q8899 : Good s t8899 := Bundle.recover ready fiveMask_ok wiredM85R28S0 35 (by decide) t8899 q4961 (by decide +kernel) (by decide +kernel)
lemma q8900 : Good s t8900 := Bundle.recover ready fiveMask_ok wiredM85R28S0 40 (by decide) t8900 q4962 (by decide +kernel) (by decide +kernel)
lemma q8901 : Good s t8901 := Bundle.recover ready fiveMask_ok wiredM85R28S0 45 (by decide) t8901 q6243 (by decide +kernel) (by decide +kernel)
lemma q8902 : Good s t8902 := Bundle.recover ready fiveMask_ok wiredM85R28S0 50 (by decide) t8902 q5022 (by decide +kernel) (by decide +kernel)
lemma q8903 : Good s t8903 := Bundle.recover ready fiveMask_ok wiredM85R28S0 55 (by decide) t8903 q6244 (by decide +kernel) (by decide +kernel)
lemma q8904 : Good s t8904 := shift hs t8904 71468256854018 0x50a0074e50003000c7e0057d7000e000be000583a0019000e0100585e00130042730031a5001a003e16003202001a0042eb00320400150041a0003333001a0041f20032ea000100468d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8905 : Good s t8905 := shift hs t8905 71468256854049 0x36f0074e50003000b690057d7000e000bd300583a0019000be000585e0013003e580031a5001a003dd3003202001a003e1600320400150041a1003333001a0041a00032ea00010041f20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8906 : Good s t8906 := shift hs t8906 71468256854080 0x44c0074e50003000bc80057d7000e000cbd00583a0019000bd300585e00130041860031a5001a004154003202001a003dd3003204001500459b003333001a0041a10032ea00010041a00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8907 : Good s t8907 := shift hs t8907 71468256854048 0xdd0074e500080003190057d700050003520057fa001c00044c00583a000900036f00585e0012000b7f00323f0015000bbc003192000a000c0b003290000f000b660031f40018000bc8003202000d000b69003204001a000bef0032a90007000bbf00321e0005000b680032480002000cbd0033330016000bd30032ea000d000be00033b6000d0042520016ab00180041860012d80017003e5800130d000f0041540017b80009003dd30013d10013003e160017f600130041630017f4001b003dc10013bb0013003e5d001826001400459b00235e00050041a1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8908 : Good s t8908 := shift hs t8908 71468256854048 0x3dd00587b00100003190057d7000a0003520057fa001800044c00583a001700036f00585e000a000c5400349f0007000b7f00323f0012000d2a0031ac001d000b820031a80003000bbc0031920012000c1c0031cd0009000b8c0031ba0012000bad0031a60018000bce0031a5000d000d5b0031db0019000c1b0031f90002000c0b003290001e000b660031f4000f000bc80032020016000b690032040010000bef0032a90003000bbf00321e000d000b680032480018000cbd0033330008000bd30032ea000d000be00033b6001d0042520016ab00060041ad00127c0003003e870012fc00060041860012d80012003e5800130d0017004612001a5b00090042380015e2001b004249001a890002003dd30013d10002003e160017f6000b0041630017f40001003dc10013bb0003003e5d001826000b00459b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8909 : Good s t8909 := shift hs t8909 71468256855041 0x3f70074e50003000bb60057d7000e000b6800583a0019000c6000585e00130043290031a5001a003a93003202001a003f400032040015003dc1003333001a003e5d0032ea00010042be0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8910 : Good s t8910 := shift hs t8910 71468256855072 0x3520074e50003000b660057d7000e000bbf00583a0019000b6800585e00130041b50031a5001a003d4d003202001a003a930032040015004163003333001a003dc10032ea0001003e5d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8911 : Good s t8911 := shift hs t8911 71468256855040 0xfb0074e500080003b80057d700050004db0057fa001c00035200583a00090003f700585e0012000b6a00323f0015000dd0003192000a000d5e003290000f000d6b0031f40018000b66003202000d000bb6003204001a000fb40032a90007000bef00321e0005000c7d0032480002000bbf0033330016000b680032ea000d000c600033b6000d0042690016ab00180041b50012d8001700432900130d000f003d4d0017b80009003a930013d10013003f400017f600130041e50017f4001b003ea40013bb00130042e7001826001400416300235e0005003dc1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8912 : Good s t8912 := shift hs t8912 71468256855040 0x4be00587b00100003b80057d7000a0004db0057fa001800035200583a00170003f700585e000a000beb00349f0007000b6a00323f0012000d350031ac001d000c740031a80003000dd00031920012000bbc0031cd0009000c670031ba0012000c650031a60018000f0c0031a5000d000bce0031db0019000c8c0031f90002000d5e003290001e000d6b0031f4000f000b660032020016000bb60032040010000fb40032a90003000bef00321e000d000c7d0032480018000bbf0033330008000b680032ea000d000c600033b6001d0042690016ab0006003da700127c0003003f140012fc00060041b50012d8001200432900130d0017004186001a5b0009003e580015e2001b004273001a890002003a930013d10002003f400017f6000b0041e50017f40001003ea40013bb00030042e7001826000b00416300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8913 : Good s t8913 := shift hs t8913 71468256856064 0x4db0074e50003000d6b0057d7000e000bef00583a0019000c7d00585e0013004c790031a5001a0040a8003202001a00429400320400150041e5003333001a003ea40032ea00010042e70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8914 : Good s t8914 := shift hs t8914 71468256855040 0xfb0074e500020004c40057e4001c0003b80057d700040004db0057fa001b00035200583a00160003f700585e000d000beb00349f0015000b6a00323f000a000d350031ac000a000dd00031920015000c650031a60018000bce0031db0005000c8c0031f90002000d5e0032900013000d6b0031f40009000b660032020018000bb60032040011000fb40032a90014000bef00321e0002000c7d003248000c000bbf0033330006000b680032ea000b000c600033b6000b0042690016ab0007004c790016fc0018004186001a5b001b003e580015e20013004273001a8900140040a800139a00180042940013970011003d4d0017b8000e003a930013d1000b003f400017f6000b0041e50017f4001c003ea40013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8915 : Good s t8915 := Bundle.recover ready fiveMask_ok wiredM85R12S0 0 (by decide) t8915 q6438 (by decide +kernel) (by decide +kernel)
lemma q8916 : Good s t8916 := Bundle.recover ready fiveMask_ok wiredM85R28S1 0 (by decide) t8916 q4974 (by decide +kernel) (by decide +kernel)
lemma q8917 : Good s t8917 := Bundle.recover ready fiveMask_ok wiredM85R28S1 5 (by decide) t8917 q6245 (by decide +kernel) (by decide +kernel)
lemma q8918 : Good s t8918 := Bundle.recover ready fiveMask_ok wiredM85R28S1 10 (by decide) t8918 q6246 (by decide +kernel) (by decide +kernel)
lemma q8919 : Good s t8919 := shift hs t8919 71468256886785 0x3be0074e50003000c620057d7000e000b6900583a0019000c7e00585e0013003f140031a5001a003e5f003202001a0042a80032040015003dd3003333001a003e160032ea00010042eb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8920 : Good s t8920 := shift hs t8920 71468256886816 0x3190074e50003000c0b0057d7000e000bc800583a0019000b6900585e0013003da70031a5001a0041d1003202001a003e5f0032040015004154003333001a003dd30032ea0001003e160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8921 : Good s t8921 := shift hs t8921 71468256886784 0xf10074e500080004fb0057d700050003b80057fa001c00031900583a00090003be00585e0012000b5200323f0015000c74003192000a000fda003290000f000d5e0031f40018000c0b003202000d000c62003204001a000d6b0032a90007000b6600321e0005000bb60032480002000bc80033330016000b690032ea000d000c7e0033b6000d00460e0016ab0018003da70012d80017003f1400130d000f0041d10017b80009003e5f0013d100130042a80017f60013003d4d0017f4001b003a930013bb0013003f40001826001400415400235e0005003dd3001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8922 : Good s t8922 := shift hs t8922 71468256886784 0x4e300587b00100004fb0057d7000a0003b80057fa001800031900583a00170003be00585e000a000b9100349f0007000b5200323f0012000dc70031ac001d000e820031a80003000c740031920012000b820031cd0009000bf10031ba0012000dd30031a60018000c650031a5000d000bad0031db0019000c450031f90002000fda003290001e000d5e0031f4000f000c0b0032020016000c620032040010000d6b0032a90003000b6600321e000d000bb60032480018000bc80033330008000b690032ea000d000c7e0033b6001d00460e0016ab000600422200127c00030042bb0012fc0006003da70012d80012003f1400130d00170041ad001a5b0009003e870015e2001b00426b001a890002003e5f0013d100020042a80017f6000b003d4d0017f40001003a930013bb0003003f40001826000b00415400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8923 : Good s t8923 := shift hs t8923 71468256887808 0x3b80074e50003000d5e0057d7000e000b6600583a0019000bb600585e00130046570031a5001a004124003202001a0042d60032040015003d4d003333001a003a930032ea0001003f400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8924 : Good s t8924 := shift hs t8924 71468256886784 0xf10074e500020004dd0057e4001c0004fb0057d700040003b80057fa001b00031900583a00160003be00585e000d000b9100349f0015000b5200323f000a000dc70031ac000a000c740031920015000dd30031a60018000bad0031db0005000c450031f90002000fda0032900013000d5e0031f40009000c0b0032020018000c620032040011000d6b0032a90014000b6600321e0002000bb6003248000c000bc80033330006000b690032ea000b000c7e0033b6000b00460e0016ab00070046570016fc00180041ad001a5b001b003e870015e2001300426b001a89001400412400139a00180042d600139700110041d10017b8000e003e5f0013d1000b0042a80017f6000b003d4d0017f4001c003a930013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8925 : Good s t8925 := Bundle.recover ready fiveMask_ok wiredM85R12S0 5 (by decide) t8925 q6446 (by decide +kernel) (by decide +kernel)
lemma q8926 : Good s t8926 := Bundle.recover ready fiveMask_ok wiredM85R28S1 15 (by decide) t8926 q4982 (by decide +kernel) (by decide +kernel)
lemma q8927 : Good s t8927 := Bundle.recover ready fiveMask_ok wiredM85R28S1 20 (by decide) t8927 q6247 (by decide +kernel) (by decide +kernel)
lemma q8928 : Good s t8928 := Bundle.recover ready fiveMask_ok wiredM85R28S1 25 (by decide) t8928 q6248 (by decide +kernel) (by decide +kernel)
lemma q8929 : Good s t8929 := shift hs t8929 71468256919552 0x4fb0074e50003000fda0057d7000e000c0b00583a0019000c6200585e001300467e0031a5001a004668003202001a00463d00320400150041d1003333001a003e5f0032ea00010042a80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8930 : Good s t8930 := Bundle.recover ready fiveMask_ok wiredM85R28S1 30 (by decide) t8930 q4984 (by decide +kernel) (by decide +kernel)
lemma q8931 : Good s t8931 := Bundle.recover ready fiveMask_ok wiredM85R28S1 35 (by decide) t8931 q4985 (by decide +kernel) (by decide +kernel)
lemma q8932 : Good s t8932 := Bundle.recover ready fiveMask_ok wiredM85R28S1 40 (by decide) t8932 q4986 (by decide +kernel) (by decide +kernel)
lemma q8933 : Good s t8933 := Bundle.recover ready fiveMask_ok wiredM85R28S1 45 (by decide) t8933 q4987 (by decide +kernel) (by decide +kernel)
lemma q8934 : Good s t8934 := shift hs t8934 71468257902593 0x50e0074e50003000c450057d7000e000c1b00583a0019000dcd00585e00130043840031a5001a003e87003202001a00426b0032040015004238003333001a0042490032ea000100468b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8935 : Good s t8935 := shift hs t8935 71468257902624 0x47c0074e50003000bad0057d7000e000d5b00583a0019000c1b00585e00130042550031a5001a0041ad003202001a003e870032040015004612003333001a0042380032ea00010042490033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8936 : Good s t8936 := shift hs t8936 71468257902592 0x1910074e500080004dd0057d700050004c40057fa001c00047c00583a000900050e00585e0012000c0100323f0015000d35003192000a000dd3003290000f000c650031f40018000bad003202000d000c45003204001a000f0c0032a90007000bce00321e0005000c8c0032480002000d5b0033330016000c1b0032ea000d000dcd0033b6000d00474a0016ab00180042550012d8001700438400130d000f0041ad0017b80009003e870013d1001300426b0017f600130041860017f4001b003e580013bb0013004273001826001400461200235e0005004238001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells164 : List ℕ := [rawCell10496, rawCell10497, rawCell10498, rawCell10499, rawCell10500, rawCell10501, rawCell10502, rawCell10503, rawCell10504, rawCell10505, rawCell10506, rawCell10507, rawCell10508, rawCell10509, rawCell10510, rawCell10511, rawCell10512, rawCell10513, rawCell10514, rawCell10515, rawCell10516, rawCell10517, rawCell10518, rawCell10519, rawCell10520, rawCell10521, rawCell10522, rawCell10523, rawCell10524, rawCell10525, rawCell10526, rawCell10527, rawCell10528, rawCell10529, rawCell10530, rawCell10531, rawCell10532, rawCell10533, rawCell10534, rawCell10535, rawCell10536, rawCell10537, rawCell10538, rawCell10539, rawCell10540, rawCell10541, rawCell10542, rawCell10543, rawCell10544, rawCell10545, rawCell10546, rawCell10547, rawCell10548, rawCell10549, rawCell10550, rawCell10551, rawCell10552, rawCell10553, rawCell10554, rawCell10555, rawCell10556, rawCell10557, rawCell10558, rawCell10559]
noncomputable def group164 : Short.Bucket s stream stride := ⟨cells164,by decide +kernel,directPush (x:=rawCell10496) (by decide +kernel) q8873 (directPush (x:=rawCell10497) (by decide +kernel) q8874 (directPush (x:=rawCell10498) (by decide +kernel) q8875 (directPush (x:=rawCell10499) (by decide +kernel) q8876 (directPush (x:=rawCell10500) (by decide +kernel) q8877 (directPush (x:=rawCell10501) (by decide +kernel) q8878 (directPush (x:=rawCell10502) (by decide +kernel) q8879 (directPush (x:=rawCell10503) (by decide +kernel) q8880 (directPush (x:=rawCell10504) (by decide +kernel) q8881 (directPush (x:=rawCell10505) (by decide +kernel) q8882 (directPush (x:=rawCell10506) (by decide +kernel) q8883 (directPush (x:=rawCell10507) (by decide +kernel) q8884 (directPush (x:=rawCell10508) (by decide +kernel) q8885 (directPush (x:=rawCell10509) (by decide +kernel) q8886 (directPush (x:=rawCell10510) (by decide +kernel) q8887 (directPush (x:=rawCell10511) (by decide +kernel) q8888 (directPush (x:=rawCell10512) (by decide +kernel) q8889 (directPush (x:=rawCell10513) (by decide +kernel) q8890 (directPush (x:=rawCell10514) (by decide +kernel) q8891 (directPush (x:=rawCell10515) (by decide +kernel) q8892 (directPush (x:=rawCell10516) (by decide +kernel) q8893 (directPush (x:=rawCell10517) (by decide +kernel) q8894 (directPush (x:=rawCell10518) (by decide +kernel) q8895 (directPush (x:=rawCell10519) (by decide +kernel) q8896 (directPush (x:=rawCell10520) (by decide +kernel) q8897 (directPush (x:=rawCell10521) (by decide +kernel) q8898 (directPush (x:=rawCell10522) (by decide +kernel) q8899 (directPush (x:=rawCell10523) (by decide +kernel) q8900 (directPush (x:=rawCell10524) (by decide +kernel) q8901 (directPush (x:=rawCell10525) (by decide +kernel) q8902 (directPush (x:=rawCell10526) (by decide +kernel) q8903 (directPush (x:=rawCell10527) (by decide +kernel) q8904 (directPush (x:=rawCell10528) (by decide +kernel) q8905 (directPush (x:=rawCell10529) (by decide +kernel) q8906 (directPush (x:=rawCell10530) (by decide +kernel) q8907 (directPush (x:=rawCell10531) (by decide +kernel) q8908 (directPush (x:=rawCell10532) (by decide +kernel) q8909 (directPush (x:=rawCell10533) (by decide +kernel) q8910 (directPush (x:=rawCell10534) (by decide +kernel) q8911 (directPush (x:=rawCell10535) (by decide +kernel) q8912 (directPush (x:=rawCell10536) (by decide +kernel) q8913 (directPush (x:=rawCell10537) (by decide +kernel) q8914 (directPush (x:=rawCell10538) (by decide +kernel) q8915 (directPush (x:=rawCell10539) (by decide +kernel) q8916 (directPush (x:=rawCell10540) (by decide +kernel) q8917 (directPush (x:=rawCell10541) (by decide +kernel) q8918 (directPush (x:=rawCell10542) (by decide +kernel) q8919 (directPush (x:=rawCell10543) (by decide +kernel) q8920 (directPush (x:=rawCell10544) (by decide +kernel) q8921 (directPush (x:=rawCell10545) (by decide +kernel) q8922 (directPush (x:=rawCell10546) (by decide +kernel) q8923 (directPush (x:=rawCell10547) (by decide +kernel) q8924 (directPush (x:=rawCell10548) (by decide +kernel) q8925 (directPush (x:=rawCell10549) (by decide +kernel) q8926 (directPush (x:=rawCell10550) (by decide +kernel) q8927 (directPush (x:=rawCell10551) (by decide +kernel) q8928 (directPush (x:=rawCell10552) (by decide +kernel) q8929 (directPush (x:=rawCell10553) (by decide +kernel) q8930 (directPush (x:=rawCell10554) (by decide +kernel) q8931 (directPush (x:=rawCell10555) (by decide +kernel) q8932 (directPush (x:=rawCell10556) (by decide +kernel) q8933 (directPush (x:=rawCell10557) (by decide +kernel) q8934 (directPush (x:=rawCell10558) (by decide +kernel) q8935 (directPush (x:=rawCell10559) (by decide +kernel) q8936 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q8937 : Good s t8937 := shift hs t8937 71468257902592 0x65b00587b00100004dd0057d7000a0004c40057fa001800047c00583a001700050e00585e000a000fea00349f0007000c0100323f00120015e80031ac001d000dc70031a80003000d350031920012000d2a0031cd0009000ec20031ba0012000dc10031a60018000f250031a5000d0010570031db00190010db0031f90002000dd3003290001e000c650031f4000f000bad0032020016000c450032040010000f0c0032a90003000bce00321e000d000c8c0032480018000d5b0033330008000c1b0032ea000d000dcd0033b6001d00474a0016ab000600425200127c00030042a00012fc00060042550012d8001200438400130d001700475d001a5b00090043e50015e2001b0046f1001a890002003e870013d1000200426b0017f6000b0041860017f40001003e580013bb0003004273001826000b00461200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8938 : Good s t8938 := shift hs t8938 71468257903616 0x4c40074e50003000c650057d7000e000bce00583a0019000c8c00585e0013004bc50031a5001a003da7003202001a003f140032040015004186003333001a003e580032ea00010042730033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8939 : Good s t8939 := shift hs t8939 71468257902592 0x1910074e5000200074d0057e4001c0004dd0057d700040004c40057fa001b00047c00583a001600050e00585e000d000fea00349f0015000c0100323f000a0015e80031ac000a000d350031920015000dc10031a600180010570031db00050010db0031f90002000dd30032900013000c650031f40009000bad0032020018000c450032040011000f0c0032a90014000bce00321e0002000c8c003248000c000d5b0033330006000c1b0032ea000b000dcd0033b6000b00474a0016ab0007004bc50016fc001800475d001a5b001b0043e50015e200130046f1001a890014003da700139a0018003f1400139700110041ad0017b8000e003e870013d1000b00426b0017f6000b0041860017f4001c003e580013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8940 : Good s t8940 := Bundle.recover ready fiveMask_ok wiredM85R28S1 50 (by decide) t8940 q4994 (by decide +kernel) (by decide +kernel)
lemma q8941 : Good s t8941 := Bundle.recover ready fiveMask_ok wiredM85R28S1 55 (by decide) t8941 q4995 (by decide +kernel) (by decide +kernel)
lemma q8942 : Good s t8942 := Bundle.recover ready fiveMask_ok wiredM85R28S2 0 (by decide) t8942 q4996 (by decide +kernel) (by decide +kernel)
lemma q8943 : Good s t8943 := shift hs t8943 71468257935360 0x4dd0074e50003000dd30057d7000e000bad00583a0019000c4500585e00130042690031a5001a004222003202001a0042bb00320400150041ad003333001a003e870032ea000100426b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8944 : Good s t8944 := Bundle.recover ready fiveMask_ok wiredM85R28S2 5 (by decide) t8944 q4998 (by decide +kernel) (by decide +kernel)
lemma q8945 : Good s t8945 := Bundle.recover ready fiveMask_ok wiredM85R28S2 10 (by decide) t8945 q4999 (by decide +kernel) (by decide +kernel)
lemma q8946 : Good s t8946 := Bundle.recover ready fiveMask_ok wiredM85R28S2 15 (by decide) t8946 q5000 (by decide +kernel) (by decide +kernel)
lemma q8947 : Good s t8947 := Bundle.recover ready fiveMask_ok wiredM85R28S2 20 (by decide) t8947 q5001 (by decide +kernel) (by decide +kernel)
lemma q8948 : Good s t8948 := Bundle.recover ready fiveMask_ok wiredM85R28S2 25 (by decide) t8948 q5002 (by decide +kernel) (by decide +kernel)
lemma q8949 : Good s t8949 := Bundle.recover ready fiveMask_ok wiredM85R28S2 30 (by decide) t8949 q5003 (by decide +kernel) (by decide +kernel)
lemma q8950 : Good s t8950 := shift hs t8950 71468258951168 0x74d0074e50003000dc10057d7000e00105700583a00190010db00585e0013004e3f0031a5001a004252003202001a0042a0003204001500475d003333001a0043e50032ea00010046f10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8951 : Good s t8951 := Bundle.recover ready fiveMask_ok wiredM85R28S2 35 (by decide) t8951 q5005 (by decide +kernel) (by decide +kernel)
lemma q8952 : Good s t8952 := Bundle.recover ready fiveMask_ok wiredM85R28S2 40 (by decide) t8952 q5006 (by decide +kernel) (by decide +kernel)
lemma q8953 : Good s t8953 := Bundle.recover ready fiveMask_ok wiredM85R28S2 45 (by decide) t8953 q5007 (by decide +kernel) (by decide +kernel)
lemma q8954 : Good s t8954 := Bundle.recover ready fiveMask_ok wiredM85R28S2 50 (by decide) t8954 q5008 (by decide +kernel) (by decide +kernel)
lemma q8955 : Good s t8955 := Bundle.recover ready fiveMask_ok wiredM85R28S2 55 (by decide) t8955 q5009 (by decide +kernel) (by decide +kernel)
lemma q8956 : Good s t8956 := Bundle.recover ready fiveMask_ok wiredM85R28S3 0 (by decide) t8956 q5010 (by decide +kernel) (by decide +kernel)
lemma q8957 : Good s t8957 := Bundle.recover ready fiveMask_ok wiredM85R28S3 5 (by decide) t8957 q5011 (by decide +kernel) (by decide +kernel)
lemma q8958 : Good s t8958 := Bundle.recover ready fiveMask_ok wiredM85R28S3 10 (by decide) t8958 q5012 (by decide +kernel) (by decide +kernel)
lemma q8959 : Good s t8959 := Bundle.recover ready fiveMask_ok wiredM85R28S3 15 (by decide) t8959 p825 (by decide +kernel) (by decide +kernel)
lemma q8960 : Good s t8960 := Bundle.recover ready fiveMask_ok wiredM85R28S3 20 (by decide) t8960 p832 (by decide +kernel) (by decide +kernel)
lemma q8961 : Good s t8961 := shift hs t8961 71468289359874 0x5f90074e50003000dba0057d7000e000ce600583a001900105a00585e00130041e00031a5001a003f4b003202001a0046aa00320400150042e0003333001a0043200032ea0001004a9f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8962 : Good s t8962 := shift hs t8962 71468289359905 0x4030074e50003000bcc0057d7000e000ce300583a0019000ce600585e0013003bc60031a5001a003f68003202001a003f4b0032040015004316003333001a0042e00032ea00010043200033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8963 : Good s t8963 := shift hs t8963 71468289359936 0x4d80074e50003000cad0057d7000e000e3c00583a0019000ce300585e0013003edc0031a5001a0042ac003202001a003f68003204001500467f003333001a0043160032ea00010042e00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8964 : Good s t8964 := shift hs t8964 71468289359904 0x1300074e500080003c10057d700050003e50057fa001c0004d800583a000900040300585e0012000c4400323f001500128e003192000a000ccc003290000f000bd50031f40018000cad003202000d000bcc003204001a000d360032a90007000ca900321e0005000bf20032480002000e3c0033330016000ce30032ea000d000ce60033b6000d003e480016ab0018003edc0012d80017003bc600130d000f0042ac0017b80009003f680013d10013003f4b0017f600130043500017f4001b003f6c0013bb0013003f7b001826001400467f00235e0005004316001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8965 : Good s t8965 := shift hs t8965 71468289359904 0x76a00587b00100003c10057d7000a0003e50057fa00180004d800583a001700040300585e000a000e3900349f0007000c4400323f00120012600031ac001d000e630031a8000300128e00319200120010ad0031cd0009000ec80031ba0012000b820031a60018000bbc0031a5000d000c1c0031db0019000b8c0031f90002000ccc003290001e000bd50031f4000f000cad0032020016000bcc0032040010000d360032a90003000ca900321e000d000bf20032480018000e3c0033330008000ce30032ea000d000ce60033b6001d003e480016ab0006003e6000127c0003003ae80012fc0006003edc0012d80012003bc600130d00170041db001a5b0009003e650015e2001b003e45001a890002003f680013d10002003f4b0017f6000b0043500017f40001003f6c0013bb0003003f7b001826000b00467f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8966 : Good s t8966 := shift hs t8966 71468289360897 0x5490074e50003000cf30057d7000e000bf200583a0019000e1200585e00130042ec0031a5001a003c41003202001a0043250032040015003f6c003333001a003f7b0032ea000100464a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8967 : Good s t8967 := shift hs t8967 71468289360928 0x3e50074e50003000bd50057d7000e000ca900583a0019000bf200585e0013003ef60031a5001a003f37003202001a003c410032040015004350003333001a003f6c0032ea0001003f7b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8968 : Good s t8968 := shift hs t8968 71468289360896 0x1bb0074e500080005390057d7000500061c0057fa001c0003e500583a000900054900585e0012000d4400323f0015001957003192000a0014d5003290000f0014cf0031f40018000bd5003202000d000cf3003204001a0017bb0032a90007000d3600321e0005000f570032480002000ca90033330016000bf20032ea000d000e120033b6000d0041820016ab0018003ef60012d800170042ec00130d000f003f370017b80009003c410013d100130043250017f600130047fc0017f4001b0044710013bb00130046bd001826001400435000235e0005003f6c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8969 : Good s t8969 := shift hs t8969 71468289360896 0x7ce00587b00100005390057d7000a00061c0057fa00180003e500583a001700054900585e000a000fdd00349f0007000d4400323f00120010cd0031ac001d0016700031a80003001957003192001200128e0031cd00090016850031ba0012000c740031a60018000dd00031a5000d000bbc0031db0019000c670031f900020014d5003290001e0014cf0031f4000f000bd50032020016000cf300320400100017bb0032a90003000d3600321e000d000f570032480018000ca90033330008000bf20032ea000d000e120033b6001d0041820016ab0006003b7c00127c0003003ea00012fc0006003ef60012d800120042ec00130d0017003edc001a5b0009003bc60015e2001b0041e0001a890002003c410013d100020043250017f6000b0047fc0017f400010044710013bb00030046bd001826000b00435000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8970 : Good s t8970 := shift hs t8970 71468289361920 0x61c0074e500030014cf0057d7000e000d3600583a0019000f5700585e00130049730031a5001a004587003202001a0045a500320400150047fc003333001a0044710032ea00010046bd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8971 : Good s t8971 := shift hs t8971 71468289360896 0x1bb0074e500020004be0057e4001c0005390057d7000400061c0057fa001b0003e500583a001600054900585e000d000fdd00349f0015000d4400323f000a0010cd0031ac000a0019570031920015000c740031a60018000bbc0031db0005000c670031f900020014d500329000130014cf0031f40009000bd50032020018000cf300320400110017bb0032a90014000d3600321e0002000f57003248000c000ca90033330006000bf20032ea000b000e120033b6000b0041820016ab00070049730016fc0018003edc001a5b001b003bc60015e200130041e0001a89001400458700139a00180045a50013970011003f370017b8000e003c410013d1000b0043250017f6000b0047fc0017f4001c0044710013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8972 : Good s t8972 := Bundle.recover ready fiveMask_ok wiredM85R15S0 0 (by decide) t8972 q6438 (by decide +kernel) (by decide +kernel)
lemma q8973 : Good s t8973 := shift hs t8973 71468289392641 0x4c60074e50003000e870057d7000e000bcc00583a0019000dba00585e0013003ea00031a5001a003f33003202001a0046d10032040015003f68003333001a003f4b0032ea00010046aa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8974 : Good s t8974 := shift hs t8974 71468289392672 0x3c10074e50003000ccc0057d7000e000cad00583a0019000bcc00585e0013003b7c0031a5001a0042a9003202001a003f3300320400150042ac003333001a003f680032ea0001003f4b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8975 : Good s t8975 := shift hs t8975 71468289392640 0x1b30074e500080006390057d700050005390057fa001c0003c100583a00090004c600585e0012000ba400323f0015001670003192000a0017a4003290000f0014d50031f40018000ccc003202000d000e87003204001a0014cf0032a90007000bd500321e0005000cf30032480002000cad0033330016000bcc0032ea000d000dba0033b6000d0046000016ab0018003b7c0012d80017003ea000130d000f0042a90017b80009003f330013d100130046d10017f60013003f370017f4001b003c410013bb001300432500182600140042ac00235e0005003f68001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8976 : Good s t8976 := shift hs t8976 71468289392640 0x7c300587b00100006390057d7000a0005390057fa00180003c100583a00170004c600585e000a000c9f00349f0007000ba400323f001200153d0031ac001d001a1f0031a800030016700031920012000e630031cd00090011070031ba0012000e820031a60018000c740031a5000d000b820031db0019000bf10031f900020017a4003290001e0014d50031f4000f000ccc0032020016000e8700320400100014cf0032a90003000bd500321e000d000cf30032480018000cad0033330008000bcc0032ea000d000dba0033b6001d0046000016ab00060041ea00127c00030041ca0012fc0006003b7c0012d80012003ea000130d0017003e60001a5b0009003ae80015e2001b004138001a890002003f330013d100020046d10017f6000b003f370017f40001003c410013bb0003004325001826000b0042ac00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8977 : Good s t8977 := shift hs t8977 71468289393664 0x5390074e500030014d50057d7000e000bd500583a0019000cf300585e00130045490031a5001a0045a1003202001a0045980032040015003f37003333001a003c410032ea00010043250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8978 : Good s t8978 := shift hs t8978 71468289392640 0x1b30074e500020004e30057e4001c0006390057d700040005390057fa001b0003c100583a00160004c600585e000d000c9f00349f0015000ba400323f000a00153d0031ac000a0016700031920015000e820031a60018000b820031db0005000bf10031f900020017a400329000130014d50031f40009000ccc0032020018000e8700320400110014cf0032a90014000bd500321e0002000cf3003248000c000cad0033330006000bcc0032ea000b000dba0033b6000b0046000016ab00070045490016fc0018003e60001a5b001b003ae80015e20013004138001a8900140045a100139a001800459800139700110042a90017b8000e003f330013d1000b0046d10017f6000b003f370017f4001c003c410013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8979 : Good s t8979 := Bundle.recover ready fiveMask_ok wiredM85R15S0 5 (by decide) t8979 q6446 (by decide +kernel) (by decide +kernel)
lemma q8980 : Good s t8980 := shift hs t8980 71468289425408 0x6390074e500030017a40057d7000e000ccc00583a0019000e8700585e001300456b0031a5001a0049f7003202001a0049ac00320400150042a9003333001a003f330032ea00010046d10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8981 : Good s t8981 := Bundle.recover ready fiveMask_ok wiredM85R28S3 25 (by decide) t8981 q6276 (by decide +kernel) (by decide +kernel)
lemma q8982 : Good s t8982 := Bundle.recover ready fiveMask_ok wiredM85R28S3 30 (by decide) t8982 q6472 (by decide +kernel) (by decide +kernel)
lemma q8983 : Good s t8983 := Bundle.recover ready fiveMask_ok wiredM85R28S3 35 (by decide) t8983 q6278 (by decide +kernel) (by decide +kernel)
lemma q8984 : Good s t8984 := shift hs t8984 71468290408449 0x4de0074e50003000bf10057d7000e000b8c00583a0019000cff00585e00130041e60031a5001a003ae8003202001a0041380032040015003e65003333001a003e450032ea00010045810033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8985 : Good s t8985 := shift hs t8985 71468290408480 0x3dd0074e50003000b820057d7000e000c1c00583a0019000b8c00585e0013003e610031a5001a003e60003202001a003ae800320400150041db003333001a003e650032ea0001003e450033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8986 : Good s t8986 := shift hs t8986 71468290408448 0x1b50074e500080004e30057d700050004be0057fa001c0003dd00583a00090004de00585e0012000d1c00323f00150010cd003192000a000e82003290000f000c740031f40018000b82003202000d000bf1003204001a000dd00032a90007000bbc00321e0005000c670032480002000c1c0033330016000b8c0032ea000d000cff0033b6000d0045dc0016ab0018003e610012d800170041e600130d000f003e600017b80009003ae80013d100130041380017f60013003edc0017f4001b003bc60013bb00130041e000182600140041db00235e0005003e65001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8987 : Good s t8987 := shift hs t8987 71468290408448 0x7e700587b00100004e30057d7000a0004be0057fa00180003dd00583a00170004de00585e000a000f5f00349f0007000d1c00323f00120019390031ac001d00153d0031a800030010cd00319200120012600031cd000900155c0031ba0012000dc70031a60018000d350031a5000d000d2a0031db0019000ec20031f90002000e82003290001e000c740031f4000f000b820032020016000bf10032040010000dd00032a90003000bbc00321e000d000c670032480018000c1c0033330008000b8c0032ea000d000cff0033b6001d0045dc0016ab0006003e4800127c00030041400012fc0006003e610012d800120041e600130d0017004588001a5b00090041bd0015e2001b00457a001a890002003ae80013d100020041380017f6000b003edc0017f40001003bc60013bb00030041e0001826000b0041db00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8988 : Good s t8988 := shift hs t8988 71468290409472 0x4be0074e50003000c740057d7000e000bbc00583a0019000c6700585e00130046bb0031a5001a003b7c003202001a003ea00032040015003edc003333001a003bc60032ea00010041e00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8989 : Good s t8989 := shift hs t8989 71468290441216 0x4e30074e50003000e820057d7000e000b8200583a0019000bf100585e00130041820031a5001a0041ea003202001a0041ca0032040015003e60003333001a003ae80032ea00010041380033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8990 : Good s t8990 := shift hs t8990 71468291457024 0x65b0074e50003000dc70057d7000e000d2a00583a0019000ec200585e001300470f0031a5001a003e48003202001a0041400032040015004588003333001a0041bd0032ea000100457a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8991 : Good s t8991 := shift hs t8991 71468322914305 0x7bd0074e500030011070057d7000e000ec800583a001900139d00585e00130048660031a5001a00459c003202001a0049de00320400150049ea003333001a004a250032ea0001004dc70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8992 : Good s t8992 := shift hs t8992 71468322914336 0x76a0074e50003000e630057d7000e0010ad00583a0019000ec800585e00130047d40031a5001a0049d3003202001a00459c0032040015004da0003333001a0049ea0032ea0001004a250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8993 : Good s t8993 := shift hs t8993 71468322915328 0x7ce0074e500030016700057d7000e00128e00583a001900168500585e0013004ae00031a5001a004804003202001a00480d0032040015004b11003333001a0048600032ea0001004b3d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8994 : Good s t8994 := shift hs t8994 71468322947072 0x7c30074e50003001a1f0057d7000e000e6300583a001900110700585e00130047b70031a5001a004ac7003202001a004af000320400150049d3003333001a00459c0032ea00010049de0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8995 : Good s t8995 := shift hs t8995 71468323962880 0x7e70074e5000300153d0057d7000e00126000583a001900155c00585e00130049890031a5001a0046b3003202001a0046b20032040015004a08003333001a0046df0032ea00010049c40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8996 : Good s t8996 := shift hs t8996 71469329547266 0x4c50074e50003000c5b0057d7000e000c5800583a0019000dc300585e001300408e0031a5001a003dc0003202001a004519003204001500413d003333001a0041080032ea00010048bd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8997 : Good s t8997 := shift hs t8997 71469329547297 0x3cb0074e50003000ba70057d7000e000c8300583a0019000c5800585e0013003a750031a5001a003de7003202001a003dc00032040015004134003333001a00413d0032ea00010041080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8998 : Good s t8998 := shift hs t8998 71469329547328 0x4ac0074e50003000c4e0057d7000e000ddd00583a0019000c8300585e0013003d300031a5001a004123003202001a003de700320400150044c0003333001a0041340032ea000100413d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q8999 : Good s t8999 := shift hs t8999 71469329547296 0x11a0074e500080003b70057d700050004090057fa001c0004ac00583a00090003cb00585e0012000c2c00323f0015000e86003192000a000c85003290000f000bc60031f40018000c4e003202000d000ba7003204001a000d030032a90007000c8400321e0005000bd00032480002000ddd0033330016000c830032ea000d000c580033b6000d003cfe0016ab0018003d300012d80017003a7500130d000f0041230017b80009003de70013d10013003dc00017f6001300415b0017f4001b003e070013bb0013003df500182600140044c000235e0005004134001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9000 : Good s t9000 := shift hs t9000 71469329547296 0x52200587b00100003b70057d7000a0004090057fa00180004ac00583a00170003cb00585e000a000e5000349f0007000c2c00323f0012000e710031ac001d000c200031a80003000e860031920012000d2f0031cd0009000c210031ba0012000b770031a60018000ba20031a5000d000c000031db0019000b7d0031f90002000c85003290001e000bc60031f4000f000c4e0032020016000ba70032040010000d030032a90003000c8400321e000d000bd00032480018000ddd0033330008000c830032ea000d000c580033b6001d003cfe0016ab0006003cbb00127c00030039c20012fc0006003d300012d80012003a7500130d00170040c1001a5b0009003cc50015e2001b003cce001a890002003de70013d10002003dc00017f6000b00415b0017f40001003e070013bb0003003df5001826000b0044c000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells165 : List ℕ := [rawCell10560, rawCell10561, rawCell10562, rawCell10563, rawCell10564, rawCell10565, rawCell10566, rawCell10567, rawCell10568, rawCell10569, rawCell10570, rawCell10571, rawCell10572, rawCell10573, rawCell10574, rawCell10575, rawCell10576, rawCell10577, rawCell10578, rawCell10579, rawCell10580, rawCell10581, rawCell10582, rawCell10583, rawCell10584, rawCell10585, rawCell10586, rawCell10587, rawCell10588, rawCell10589, rawCell10590, rawCell10591, rawCell10592, rawCell10593, rawCell10594, rawCell10595, rawCell10596, rawCell10597, rawCell10598, rawCell10599, rawCell10600, rawCell10601, rawCell10602, rawCell10603, rawCell10604, rawCell10605, rawCell10606, rawCell10607, rawCell10608, rawCell10609, rawCell10610, rawCell10611, rawCell10612, rawCell10613, rawCell10614, rawCell10615, rawCell10616, rawCell10617, rawCell10618, rawCell10619, rawCell10620, rawCell10621, rawCell10622, rawCell10623]
noncomputable def group165 : Short.Bucket s stream stride := ⟨cells165,by decide +kernel,directPush (x:=rawCell10560) (by decide +kernel) q8937 (directPush (x:=rawCell10561) (by decide +kernel) q8938 (directPush (x:=rawCell10562) (by decide +kernel) q8939 (directPush (x:=rawCell10563) (by decide +kernel) q8940 (directPush (x:=rawCell10564) (by decide +kernel) q8941 (directPush (x:=rawCell10565) (by decide +kernel) q8942 (directPush (x:=rawCell10566) (by decide +kernel) q8943 (directPush (x:=rawCell10567) (by decide +kernel) q8944 (directPush (x:=rawCell10568) (by decide +kernel) q8945 (directPush (x:=rawCell10569) (by decide +kernel) q8946 (directPush (x:=rawCell10570) (by decide +kernel) q8947 (directPush (x:=rawCell10571) (by decide +kernel) q8948 (directPush (x:=rawCell10572) (by decide +kernel) q8949 (directPush (x:=rawCell10573) (by decide +kernel) q8950 (directPush (x:=rawCell10574) (by decide +kernel) q8951 (directPush (x:=rawCell10575) (by decide +kernel) q8952 (directPush (x:=rawCell10576) (by decide +kernel) q8953 (directPush (x:=rawCell10577) (by decide +kernel) q8954 (directPush (x:=rawCell10578) (by decide +kernel) q8955 (directPush (x:=rawCell10579) (by decide +kernel) q8956 (directPush (x:=rawCell10580) (by decide +kernel) q8957 (directPush (x:=rawCell10581) (by decide +kernel) q8958 (directPush (x:=rawCell10582) (by decide +kernel) q8959 (directPush (x:=rawCell10583) (by decide +kernel) q8960 (directPush (x:=rawCell10584) (by decide +kernel) q8961 (directPush (x:=rawCell10585) (by decide +kernel) q8962 (directPush (x:=rawCell10586) (by decide +kernel) q8963 (directPush (x:=rawCell10587) (by decide +kernel) q8964 (directPush (x:=rawCell10588) (by decide +kernel) q8965 (directPush (x:=rawCell10589) (by decide +kernel) q8966 (directPush (x:=rawCell10590) (by decide +kernel) q8967 (directPush (x:=rawCell10591) (by decide +kernel) q8968 (directPush (x:=rawCell10592) (by decide +kernel) q8969 (directPush (x:=rawCell10593) (by decide +kernel) q8970 (directPush (x:=rawCell10594) (by decide +kernel) q8971 (directPush (x:=rawCell10595) (by decide +kernel) q8972 (directPush (x:=rawCell10596) (by decide +kernel) q8973 (directPush (x:=rawCell10597) (by decide +kernel) q8974 (directPush (x:=rawCell10598) (by decide +kernel) q8975 (directPush (x:=rawCell10599) (by decide +kernel) q8976 (directPush (x:=rawCell10600) (by decide +kernel) q8977 (directPush (x:=rawCell10601) (by decide +kernel) q8978 (directPush (x:=rawCell10602) (by decide +kernel) q8979 (directPush (x:=rawCell10603) (by decide +kernel) q8980 (directPush (x:=rawCell10604) (by decide +kernel) q8981 (directPush (x:=rawCell10605) (by decide +kernel) q8982 (directPush (x:=rawCell10606) (by decide +kernel) q8983 (directPush (x:=rawCell10607) (by decide +kernel) q8984 (directPush (x:=rawCell10608) (by decide +kernel) q8985 (directPush (x:=rawCell10609) (by decide +kernel) q8986 (directPush (x:=rawCell10610) (by decide +kernel) q8987 (directPush (x:=rawCell10611) (by decide +kernel) q8988 (directPush (x:=rawCell10612) (by decide +kernel) q8989 (directPush (x:=rawCell10613) (by decide +kernel) q8990 (directPush (x:=rawCell10614) (by decide +kernel) q8991 (directPush (x:=rawCell10615) (by decide +kernel) q8992 (directPush (x:=rawCell10616) (by decide +kernel) q8993 (directPush (x:=rawCell10617) (by decide +kernel) q8994 (directPush (x:=rawCell10618) (by decide +kernel) q8995 (directPush (x:=rawCell10619) (by decide +kernel) q8996 (directPush (x:=rawCell10620) (by decide +kernel) q8997 (directPush (x:=rawCell10621) (by decide +kernel) q8998 (directPush (x:=rawCell10622) (by decide +kernel) q8999 (directPush (x:=rawCell10623) (by decide +kernel) q9000 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9001 : Good s t9001 := shift hs t9001 71469329548289 0x4260074e50003000bc40057d7000e000bd000583a0019000c8800585e00130041150031a5001a003b15003202001a0041300032040015003e07003333001a003df50032ea00010044e30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9002 : Good s t9002 := shift hs t9002 71469329548320 0x4090074e50003000bc60057d7000e000c8400583a0019000bd000585e0013003d780031a5001a003dd5003202001a003b15003204001500415b003333001a003e070032ea0001003df50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9003 : Good s t9003 := shift hs t9003 71469329548288 0x17e0074e500080004610057d700050005540057fa001c00040900583a000900042600585e0012000f2900323f00150013f0003192000a00132d003290000f0012dc0031f40018000bc6003202000d000bc4003204001a00161a0032a90007000d0300321e0005000d1f0032480002000c840033330016000bd00032ea000d000c880033b6000d0040070016ab0018003d780012d8001700411500130d000f003dd50017b80009003b150013d100130041300017f6001300466f0017f4001b0042d80013bb001300451a001826001400415b00235e0005003e07001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9004 : Good s t9004 := shift hs t9004 71469329548288 0x58000587b00100004610057d7000a0005540057fa001800040900583a001700042600585e000a00118b00349f0007000f2900323f0012000ca00031ac001d0011450031a800030013f00031920012000e860031cd00090010f30031ba0012000b9f0031a60018000c560031a5000d000ba20031db0019000bbe0031f9000200132d003290001e0012dc0031f4000f000bc60032020016000bc4003204001000161a0032a90003000d0300321e000d000d1f0032480018000c840033330008000bd00032ea000d000c880033b6001d0040070016ab0006003a4c00127c0003003d430012fc0006003d780012d8001200411500130d0017003d30001a5b0009003a750015e2001b00408e001a890002003b150013d100020041300017f6000b00466f0017f400010042d80013bb000300451a001826000b00415b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9005 : Good s t9005 := shift hs t9005 71469329549312 0x5540074e500030012dc0057d7000e000d0300583a0019000d1f00585e00130048810031a5001a004511003202001a004544003204001500466f003333001a0042d80032ea000100451a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9006 : Good s t9006 := Quick.move hs ready readyGate18 t9006 q6438 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9007 : Good s t9007 := shift hs t9007 71469329580033 0x3bf0074e50003000c890057d7000e000ba700583a0019000c5b00585e0013003d430031a5001a003dc6003202001a0044f80032040015003de7003333001a003dc00032ea00010045190033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
