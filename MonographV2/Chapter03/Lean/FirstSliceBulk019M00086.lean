module
public import FirstSliceBulk019M00085
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
noncomputable def rawCell10631 : ℕ := by
  run_tac
    let w := short (thin 10 0xedc018dccae1829721b72cd14dad016c1a7cd6aa0bf069fb9a0be3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9008 : ℕ := Short.expand stream stride rawCell10631
noncomputable def rawCell10632 : ℕ := by
  run_tac
    let w := short (thin 28 0x168010a9a0151840e1db8093bf0241ab2d59e65504494f8619703732b46f65d4084a70fa94a1f128860a5b06dcad18f95a7c906114dabba534f02d812f9ad4d0d209bee35b51c6a60d905017e02bf7341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9009 : ℕ := Short.expand stream stride rawCell10632
noncomputable def rawCell10633 : ℕ := by
  run_tac
    let w := short (thin 40 0x593020a9a0291840c1db8173bf01434329c356592624bd93f946cf32c8552549094b22029701a72b42ae5c8574a20892bd0c32bc6e65b0decb08109461f52b43e25c0c14a80db95a31f2f4f920353fb43a2d68c8a6d49d29abb613493c96b737ed09f35a121a40b7dc682a38d0c1b20582fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9010 : ℕ := Short.expand stream stride rawCell10633
noncomputable def rawCell10634 : ℕ := by
  run_tac
    let w := short (thin 10 0x118401c30cae0fa9721f12ccf220d21941a43882afb8d69471a0836401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9011 : ℕ := Short.expand stream stride rawCell10634
noncomputable def rawCell10635 : ℕ := by
  run_tac
    let w := short (thin 35 0x2d0008e740e2a680446103676e058efc068d0cb50d59549892a99e65a9014b80ab94a15d288224a9c30ca91b997037b2c60425a07d4a20f895830529836e558c7cab3e480e791061b09ad9e4b539bf6a88650610e208816c0e7cd69686902df71ae28e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9012 : ℕ := Short.expand stream stride rawCell10635
noncomputable def rawCell10636 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 7990)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9013 : ℕ := Short.expand stream stride rawCell10636
noncomputable def rawCell10637 : ℕ := by
  run_tac
    let w := short (thin 10 0x15340184494e1b997237b2ccf620d3fec1a7d582a05b069f35a0a1a401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9014 : ℕ := Short.expand stream stride rawCell10637
noncomputable def rawCell10638 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7850)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9015 : ℕ := Short.expand stream stride rawCell10638
noncomputable def rawCell10639 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7852)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9016 : ℕ := Short.expand stream stride rawCell10639
noncomputable def rawCell10640 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 8043)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9017 : ℕ := Short.expand stream stride rawCell10640
noncomputable def rawCell10641 : ℕ := by
  run_tac
    let w := short (thin 10 0xf0c018574ae0b197223d2cea09ad1e4b5a9bf6aad98d69b55a09b0401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9018 : ℕ := Short.expand stream stride rawCell10641
noncomputable def rawCell10642 : ℕ := by
  run_tac
    let w := short (thin 10 0xf3c01855cae1349721632cdb49ad36135a3c96ab590d69b31a0b6ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9019 : ℕ := Short.expand stream stride rawCell10642
noncomputable def rawCell10643 : ℕ := by
  run_tac
    let w := short (thin 28 0x17601073a014e1c0e1e78093c30244512d4752551014af0d39701572b42ba5d0c54a70d694a1e52884d25b058cad11e95a743061b49abd4134f6c2692792d4e6fda9b9bb5b47c6a752ad52b21a2b66341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9020 : ℕ := Short.expand stream stride rawCell10643
noncomputable def rawCell10644 : ℕ := by
  run_tac
    let w := short (thin 40 0x59f02073a028e1c0c1e78173c3014b1929c8a259474cbd4c49463a92c8e9654a7fcb218e9702492b47ce5c90fca220297c1a72bc2ae5b0574b018a9461ad2b43ca5c09a4a80b195a23d2f4e8603382b43a2468cda4d4aa09ab980409a6e6b66d1008f25a14dfb4b7376828f8d0ea55a5d64341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9021 : ℕ := Short.expand stream stride rawCell10644
noncomputable def rawCell10645 : ℕ := by
  run_tac
    let w := short (thin 10 0xe1c01869cae0d69721e52cd23e0d229b5a74a6aae6ed691f1a0d4ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9022 : ℕ := Short.expand stream stride rawCell10645
noncomputable def rawCell10646 : ℕ := by
  run_tac
    let w := short (thin 35 0x2ec0094700e1ce80438703679e058f0c06ac64b52289551d32a87525a8c74b81f394a43f28880a59869ca90ab97015d2c462a5a06b4a20f29582692982c65588f4ab3a180e91f060c020dd373533688288a6d61d29a8b6134e3c969737ed2dcddae23e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9023 : ℕ := Short.expand stream stride rawCell10646
noncomputable def rawCell10647 : ℕ := by
  run_tac
    let w := short (thin 10 0xe74019014ae0ab97215d2ce839ad53fb5aa2d6aad84d68f25a0cdfb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9024 : ℕ := Short.expand stream stride rawCell10647
noncomputable def rawCell10648 : ℕ := by
  run_tac
    let w := short (thin 10 0x1470018c74ae1f397243f2cd2720d382b5aa246aa60106a9b9a09b4401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9025 : ℕ := Short.expand stream stride rawCell10648
noncomputable def rawCell10649 : ℕ := by
  run_tac
    let w := short (thin 10 0x1644019094ae1559726d92cc5f20d4e7b5a33782a51b068bb600b82c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9026 : ℕ := Short.expand stream stride rawCell10649
noncomputable def rawCell10650 : ℕ := by
  run_tac
    let w := short (thin 10 0x1488018aa4ae2639722ab2cc3220d124c1a9cf6aabe7068a3600976c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9027 : ℕ := Short.expand stream stride rawCell10650
noncomputable def rawCell10651 : ℕ := by
  run_tac
    let w := short (thin 10 0x160001b3ccae3ba972c4f2cd0de0d0da41a1a082a90f0686ee00a4fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9028 : ℕ := Short.expand stream stride rawCell10651
noncomputable def rawCell10652 : ℕ := by
  run_tac
    let w := short (thin 10 0x164c01c9fcae1549724252cc57e0d21dc1a47382a49306a73da099bc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9029 : ℕ := Short.expand stream stride rawCell10652
noncomputable def rawCell10653 : ℕ := by
  run_tac
    let w := short (thin 10 0x167c01a624ae3a59729ff2cc6860d52935aa3a6aa39106aa69a08d4401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9030 : ℕ := Short.expand stream stride rawCell10653
noncomputable def rawCell10654 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bc001a144ae446972cf72cd3d60d13341a6da82ac350697da00d63c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9031 : ℕ := Short.expand stream stride rawCell10654
noncomputable def rawCell10655 : ℕ := by
  run_tac
    let w := short (thin 10 0x19c401a04cae62397288d2cd1f60d2c1c1a26682b3f706986a00afb401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9032 : ℕ := Short.expand stream stride rawCell10655
noncomputable def rawCell10656 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bf801c91cae90e9733192cdf060d2a341a56882b05306953e00becc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9033 : ℕ := Short.expand stream stride rawCell10656
noncomputable def rawCell10657 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b840186314e4099728512cd4360d3f4c1a7c982ab0706899a00b6d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9034 : ℕ := Short.expand stream stride rawCell10657
noncomputable def rawCell10658 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c0801beccae7a7972fc92cd79e0d1b5c1a36282ab5b068e1600adc401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9035 : ℕ := Short.expand stream stride rawCell10658
noncomputable def rawCell10659 : ℕ := by
  run_tac
    let w := short (thin 10 0xfe801885cae11a97248f2cdc49ad25035a07182afbed69f91a0a15401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9036 : ℕ := Short.expand stream stride rawCell10659
noncomputable def rawCell10660 : ℕ := by
  run_tac
    let w := short (thin 10 0xbf80184ccae10d9722352cc821ad27635a4a06aafead69f7da0bf2341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9037 : ℕ := Short.expand stream stride rawCell10660
noncomputable def rawCell10661 : ℕ := by
  run_tac
    let w := short (thin 28 0xe2010572014d7c0e1f18092fe0246532d49e2550874af0b29701ef2b42665d267ca712094a1772887da5b086cad11a95a7eed6101dab90434f75c6929d8d4d281a9bcbb5b4d46a69a2d52b29a2bfab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9038 : ℕ := Short.expand stream stride rawCell10661
noncomputable def rawCell10662 : ℕ := by
  run_tac
    let w := short (thin 40 0x46a020572028d7c0c1f18172fe01441b29cca6591284bd0d89464f12c85e25486ecb208697013d2b42ce5c8454a210e97c1652bc3de5b04ccb04cf9462412b42ee5c0fb4a810d95a2352f4fdda31ee34314168c80ed48821abb59b493f36b67e2d093b1a125034b7976829a8d0d345a5d65341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9039 : ℕ := Short.expand stream stride rawCell10662
noncomputable def rawCell10663 : ℕ := by
  run_tac
    let w := short (thin 10 0xdc401874cae0bb9722572ce351ad13c35a8006aa9a8d69345a0833c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9040 : ℕ := Short.expand stream stride rawCell10663
noncomputable def rawCell10664 : ℕ := by
  run_tac
    let w := short (thin 10 0xd7c018594ae1209721772cd621ad250b5a2786aaf2ed69351a0a68b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9041 : ℕ := Short.expand stream stride rawCell10664
noncomputable def rawCell10665 : ℕ := by
  run_tac
    let w := short (thin 28 0x12b0107880153280e1af8093710253272d688a553de4af7ac9701652b43a65d548ca74cf94ab0b2884825b05dcad12b95ad2ad61621abc6a34f4a16924f0d4e001a9a40c1b1d38263a3051e5da2a6a341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9042 : ℕ := Short.expand stream stride rawCell10665
noncomputable def rawCell10666 : ℕ := by
  run_tac
    let w := short (thin 40 0x4790207880293280c1af817371014ab329e64e59075cbd6fc9474452c89e254a884b20c69703072b427a5c8534a27bc97cf592bc2ca5b074cb0a9194699f2b56165c0904a80bb95a2572f5a55a310834341568cb10d4a351aba03b492086b6e24d089e1a140034b4818023a700c74605bcbb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9043 : ℕ := Short.expand stream stride rawCell10666
noncomputable def rawCell10667 : ℕ := by
  run_tac
    let w := short (thin 10 0x132801bd64ae4cf972b0b2cd15e0d143c1a23082a90306874e008e8c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9044 : ℕ := Short.expand stream stride rawCell10667
noncomputable def rawCell10668 : ℕ := by
  run_tac
    let w := short (thin 35 0x256008b400e1e20044ca0366be058dc406aaccb59939541d72aa88a5a8634b809e94a14d289ef259bd64a90b29701d32c6a465a267ca25859582412982ee55895cab69568e8af06101dad9043537126a850f0608c208a50b4e278697000d2d2060e0e9c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9045 : ℕ := Short.expand stream stride rawCell10668
noncomputable def rawCell10669 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 7982)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9046 : ℕ := Short.expand stream stride rawCell10669
noncomputable def rawCell10670 : ℕ := by
  run_tac
    let w := short (thin 10 0xb28018c24ae0999722172cd055ad23a35a09382a9d8d69281a0838c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9047 : ℕ := Short.expand stream stride rawCell10670
noncomputable def rawCell10671 : ℕ := by
  run_tac
    let w := short (thin 10 0xae4018874ae0f79721332cc841ad3a935a4746aaeb8d693b1a0a50341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9048 : ℕ := Short.expand stream stride rawCell10671
noncomputable def rawCell10672 : ℕ := by
  run_tac
    let w := short (thin 28 0x11901095c014f100e15c8092ca02439b2d5bf25554ccaf7bc97021d2b46125d3d64a70b294a1d32883de5b04ccad10b95a2b5060841aba0ab4f7526928e8d4c24e09a50b5b2786a7000d51d71a2a76341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9049 : ℕ := Short.expand stream stride rawCell10672
noncomputable def rawCell10673 : ℕ := by
  run_tac
    let w := short (thin 40 0x46b02095c028f100c15c8172ca01421129c7365913bcbd988946df92c83625487ecb24fd97018d2b421a5c844ca2a9997cf792bc43a5b0c24b07ac9461652b43a65c07bca809995a2172f456a033fc3437b368c420d49055ab9ee3491416b6c80d091d1a1049c0b4a16824f0d0e001a5bae341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9050 : ℕ := Short.expand stream stride rawCell10673
noncomputable def rawCell10674 : ℕ := by
  run_tac
    let w := short (thin 10 0xf1001bde4ae0b29721d32cc2d60d064c1a0e582a942d689e1a0c00341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9051 : ℕ := Short.expand stream stride rawCell10674
noncomputable def rawCell10675 : ℕ := by
  run_tac
    let w := short (thin 35 0x232008b240e2570043c4036572058b28068844b51cd9544ef2a9bf25aa7ecb808694a11328aa6659bde4a910e9703092c5eb25a0594a20e99581ef29826655885cab15a80e16b060f71ad8a0b536406a819306039608ba934e47469612702d285ae13c341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9052 : ℕ := Short.expand stream stride rawCell10675
noncomputable def rawCell10676 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 7990)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9053 : ℕ := Short.expand stream stride rawCell10676
noncomputable def rawCell10677 : ℕ := by
  run_tac
    let w := short (thin 10 0x12b801d4ccae10e9723092cc70e0d245c1a46582aea4d691d1a0849c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9054 : ℕ := Short.expand stream stride rawCell10677
noncomputable def rawCell10678 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7886)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9055 : ℕ := Short.expand stream stride rawCell10678
noncomputable def rawCell10679 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7887)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9056 : ℕ := Short.expand stream stride rawCell10679
noncomputable def rawCell10680 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7888)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9057 : ℕ := Short.expand stream stride rawCell10680
noncomputable def rawCell10681 : ℕ := by
  run_tac
    let w := short (thin 10 0xba4018434ae0b39721152ccf65ad1ee35a1416aad66d68fcda09f8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9058 : ℕ := Short.expand stream stride rawCell10681
noncomputable def rawCell10682 : ℕ := by
  run_tac
    let w := short (thin 40 0x464020592028b400c17481730301464129d38259365cbd2779461d72c8942549324b210a9701792b44d65c8a14a24fd97c18d2bc21a5b044cb018394613d2b429a5c059ca808a95a15f2f40ba031fbb4369c68c7b2d49cf1abcf8b496e86b741ed08505a132034b407682410d0dc49a5b59b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9059 : ℕ := Short.expand stream stride rawCell10682
noncomputable def rawCell10683 : ℕ := by
  run_tac
    let w := short (thin 10 0xb40018634ae09e97214d2cc4760d10835a4156aa80ed68821a0b89341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9060 : ℕ := Short.expand stream stride rawCell10683
noncomputable def rawCell10684 : ℕ := by
  run_tac
    let w := short (thin 35 0x2720091340e1648042d00365d2058c0c069904b54e0954d972a83ae5a8854b813594a2852893f6598634a90869701132c460e5a04f4a20a695816729822a55857cab02e80e23b0627c5adb74353a0f6a8420d61055a89ee34e141696c80d2d01dae104341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9061 : ℕ := Short.expand stream stride rawCell10684
noncomputable def rawCell10685 : ℕ := by
  run_tac
    let w := short (thin 10 0xb2401a7ecae0869721132cda55ad3fc35a7b36aa7b8d68505a0b20341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9062 : ℕ := Short.expand stream stride rawCell10685
noncomputable def rawCell10686 : ℕ := by
  run_tac
    let w := short (thin 10 0x1134018854ae1359722852cc64a0d1fbb5a69c6ab3e2d69ba1a0d07b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9063 : ℕ := Short.expand stream stride rawCell10686
noncomputable def rawCell10687 : ℕ := by
  run_tac
    let w := short (thin 10 0x12540187ecae0dd97230f2ce4c5ad366b5aa966ab44ad6a889a09d8c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9064 : ℕ := Short.expand stream stride rawCell10687
noncomputable def rawCell10688 : ℕ := by
  run_tac
    let w := short (thin 10 0x11a80186c4ae1789721bb2ce2d1ad51db5a6cd6aa66106a895a0d11341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9065 : ℕ := Short.expand stream stride rawCell10688
noncomputable def rawCell10689 : ℕ := by
  run_tac
    let w := short (thin 28 0x1ea0108d60151e40e235009495024304554b8ca54c44af6fc9701b12b43f65d5114a727894aa212885e25b06ecad18795a3350622d1abc98b4fa3b692d9ad4ea59a9871c1b9ad6a61df050cc202d12b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9066 : ℕ := Short.expand stream stride rawCell10689
noncomputable def rawCell10690 : ℕ := by
  run_tac
    let w := short (thin 40 0x8fd0208d60291e40c23501749501556529c608a916715d2d42865c6548b70a49771522779701d72b49425c9324a298897cdf92bc3625b07ecb0a229464f12b54425c0bc4a80dd95a30f2f466a032d4b4356268d168d4a4c5abbca3495706b6f68d09b35a154b34b0e380335ad0c3be05998401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9067 : ℕ := Short.expand stream stride rawCell10690
noncomputable def rawCell10691 : ℕ := by
  run_tac
    let w := short (thin 10 0x11e401b7e4ae278972a212cc62e0d530b5aa646aa1c706a6b5a0877c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9068 : ℕ := Short.expand stream stride rawCell10691
noncomputable def rawCell10692 : ℕ := by
  run_tac
    let w := short (thin 35 0x3d40091900e2358044790368d405925406d594b518229459c528b8caa93bcb825094a4c928a62259b7e4a90d89701fb2c688a5a13c4a25109582f1298376558c3cab19a80e317061e51adab83537b46a94c2d62991a8d1db4e6cd69752cd2c38e0e4d6b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9069 : ℕ := Short.expand stream stride rawCell10692
noncomputable def rawCell10693 : ℕ := by
  run_tac
    let w := short (thin 10 0x11ac01cc44ae0d89721fb2ce8adad0f9c1a17d82b476d69b35a0d4b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9070 : ℕ := Short.expand stream stride rawCell10693
noncomputable def rawCell10694 : ℕ := by
  run_tac
    let w := short (thin 10 0x11900193bcae2509724c92cdd11ad2d4b5a5626aaf28d695c1a0bda341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9071 : ℕ := Short.expand stream stride rawCell10694
noncomputable def rawCell10695 : ℕ := by
  run_tac
    let w := short (thin 10 0x122c0186fcae0d79722ed2ce259ad2dfb5a9a46ab200d6a335a0969401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9072 : ℕ := Short.expand stream stride rawCell10695
noncomputable def rawCell10696 : ℕ := by
  run_tac
    let w := short (thin 10 0x11480186acae1609721af2cde41ad48635a5bf6aa2db06a401a0c66b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9073 : ℕ := Short.expand stream stride rawCell10696
noncomputable def rawCell10697 : ℕ := by
  run_tac
    let w := short (thin 28 0x2130108b80151e00e22900948b0241825566aa553cfcaf5849701ab2b437e5d415ca745d94a8cb2885825b06bcad17695a14b061e41abc4b34f90c692b7ed4e691a9814c1b8f96a60b70505b602c80341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9074 : ℕ := Short.expand stream stride rawCell10697
noncomputable def rawCell10698 : ℕ := by
  run_tac
    let w := short (thin 40 0x7450208b80291e00c22901748b0153ef29c304a94e4cbd9149473552ca4b654ca8cb221d97018f2b48a25c90e4a279f97cb092bc3565b06fcb082b9468bb2b51965c0b04a80d795a2ed2f4296032793434a568cf20d4a259abb573495036b6d5ad096fda14d234b0298031f2d0c16e058b6c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9075 : ℕ := Short.expand stream stride rawCell10698
noncomputable def rawCell10699 : ℕ := by
  run_tac
    let w := short (thin 10 0x11e001ac24ae45d9728cb2cc32a0d4d8b5a9986aa05306a3e5a082dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9076 : ℕ := Short.expand stream stride rawCell10699
noncomputable def rawCell10700 : ℕ := by
  run_tac
    let w := short (thin 10 0x117001bcfcae0d59721bf2ce511ad056c1a07582b218d696fda0cd2341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9077 : ℕ := Short.expand stream stride rawCell10700
noncomputable def rawCell10701 : ℕ := by
  run_tac
    let w := short (thin 10 0x11f80190ecae2289724392cda75ad27935a4a56aad5cd6940da0b56b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9078 : ℕ := Short.expand stream stride rawCell10701
noncomputable def rawCell10702 : ℕ := by
  run_tac
    let w := short (thin 10 0x16d0018f54ae1e49727152cc7320d47135a24782a30f06851200aff401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9079 : ℕ := Short.expand stream stride rawCell10702
noncomputable def rawCell10703 : ℕ := by
  run_tac
    let w := short (thin 10 0x1650018e6cae3299723c92cc2ba0d08041a8e26aa9cd06861e008a2401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9080 : ℕ := Short.expand stream stride rawCell10703
noncomputable def rawCell10704 : ℕ := by
  run_tac
    let w := short (thin 28 0x30c010bec015e700e2ca0095b4024b3a554ea4a51a614f1a42b039b2b47aa5d25194799394b3d7288ca65b0f24ad38a95aa5b0602ba0b8e640f1008131c4d4c91e09a4941b30c82695d05139a028c3c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9081 : ℕ := Short.expand stream stride rawCell10704
noncomputable def rawCell10705 : ℕ := by
  run_tac
    let w := short (thin 40 0x87b020bec029e700c2ca0175b40145d051d674a911a95d263286752548608a48a19525a29704712b53825ca71ca234c2bc34853c7365b0f54b04a32873272b67ae5c194ca81e495a7152f54b6034843438f268c15d0487320bd0fb498286b74a6d0a389a1123c0b49280261900d2ba05a73401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9082 : ℕ := Short.expand stream stride rawCell10705
noncomputable def rawCell10706 : ℕ := by
  run_tac
    let w := short (thin 10 0x1e70018d214e9939733d72cd17a0d17bc1a35482a925068c3200a57401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9083 : ℕ := Short.expand stream stride rawCell10706
noncomputable def rawCell10707 : ℕ := by
  run_tac
    let w := short (thin 35 0x6180096d40e2fb00479c036b280596d00697415559d29446a528ea4aaad14b84e094a9c7288d30a98d21491cd9703d52c528caa4c9ca29eb958653298792559c54ab52d80e8bd06287dadc14353a536a85ef060d520888040e8e269648f02d24a0e186401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9084 : ℕ := Short.expand stream stride rawCell10707
noncomputable def rawCell10708 : ℕ := by
  run_tac
    let w := short (thin 10 0x17d8019a614e1cd9723d52cca5a0d22fc1a45882a20106a389a0923c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9085 : ℕ := Short.expand stream stride rawCell10708
noncomputable def rawCell10709 : ℕ := by
  run_tac
    let w := short (thin 10 0x16d401ad14ae4e09729c72ce945ad48435a8f26ab43ed6a0a1a0d29b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9086 : ℕ := Short.expand stream stride rawCell10709
noncomputable def rawCell10710 : ℕ := by
  run_tac
    let w := short (thin 10 0x19a4019674ae24a972a0b2ce375ad2fdb5a2d382b2d8d6a5fda0b32401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9087 : ℕ := Short.expand stream stride rawCell10710
noncomputable def rawCell10711 : ℕ := by
  run_tac
    let w := short (thin 10 0x13bc01888cae2449724952ccb65ad2fbb5a5fb6ab296d6a5b1a0cbfb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9088 : ℕ := Short.expand stream stride rawCell10711
noncomputable def rawCell10712 : ℕ := by
  run_tac
    let w := short (thin 10 0x1710018fd4ae4369724892cd521ad46b35a5f76aa45906a52da0cb6341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9089 : ℕ := Short.expand stream stride rawCell10712
noncomputable def rawCell10713 : ℕ := by
  run_tac
    let w := short (thin 28 0x2030108fa0154ec0e2e20094ef02441b2d544655128caf13d9703f52b44465d1aa4a727c94a2cf2890da5b1224ad24a95aceed61521ab96cb4f8d6692beed4d7eda9cee35b6936a6d1ad508b202ca5b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9090 : ℕ := Short.expand stream stride rawCell10713
noncomputable def rawCell10714 : ℕ := by
  run_tac
    let w := short (thin 40 0x6380208fa0294ec0c2e20174ef014d5329c83659249cbd1d3946a232c8db654901cb20c597023f2b46225c8774a225197c27b2bc7ea5b088cb03549464f92b459e5c21b4a824495a4952f59dda328c34325b68ca90d48b65abc34b4952f6b6a58d097dda12fdb4b9dc682d26d0da35a5916401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9091 : ℕ := Short.expand stream stride rawCell10714
noncomputable def rawCell10715 : ℕ := by
  run_tac
    let w := short (thin 10 0x1584018bdcae1679725c32ce6f5ad1e335a9d66aad26d69a35a0977401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9092 : ℕ := Short.expand stream stride rawCell10715
noncomputable def rawCell10716 : ℕ := by
  run_tac
    let w := short (thin 10 0x14ec0189ecae27c9722cf2cd951ad33fb5a3c66ab3b8d69a4da0b46b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9093 : ℕ := Short.expand stream stride rawCell10716
noncomputable def rawCell10717 : ℕ := by
  run_tac
    let w := short (thin 28 0x254010ab0015a6c0e29d809561024ab32d4070a54bccafa0197027b2b45ee5d11a14735494a6e32889f25b0b3cad2e195b0f4d61951abcdeb4f67f69278cd4e759a9a0641b09482658f052771a2b49b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9094 : ℕ := Short.expand stream stride rawCell10717
noncomputable def rawCell10718 : ℕ := by
  run_tac
    let w := short (thin 40 0x624020ab0029a6c0c29d81756101401a51d5665912b4bd7a894603854944654bed4b214a9705392b447e5c8b6ca297997d4032bc4f65b0bdcb02342866a92b4dc65c13e4a816795a5c32f61e9a319734357f68cca8d4a6f5abaa43492d96b71bad08f19a14eb34b40c80212900cb1e05cee341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9095 : ℕ := Short.expand stream stride rawCell10718
noncomputable def rawCell10719 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a6c01d00cae3549726e32cd70e0d11fc1a29782a81906825200963c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9096 : ℕ := Short.expand stream stride rawCell10719
noncomputable def rawCell10720 : ℕ := by
  run_tac
    let w := short (thin 35 0x4a80093b40e2ac00469b036a76059584068069555599544ad2a8070aa8a54b811f94a2db28a5e659d00ca913d9702f72c48d0aa1aa4a23719584f929859e55970cab87a68eb87061521ad96cb538dd6a847f060a5e08b3fb4e3c66973acd2d0320e04a401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9097 : ℕ := Short.expand stream stride rawCell10720
noncomputable def rawCell10721 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 7982)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9098 : ℕ := Short.expand stream stride rawCell10721
noncomputable def rawCell10722 : ℕ := by
  run_tac
    let w := short (thin 10 0x1340019574ae11197259d2cd5fdad32bb5a2c682abeed697eda0969c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9099 : ℕ := Short.expand stream stride rawCell10722
noncomputable def rawCell10723 : ℕ := by
  run_tac
    let w := short (thin 10 0x11f401928cae1fa9722232cccb9ad4c1b5a6576ab1acd697dda0afdb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9100 : ℕ := Short.expand stream stride rawCell10723
noncomputable def rawCell10724 : ℕ := by
  run_tac
    let w := short (thin 28 0x24c010cdc0155600e23e8094d00242112d5ea2550e014f9799704a32b4aba5d500ca713d94a2f72887ea5b088cad2ce95a3d9060cb9ababfb4f983692caed4cb1a09b3fb5b3c66a73acd52359a2afbb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9101 : ℕ := Short.expand stream stride rawCell10724
noncomputable def rawCell10725 : ℕ := by
  run_tac
    let w := short (thin 40 0x5fe020cdc0295600c23e8174d00146d529c42259292cbda60946f512c874e5492bcb22c99702952b43165c8744a21c02bd2f32bc9465b1574b0a0194627b2b45ee5c0fd4a811195a59d2f47b20343db4388168c65cd495fdaba8c34925b6b70bad0995da116340b67f68278cd0e759a5c6b341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9102 : ℕ := Short.expand stream stride rawCell10725
noncomputable def rawCell10726 : ℕ := by
  run_tac
    let w := short (thin 10 0x156001cbccae13d9722f72cc6320d0f841a26282acfed68f19a0ceb341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9103 : ℕ := Short.expand stream stride rawCell10726
noncomputable def rawCell10727 : ℕ := by
  run_tac
    let w := short (thin 35 0x4980092d80e3370045580368fa059340069b54b5108954a4b2a9ea25a964cb80c594a1d1288700a9cbcca925197055d2c68065a09eca217b9583f5298446559674ab1ec80e319061461ad92db5385d6a83e106098a08cc1b4e65769658d02d9fdae1e3341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9104 : ℕ := Short.expand stream stride rawCell10727
noncomputable def rawCell10728 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 7990)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9105 : ℕ := Short.expand stream stride rawCell10728
noncomputable def rawCell10729 : ℕ := by
  run_tac
    let w := short (thin 10 0x19b8018e014e25197255d2cc6d60d2e041a5a582b306d6995da0963401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9106 : ℕ := Short.expand stream stride rawCell10729
noncomputable def rawCell10730 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7932)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9107 : ℕ := Short.expand stream stride rawCell10730
noncomputable def rawCell10731 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7933)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9108 : ℕ := Short.expand stream stride rawCell10731
noncomputable def rawCell10732 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath28 (← fetch 7934)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9109 : ℕ := Short.expand stream stride rawCell10732
noncomputable def rawCell10733 : ℕ := by
  run_tac
    let w := short (thin 10 0x13fc018744ae0ee9723db2ce7b1ad12db5a85d6aaa5ed694b1a092b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9110 : ℕ := Short.expand stream stride rawCell10733
noncomputable def rawCell10734 : ℕ := by
  run_tac
    let w := short (thin 10 0x12e001862cae1889721dd2cd679ad28c35a25b6ab0d2d694bda0a96341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9111 : ℕ := Short.expand stream stride rawCell10734
noncomputable def rawCell10735 : ℕ := by
  run_tac
    let w := short (thin 28 0x27701096c0153b40e25c0094ff0246412d495a55164caf14a97018b2b43a25d14e4a711f94a2db2886225b0774ad1ed95a69d061679abcf634f5186924b6d4e175a9aa435b2d96a71bad521a5a2a97b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9112 : ℕ := Short.expand stream stride rawCell10735
noncomputable def rawCell10736 : ℕ := by
  run_tac
    let w := short (thin 10 0x13b4018a54ae11f9722db2ccbbe0d19735a57f6aaa90d68b65a0c6eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9113 : ℕ := Short.expand stream stride rawCell10736
noncomputable def rawCell10737 : ℕ := by
  run_tac
    let w := short (thin 35 0x4ee0099ac0e25b0044ed0369700593fc06c1dcb532095404e52895a5a93f4b851e94aa6d288b26598a54a90c59701d12c4a725a08fca216d9583112983ba558f6cab34e80e5df06073a0dcb2b5319982865cd615fda8a8c34e25b6970bad2d521ae16cb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9114 : ℕ := Short.expand stream stride rawCell10737
noncomputable def rawCell10738 : ℕ := by
  run_tac
    let w := short (thin 10 0x12d801964cae0c59721d12ce1e9ad43db5a8816aaa30d6896da0c2eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9115 : ℕ := Short.expand stream stride rawCell10738
noncomputable def rawCell10739 : ℕ := by
  run_tac
    let w := short (thin 10 0x19ac0193f4ae51e972a6d2cd38a0d33bb5a8ef6aa39d06a595a08ccc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9116 : ℕ := Short.expand stream stride rawCell10739
noncomputable def rawCell10740 : ℕ := by
  run_tac
    let w := short (thin 10 0x192c0192bcae20397282f2ce961ad32eb5a0c382b3bad6a7b5a0a44401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9117 : ℕ := Short.expand stream stride rawCell10740
noncomputable def rawCell10741 : ℕ := by
  run_tac
    let w := short (thin 10 0x18e0018e9cae36d9724072ce095ad4ef35a65d6aa5ad06a775a0cf6b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9118 : ℕ := Short.expand stream stride rawCell10741
noncomputable def rawCell10742 : ℕ := by
  run_tac
    let w := short (thin 28 0x33a010bfc0158900e31c00964b0255652d57fca55304af7a89703a72b495e5d00e14751194afb5288db65b101cad41795a55b062095abd2c34f9de692cbad4c30e09907c1bab56a6479050b5a02ceeb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9119 : ℕ := Short.expand stream stride rawCell10742
noncomputable def rawCell10743 : ℕ := by
  run_tac
    let w := short (thin 40 0xa6d020bfc0298900c31c01764b0147e651eaca592e015d571286bfe549940a4b469525259704ad2b524e5ca9eca2a6097cf512bc74e5b12bcb001c286a232b5f6a5c1b6ca820395a82f2f4ab60337fb4370168d04ad4a961abca9b4972d6b72eed09975a1061c0b20f80356ad0c8f20596b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9120 : ℕ := Short.expand stream stride rawCell10743
noncomputable def rawCell10744 : ℕ := by
  run_tac
    let w := short (thin 10 0x189001bd44ae511972fb52cc7820d54c35aa866aa41f06aad5a091e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9121 : ℕ := Short.expand stream stride rawCell10744
noncomputable def rawCell10745 : ℕ := by
  run_tac
    let w := short (thin 35 0x6740099180e2ff004624036c7005992c069f9955ab2954b805297fcaaa92cb849394aa7b28a98259bd44a91d39704af2c4070aa288ca27da9586db29880e55a0bcab2ad80e3c106254dadb96b539776a9530d62a19a8cef34e65d69618702c83e0e55ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9122 : ℕ := Short.expand stream stride rawCell10745
noncomputable def rawCell10746 : ℕ := by
  run_tac
    let w := short (thin 10 0x17f801d304ae1d39724af2ce8f9ad0e041a1e282b3bcd69975a0861c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9123 : ℕ := Short.expand stream stride rawCell10746
noncomputable def rawCell10747 : ℕ := by
  run_tac
    let w := short (thin 10 0x191801a92cae493972a7b2ce43dad37fb5a7016ab2a6d69cb5a0cbbb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9124 : ℕ := Short.expand stream stride rawCell10747
noncomputable def rawCell10748 : ℕ := by
  run_tac
    let w := short (thin 10 0x29b401ab894e6502b2d1a54e70a0d4f5c1aa0782a1142ea8ce008550a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9125 : ℕ := Short.expand stream stride rawCell10748
noncomputable def rawCell10749 : ℕ := by
  run_tac
    let w := short (thin 10 0x181c018e14ae1e79725e72ce685ad2e835a02682b16ed6a3cda0a08401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9126 : ℕ := Short.expand stream stride rawCell10749
noncomputable def rawCell10750 : ℕ := by
  run_tac
    let w := short (thin 10 0x1720018d0cae3849723cf2cddc9ad46235a5d06aa2af06a2dda0c79b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9127 : ℕ := Short.expand stream stride rawCell10750
noncomputable def rawCell10751 : ℕ := by
  run_tac
    let w := short (thin 28 0x34d010bf40157980e2e40096070253ef2d45b8a5493caf6b19703432b470a5d4b74a76bf94ad8b288e125b0f3cad2f395a431061dc9abcd0b4f8c4692ba0d4c09a09891c1b9c86a629b05055e02c5bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9128 : ℕ := Short.expand stream stride rawCell10751
noncomputable def rawCell10752 : ℕ := by
  run_tac
    let w := short (thin 40 0x90d020bf40297980c2e401760701494451e7de5915095d0c42862dc548750a49311524529703452b56325ca5bca292797cd632bc6865b0e14b096e946d7f2b5b165c1c24a81e795a5e72f48620332b34365168cee4d4a685abc2134963b6b715cd09741a101340b123803390d0c536058abc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9129 : ℕ := Short.expand stream stride rawCell10752
noncomputable def rawCell10753 : ℕ := by
  run_tac
    let w := short (thin 10 0x179801b58cae6bf972d8b2cc32e0d4e035a9cd6aa24706a721a08a6c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9130 : ℕ := Short.expand stream stride rawCell10753
noncomputable def rawCell10754 : ℕ := by
  run_tac
    let w := short (thin 35 0x69a0098300e2fd0045e6036b9005981c06a511559f79545425285b8aaa294b858c94a96f28a49e59b58ca91a19703852c65ba5a35fca26c595870929879e55979cab21880e197062109adb1db538ae6a9380d62735a8c6234e5d069604d02c48e0e4e4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9131 : ℕ := Short.expand stream stride rawCell10754
noncomputable def rawCell10755 : ℕ := by
  run_tac
    let w := short (thin 10 0x17e801c93cae1a19723852ce561ad080c1a0c482b188d69741a0813401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9132 : ℕ := Short.expand stream stride rawCell10755
noncomputable def rawCell10756 : ℕ := by
  run_tac
    let w := short (thin 10 0x183001a294ae58c97296f2ce129ad32b35a6516ab084d698eda0c57341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9133 : ℕ := Short.expand stream stride rawCell10756
noncomputable def rawCell10757 : ℕ := by
  run_tac
    let w := short (thin 10 0x24340186214e1d42b24c454cffe0d21f41a45982ab7906929a00ad7401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9134 : ℕ := Short.expand stream stride rawCell10757
noncomputable def rawCell10758 : ℕ := by
  run_tac
    let w := short (thin 10 0x271c01ac014e40e2b2c1254dc760d3b2c1a79782b33f069f1600cc5401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9135 : ℕ := Short.expand stream stride rawCell10758
noncomputable def rawCell10759 : ℕ := by
  run_tac
    let w := short (thin 10 0x159c0188dcae12f9724652ce035ad1fab5a9626aaddcd69b7da090fc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9136 : ℕ := Short.expand stream stride rawCell10759
noncomputable def rawCell10760 : ℕ := by
  run_tac
    let w := short (thin 10 0x151c018844ae20d97225f2cd7adad35eb5a3f56ab44cd69bb9a0b6fb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9137 : ℕ := Short.expand stream stride rawCell10760
noncomputable def rawCell10761 : ℕ := by
  run_tac
    let w := short (thin 28 0x35c010a620155cc0e2a38095670245d0554248a54ffcaf7249702112b446e5d5234a755994ab9b2888365b097cad23295a09b0617adabc06b4f6bd6927ead4e589a9d2635b82a6a7566d52899a2b77341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9138 : ℕ := Short.expand stream stride rawCell10761
noncomputable def rawCell10762 : ℕ := by
  run_tac
    let w := short (thin 40 0x898020a620295cc0c2a38175670143c451cba0a901f95d03128612454aaca548159522ff97024f2b4c825c996ca29ff97ce492bc4225b08dcb0a46946ab32b57365c106ca812f95a4652f41360321934341f68cbd6d4a035abb1bb4943e6b6bded08fd5a14b134ba4c683054d0eacda5d13341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9139 : ℕ := Short.expand stream stride rawCell10762
noncomputable def rawCell10763 : ℕ := by
  run_tac
    let w := short (thin 10 0x15cc01b924ae559972b9b2cc15e0d46bb5a8ce6ab498d6a0a9a0d59b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9140 : ℕ := Short.expand stream stride rawCell10763
noncomputable def rawCell10764 : ℕ := by
  run_tac
    let w := short (thin 35 0x6b80095440e298804573036a8e05959c068f11552e829407e528248aa97fcb832094a65b28a7fe59b924a91089702372c691a5a2acca25cd95841b2984be559194ab04d80e0af0618ddada1f3535ef6a91aed62339a8b5eb4e3f56972c4d2e931ae415341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9141 : ℕ := Short.expand stream stride rawCell10764
noncomputable def rawCell10765 : ℕ := by
  run_tac
    let w := short (thin 10 0x14c401cffcae1089722372ce261ad01841a02a82ad7ad68fd5a0cb1341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9142 : ℕ := Short.expand stream stride rawCell10765
noncomputable def rawCell10766 : ℕ := by
  run_tac
    let w := short (thin 10 0x15440197fcae32097265b2cd86dad21935a41f6aac6ed690f9a0af7b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9143 : ℕ := Short.expand stream stride rawCell10766
noncomputable def rawCell10767 : ℕ := by
  run_tac
    let w := short (thin 10 0x22600181894eab297205654c9020d138c1a2ab82a84f068a9e00a12401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9144 : ℕ := Short.expand stream stride rawCell10767
noncomputable def rawCell10768 : ℕ := by
  run_tac
    let w := short (thin 10 0x21980189994e9f797223a54c4b20d09e41a14882a6b906865e00988c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9145 : ℕ := Short.expand stream stride rawCell10768
noncomputable def rawCell10769 : ℕ := by
  run_tac
    let w := short (thin 10 0x252401a7214e2e82b288454d39e0d283c1a50e82ad4b0693fe00b4ec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9146 : ℕ := Short.expand stream stride rawCell10769
noncomputable def rawCell10770 : ℕ := by
  run_tac
    let w := short (thin 10 0x1db4019bdcae45b972c012cc7f20d3a9b5a1a382a03106ab11a0ab4c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9147 : ℕ := Short.expand stream stride rawCell10770
noncomputable def rawCell10771 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d48019b54ae6a99728b72ce519ad54eb5a7536aa70306806200d62341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9148 : ℕ := Short.expand stream stride rawCell10771
noncomputable def rawCell10772 : ℕ := by
  run_tac
    let w := short (thin 28 0x4c9010e14015d000e3a900976d0243c455567ca510b14fa409706d52b4dee5d13e14700d28b4a5289aa65b22dcad60095a85d062519ab8fe40fa9d692ea6d4c68e0998f41b0b2826697050e060280c401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9149 : ℕ := Short.expand stream stride rawCell10772
noncomputable def rawCell10773 : ℕ := by
  run_tac
    let w := short (thin 40 0xa1b020e14029d000c3a901776d0150c651c788a92fd15d392286b3e548fcca4a6e15276c9709452b60ee5cc76ca22162bd4812bcdaa5b1bdcb027c28601a53694a5c354ca845b95ac012f50ba033f7b437fa68d28cd487f20bd173498106b620f009d4da10d1c0b31e80216500cd2e059c0c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9150 : ℕ := Short.expand stream stride rawCell10773
noncomputable def rawCell10774 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d0001d204ae00d2b34a52cd24e0d04ec1a08882a63d0682ca009a5c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
noncomputable def t9151 : ℕ := Short.expand stream stride rawCell10774
private noncomputable def wireM86R28S0 : ℕ × ℕ := ⟨(t6306 + ((t6308 + ((t6495 + ((t6342 + ((t6343 + ((t6344 + ((t6388 + ((t6389 + ((t6390 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)), (t9015 + ((t9016 + ((t9017 + ((t9055 + ((t9056 + ((t9057 + ((t9107 + ((t9108 + ((t9109 + (0 <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5)) <<< 5))⟩

private theorem wiredM86R28S0 : Bundle.Follows s 35184372088832 wireM86R28S0.1 wireM86R28S0.2 :=
  Bundle.follow readyGate28 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM86R21S0 : ℕ × ℕ := ⟨(t6438 + ((t6446 + (0 <<< 5)) <<< 5)), (t9046 + ((t9053 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM86R21S0 : Bundle.Follows s 34359738368 wireM86R21S0.1 wireM86R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

private noncomputable def wireM86R24S0 : ℕ × ℕ := ⟨(t6438 + ((t6446 + (0 <<< 5)) <<< 5)), (t9098 + ((t9105 + (0 <<< 5)) <<< 5))⟩

private theorem wiredM86R24S0 : Bundle.Follows s 1099511627776 wireM86R24S0.1 wireM86R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

lemma q9008 : Good s t9008 := shift hs t9008 71469329580064 0x3b70074e50003000c850057d7000e000c4e00583a0019000ba700585e0013003a4c0031a5001a0040f1003202001a003dc60032040015004123003333001a003de70032ea0001003dc00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9009 : Good s t9009 := shift hs t9009 71469329580032 0x1680074e5000800054d0057d700050004610057fa001c0003b700583a00090003bf00585e0012000ba100323f0015001145003192000a001620003290000f00132d0031f40018000c85003202000d000c89003204001a0012dc0032a90007000bc600321e0005000bc40032480002000c4e0033330016000ba70032ea000d000c5b0033b6000d0044a80016ab0018003a4c0012d80017003d4300130d000f0040f10017b80009003dc60013d100130044f80017f60013003dd50017f4001b003b150013bb0013004130001826001400412300235e0005003de7001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9010 : Good s t9010 := shift hs t9010 71469329580032 0x59300587b001000054d0057d7000a0004610057fa00180003b700583a00170003bf00585e000a000c6d00349f0007000ba100323f0012000f900031ac001d00140b0031a800030011450031920012000c200031cd0009000cde0031ba0012000cce0031a60018000b9f0031a5000d000b770031db0019000b7a0031f90002001620003290001e00132d0031f4000f000c850032020016000c8900320400100012dc0032a90003000bc600321e000d000bc40032480018000c4e0033330008000ba70032ea000d000c5b0033b6001d0044a80016ab000600407800127c00030040260012fc0006003a4c0012d80012003d4300130d0017003cbb001a5b00090039c20015e2001b003fb8001a890002003dc60013d100020044f80017f6000b003dd50017f40001003b150013bb0003004130001826000b00412300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9011 : Good s t9011 := shift hs t9011 71469329581056 0x4610074e5000300132d0057d7000e000bc600583a0019000bc400585e001300448c0031a5001a0044f6003202001a0044fc0032040015003dd5003333001a003b150032ea00010041300033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9012 : Good s t9012 := shift hs t9012 71469329580032 0x1680074e5000200039d0057e4001c00054d0057d700040004610057fa001b0003b700583a00160003bf00585e000d000c6d00349f0015000ba100323f000a000f900031ac000a0011450031920015000cce0031a60018000b770031db0005000b7a0031f90002001620003290001300132d0031f40009000c850032020018000c8900320400110012dc0032a90014000bc600321e0002000bc4003248000c000c4e0033330006000ba70032ea000b000c5b0033b6000b0044a80016ab000700448c0016fc0018003cbb001a5b001b0039c20015e20013003fb8001a8900140044f600139a00180044fc00139700110040f10017b8000e003dc60013d1000b0044f80017f6000b003dd50017f4001c003b150013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9013 : Good s t9013 := Quick.move hs ready readyGate18 t9013 q6446 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9014 : Good s t9014 := shift hs t9014 71469329612800 0x54d0074e500030016200057d7000e000c8500583a0019000c8900585e001300449c0031a5001a0048c1003202001a00489900320400150040f1003333001a003dc60032ea00010044f80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9015 : Good s t9015 := Bundle.recover ready fiveMask_ok wiredM86R28S0 0 (by decide) t9015 q6306 (by decide +kernel) (by decide +kernel)
lemma q9016 : Good s t9016 := Bundle.recover ready fiveMask_ok wiredM86R28S0 5 (by decide) t9016 q6308 (by decide +kernel) (by decide +kernel)
lemma q9017 : Good s t9017 := Bundle.recover ready fiveMask_ok wiredM86R28S0 10 (by decide) t9017 q6495 (by decide +kernel) (by decide +kernel)
lemma q9018 : Good s t9018 := shift hs t9018 71469330595841 0x3c30074e50003000b7a0057d7000e000b7d00583a0019000bea00585e001300407b0031a5001a0039c2003202001a003fb80032040015003cc5003333001a003cce0032ea00010044240033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9019 : Good s t9019 := shift hs t9019 71469330595872 0x3cf0074e50003000b770057d7000e000c0000583a0019000b7d00585e0013003ccb0031a5001a003cbb003202001a0039c200320400150040c1003333001a003cc50032ea0001003cce0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9020 : Good s t9020 := shift hs t9020 71469330595840 0x1760074e5000800039d0057d700050003870057fa001c0003cf00583a00090003c300585e0012000cf400323f0015000ca0003192000a000cce003290000f000b9f0031f40018000b77003202000d000b7a003204001a000c560032a90007000ba200321e0005000bbe0032480002000c000033330016000b7d0032ea000d000bea0033b6000d0044650016ab0018003ccb0012d8001700407b00130d000f003cbb0017b800090039c20013d10013003fb80017f60013003d300017f4001b003a750013bb001300408e00182600140040c100235e0005003cc5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9021 : Good s t9021 := shift hs t9021 71469330595840 0x59f00587b001000039d0057d7000a0003870057fa00180003cf00583a00170003c300585e000a00105800349f0007000cf400323f00120013b50031ac001d000f900031a80003000ca00031920012000e710031cd0009000fcb0031ba0012000c5a0031a60018000bf00031a5000d000cbf0031db0019000ceb0031f90002000cce003290001e000b9f0031f4000f000b770032020016000b7a0032040010000c560032a90003000ba200321e000d000bbe0032480018000c000033330008000b7d0032ea000d000bea0033b6001d0044650016ab0006003cfe00127c000300401d0012fc0006003ccb0012d8001200407b00130d00170043c4001a5b00090040670015e2001b00442c001a8900020039c20013d10002003fb80017f6000b003d300017f40001003a750013bb000300408e001826000b0040c100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9022 : Good s t9022 := shift hs t9022 71469330596864 0x3870074e50003000b9f0057d7000e000ba200583a0019000bbe00585e00130045530031a5001a003a4c003202001a003d430032040015003d30003333001a003a750032ea000100408e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9023 : Good s t9023 := shift hs t9023 71469330595840 0x1760074e5000200051c0057e4001c00039d0057d700040003870057fa001b0003cf00583a00160003c300585e000d00105800349f0015000cf400323f000a0013b50031ac000a000ca00031920015000c5a0031a60018000cbf0031db0005000ceb0031f90002000cce0032900013000b9f0031f40009000b770032020018000b7a0032040011000c560032a90014000ba200321e0002000bbe003248000c000c000033330006000b7d0032ea000b000bea0033b6000b0044650016ab00070045530016fc00180043c4001a5b001b0040670015e2001300442c001a890014003a4c00139a0018003d430013970011003cbb0017b8000e0039c20013d1000b003fb80017f6000b003d300017f4001c003a750013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9024 : Good s t9024 := shift hs t9024 71469330628608 0x39d0074e50003000cce0057d7000e000b7700583a0019000b7a00585e00130040070031a5001a004078003202001a0040260032040015003cbb003333001a0039c20032ea0001003fb80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9025 : Good s t9025 := shift hs t9025 71469331644416 0x51c0074e50003000c5a0057d7000e000cbf00583a0019000ceb00585e00130045600031a5001a003cfe003202001a00401d00320400150043c4003333001a0040670032ea000100442c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9026 : Good s t9026 := shift hs t9026 71469363101697 0x5910074e50003000cde0057d7000e000c2100583a0019000e3800585e00130042400031a5001a003fc8003202001a0043fb0032040015004351003333001a0043b10032ea00010047c90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9027 : Good s t9027 := shift hs t9027 71469363101728 0x5220074e50003000c200057d7000e000d2f00583a0019000c2100585e001300418c0031a5001a00430d003202001a003fc800320400150046b7003333001a0043510032ea00010043b10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9028 : Good s t9028 := shift hs t9028 71469363102720 0x5800074e500030011450057d7000e000e8600583a00190010f300585e00130044fb0031a5001a004278003202001a004264003204001500454b003333001a00427f0032ea00010045630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9029 : Good s t9029 := shift hs t9029 71469363134464 0x5930074e5000300140b0057d7000e000c2000583a0019000cde00585e00130042230031a5001a0044ff003202001a004537003204001500430d003333001a003fc80032ea00010043fb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9030 : Good s t9030 := shift hs t9030 71469364150272 0x59f0074e50003000f900057d7000e000e7100583a0019000fcb00585e00130042650031a5001a00404b003202001a004033003204001500428c003333001a0040930032ea000100426c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9031 : Good s t9031 := shift hs t9031 71470403289089 0x6f00074e50003000ef40057d7000e000f1200583a001900114700585e00130045b90031a5001a00432a003202001a00479e00320400150046de003333001a0046ba0032ea0001004b8b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9032 : Good s t9032 := shift hs t9032 71470403289120 0x6710074e50003000ed50057d7000e0010ef00583a0019000f1200585e00130045410031a5001a004647003202001a00432a0032040015004abf003333001a0046de0032ea00010046ba0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9033 : Good s t9033 := shift hs t9033 71470403290112 0x6fe0074e500030013ef0057d7000e0013da00583a001900145800585e00130048850031a5001a00460a003202001a00462c00320400150048ed003333001a0046130032ea000100489d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9034 : Good s t9034 := shift hs t9034 71470403321856 0x6e10074e5000300165d0057d7000e000ed500583a0019000ef400585e00130045d10031a5001a0048ad003202001a00488d0032040015004647003333001a00432a0032ea000100479e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9035 : Good s t9035 := shift hs t9035 71470404337664 0x7020074e500030012a50057d7000e00127300583a00190012b000585e00130046ab0031a5001a00442f003202001a0044260032040015004671003333001a0044490032ea000100467c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9036 : Good s t9036 := shift hs t9036 71502615543810 0x3fa0074e50003000bd70057d7000e000be600583a0019000d1300585e0013003d0b0031a5001a003a99003202001a0041350032040015003dd8003333001a003ddd0032ea00010044ee0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9037 : Good s t9037 := shift hs t9037 71502615543841 0x2fe0074e50003000b650057d7000e000bd900583a0019000be600585e00130038010031a5001a003ae5003202001a003a990032040015003dee003333001a003dd80032ea0001003ddd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9038 : Good s t9038 := shift hs t9038 71502615543840 0xe20074e500080002b90057d7000500035f0057fa001c0003e300583a00090002fe00585e0012000df500323f0015000d44003192000a000bda003290000f000b7e0031f40018000bc3003202000d000b65003204001a000f9b0032a90007000bec00321e0005000b870032480002000cc20033330016000bd90032ea000d000be60033b6000d0039f00016ab0018003a000012d8001700380100130d000f003d550017b80009003ae50013d10013003a990017f60013003d900017f4001b003acd0013bb0013003aca00182600140040c300235e0005003dee001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9039 : Good s t9039 := shift hs t9039 71502615543840 0x46a00587b00100002b90057d7000a00035f0057fa00180003e300583a00170002fe00585e000a000cd900349f0007000df500323f0012000d1c0031ac001d000ba40031a80003000d440031920012000c440031cd0009000ba90031ba0012000b520031a60018000b6a0031a5000d000b7f0031db0019000b560031f90002000bda003290001e000b7e0031f4000f000bc30032020016000b650032040010000f9b0032a90003000bec00321e000d000b870032480018000cc20033330008000bd90032ea000d000be60033b6001d0039f00016ab00060039d500127c000300373a0012fc0006003a000012d8001200380100130d0017003cac001a5b00090039ec0015e2001b0039ea001a890002003ae50013d10002003a990017f6000b003d900017f40001003acd0013bb0003003aca001826000b0040c300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9040 : Good s t9040 := shift hs t9040 71502615544833 0x3710074e50003000bb50057d7000e000b8700583a0019000bf700585e0013003ecd0031a5001a003871003202001a003df90032040015003acd003333001a003aca0032ea000100412b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9041 : Good s t9041 := shift hs t9041 71502615544864 0x35f0074e50003000b7e0057d7000e000bec00583a0019000b8700585e0013003b810031a5001a003a9a003202001a0038710032040015003d90003333001a003acd0032ea0001003aca0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9042 : Good s t9042 := shift hs t9042 71502615544832 0x12b0074e500080003c40057d700050004ca0057fa001c00035f00583a000900037100585e001200145f00323f00150014ee003192000a001288003290000f0012780031f40018000b7e003202000d000bb5003204001a00155d0032a90007000f9b00321e00050010510032480002000bec0033330016000b870032ea000d000bf70033b6000d003c8e0016ab0018003b810012d80017003ecd00130d000f003a9a0017b800090038710013d10013003df90017f600130045450017f4001b0042970013bb00130042950018260014003d9000235e0005003acd001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9043 : Good s t9043 := shift hs t9043 71502615544832 0x47900587b00100003c40057d7000a0004ca0057fa001800035f00583a001700037100585e000a00102500349f000700145f00323f0012000bb70031ac001d0011c80031a800030014ee0031920012000d440031cd0009000fdc0031ba0012000b920031a60018000c4f0031a5000d000b6a0031db0019000b720031f90002001288003290001e0012780031f4000f000b7e0032020016000bb5003204001000155d0032a90003000f9b00321e000d0010510032480018000bec0033330008000b870032ea000d000bf70033b6001d003c8e0016ab000600380900127c0003003a0e0012fc0006003b810012d80012003ecd00130d0017003a00001a5b00090038010015e2001b003d0b001a8900020038710013d10002003df90017f6000b0045450017f400010042970013bb0003004295001826000b003d9000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9044 : Good s t9044 := shift hs t9044 71502615545856 0x4ca0074e500030012780057d7000e000f9b00583a001900105100585e001300451b0031a5001a00434b003202001a0042f40032040015004545003333001a0042970032ea00010042950033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9045 : Good s t9045 := shift hs t9045 71502615544832 0x12b0074e500020002d00057e4001c0003c40057d700040004ca0057fa001b00035f00583a001600037100585e000d00102500349f001500145f00323f000a000bb70031ac000a0014ee0031920015000b920031a60018000b6a0031db0005000b720031f9000200128800329000130012780031f40009000b7e0032020018000bb5003204001100155d0032a90014000f9b00321e0002001051003248000c000bec0033330006000b870032ea000b000bf70033b6000b003c8e0016ab000700451b0016fc0018003a00001a5b001b0038010015e20013003d0b001a89001400434b00139a00180042f40013970011003a9a0017b8000e0038710013d1000b003df90017f6000b0045450017f4001c0042970013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9046 : Good s t9046 := Bundle.recover ready fiveMask_ok wiredM86R21S0 0 (by decide) t9046 q6438 (by decide +kernel) (by decide +kernel)
lemma q9047 : Good s t9047 := shift hs t9047 71502615576577 0x2ca0074e50003000c500057d7000e000b6500583a0019000bd700585e0013003a0e0031a5001a003a6d003202001a0041570032040015003ae5003333001a003a990032ea00010041350033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9048 : Good s t9048 := shift hs t9048 71502615576608 0x2b90074e50003000bda0057d7000e000bc300583a0019000b6500585e00130038090031a5001a003d4b003202001a003a6d0032040015003d55003333001a003ae50032ea0001003a990033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9049 : Good s t9049 := shift hs t9049 71502615576576 0x1190074e500080004ae0057d700050003c40057fa001c0002b900583a00090002ca00585e0012000c9900323f00150011c8003192000a001565003290000f0012880031f40018000bda003202000d000c50003204001a0012780032a90007000b7e00321e0005000bb50032480002000bc30033330016000b650032ea000d000bd70033b6000d00421e0016ab00180038090012d80017003a0e00130d000f003d4b0017b80009003a6d0013d100130041570017f60013003a9a0017f4001b0038710013bb0013003df90018260014003d5500235e0005003ae5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9050 : Good s t9050 := shift hs t9050 71502615576576 0x46b00587b00100004ae0057d7000a0003c40057fa00180002b900583a00170002ca00585e000a000bd400349f0007000c9900323f0012000d430031ac001d0014540031a800030011c80031920012000ba40031cd0009000bc90031ba0012000fc90031a60018000b920031a5000d000b520031db0019000b550031f90002001565003290001e0012880031f4000f000bda0032020016000c5000320400100012780032a90003000b7e00321e000d000bb50032480018000bc30033330008000b650032ea000d000bd70033b6001d00421e0016ab0006003df100127c0003003dac0012fc00060038090012d80012003a0e00130d00170039d5001a5b000900373a0015e2001b003c39001a890002003a6d0013d100020041570017f6000b003a9a0017f400010038710013bb0003003df9001826000b003d5500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9051 : Good s t9051 := shift hs t9051 71502615577600 0x3c40074e500030012880057d7000e000b7e00583a0019000bb500585e00130041790031a5001a00418d003202001a0041a90032040015003a9a003333001a0038710032ea0001003df90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9052 : Good s t9052 := shift hs t9052 71502615576576 0x1190074e500020002c90057e4001c0004ae0057d700040003c40057fa001b0002b900583a00160002ca00585e000d000bd400349f0015000c9900323f000a000d430031ac000a0011c80031920015000fc90031a60018000b520031db0005000b550031f9000200156500329000130012880031f40009000bda0032020018000c5000320400110012780032a90014000b7e00321e0002000bb5003248000c000bc30033330006000b650032ea000b000bd70033b6000b00421e0016ab00070041790016fc00180039d5001a5b001b00373a0015e20013003c39001a89001400418d00139a00180041a90013970011003d4b0017b8000e003a6d0013d1000b0041570017f6000b003a9a0017f4001c0038710013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9053 : Good s t9053 := Bundle.recover ready fiveMask_ok wiredM86R21S0 5 (by decide) t9053 q6446 (by decide +kernel) (by decide +kernel)
lemma q9054 : Good s t9054 := shift hs t9054 71502615609344 0x4ae0074e500030015650057d7000e000bda00583a0019000c5000585e00130042870031a5001a00454f003202001a0045290032040015003d4b003333001a003a6d0032ea00010041570033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9055 : Good s t9055 := Bundle.recover ready fiveMask_ok wiredM86R28S0 15 (by decide) t9055 q6342 (by decide +kernel) (by decide +kernel)
lemma q9056 : Good s t9056 := Bundle.recover ready fiveMask_ok wiredM86R28S0 20 (by decide) t9056 q6343 (by decide +kernel) (by decide +kernel)
lemma q9057 : Good s t9057 := Bundle.recover ready fiveMask_ok wiredM86R28S0 25 (by decide) t9057 q6344 (by decide +kernel) (by decide +kernel)
lemma q9058 : Good s t9058 := shift hs t9058 71502616592416 0x2e90074e50003000b520057d7000e000b7f00583a0019000b5600585e00130039d20031a5001a0039d5003202001a00373a0032040015003cac003333001a0039ec0032ea00010039ea0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9059 : Good s t9059 := shift hs t9059 71502616592384 0x46400587b00100002c90057d7000a0002d00057fa00180002e900583a001700030300585e000a000dec00349f0007000fac00323f00120011970031ac001d000d430031a80003000bb70031920012000d1c0031cd0009000d300031ba0012000bd60031a60018000b880031a5000d000c010031db0019000c0e0031f90002000fc9003290001e000b920031f4000f000b520032020016000b550032040010000c4f0032a90003000b6a00321e000d000b720032480018000b7f0033330008000b560032ea000d000b7b0033b6001d0040f20016ab00060039f000127c0003003c950012fc00060039d20012d80012003d3500130d0017003fea001a5b0009003ce10015e2001b004008001a89000200373a0013d10002003c390017f6000b003a000017f400010038010013bb0003003d0b001826000b003cac00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9060 : Good s t9060 := shift hs t9060 71502616593408 0x2d00074e50003000b920057d7000e000b6a00583a0019000b7200585e00130041e10031a5001a003809003202001a003a0e0032040015003a00003333001a0038010032ea0001003d0b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9061 : Good s t9061 := shift hs t9061 71502616592384 0x1390074e5000200044d0057e4001c0002c90057d700040002d00057fa001b0002e900583a001600030300585e000d000dec00349f0015000fac00323f000a0011970031ac000a000bb70031920015000bd60031a60018000c010031db0005000c0e0031f90002000fc90032900013000b920031f40009000b520032020018000b550032040011000c4f0032a90014000b6a00321e0002000b72003248000c000b7f0033330006000b560032ea000b000b7b0033b6000b0040f20016ab00070041e10016fc0018003fea001a5b001b003ce10015e20013004008001a89001400380900139a0018003a0e00139700110039d50017b8000e00373a0013d1000b003c390017f6000b003a000017f4001c0038010013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9062 : Good s t9062 := shift hs t9062 71502616625152 0x2c90074e50003000fc90057d7000e000b5200583a0019000b5500585e0013003c8e0031a5001a003df1003202001a003dac00320400150039d5003333001a00373a0032ea0001003c390033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9063 : Good s t9063 := shift hs t9063 71502617640960 0x44d0074e50003000bd60057d7000e000c0100583a0019000c0e00585e00130042560031a5001a0039f0003202001a003c950032040015003fea003333001a003ce10032ea00010040080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9064 : Good s t9064 := shift hs t9064 71502649098241 0x4950074e50003000bc90057d7000e000ba900583a0019000c5300585e0013003f2a0031a5001a003cc6003202001a00408f003204001500401e003333001a00401b0032ea00010044750033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells166 : List ℕ := [rawCell10624, rawCell10625, rawCell10626, rawCell10627, rawCell10628, rawCell10629, rawCell10630, rawCell10631, rawCell10632, rawCell10633, rawCell10634, rawCell10635, rawCell10636, rawCell10637, rawCell10638, rawCell10639, rawCell10640, rawCell10641, rawCell10642, rawCell10643, rawCell10644, rawCell10645, rawCell10646, rawCell10647, rawCell10648, rawCell10649, rawCell10650, rawCell10651, rawCell10652, rawCell10653, rawCell10654, rawCell10655, rawCell10656, rawCell10657, rawCell10658, rawCell10659, rawCell10660, rawCell10661, rawCell10662, rawCell10663, rawCell10664, rawCell10665, rawCell10666, rawCell10667, rawCell10668, rawCell10669, rawCell10670, rawCell10671, rawCell10672, rawCell10673, rawCell10674, rawCell10675, rawCell10676, rawCell10677, rawCell10678, rawCell10679, rawCell10680, rawCell10681, rawCell10682, rawCell10683, rawCell10684, rawCell10685, rawCell10686, rawCell10687]
noncomputable def group166 : Short.Bucket s stream stride := ⟨cells166,by decide +kernel,directPush (x:=rawCell10624) (by decide +kernel) q9001 (directPush (x:=rawCell10625) (by decide +kernel) q9002 (directPush (x:=rawCell10626) (by decide +kernel) q9003 (directPush (x:=rawCell10627) (by decide +kernel) q9004 (directPush (x:=rawCell10628) (by decide +kernel) q9005 (directPush (x:=rawCell10629) (by decide +kernel) q9006 (directPush (x:=rawCell10630) (by decide +kernel) q9007 (directPush (x:=rawCell10631) (by decide +kernel) q9008 (directPush (x:=rawCell10632) (by decide +kernel) q9009 (directPush (x:=rawCell10633) (by decide +kernel) q9010 (directPush (x:=rawCell10634) (by decide +kernel) q9011 (directPush (x:=rawCell10635) (by decide +kernel) q9012 (directPush (x:=rawCell10636) (by decide +kernel) q9013 (directPush (x:=rawCell10637) (by decide +kernel) q9014 (directPush (x:=rawCell10638) (by decide +kernel) q9015 (directPush (x:=rawCell10639) (by decide +kernel) q9016 (directPush (x:=rawCell10640) (by decide +kernel) q9017 (directPush (x:=rawCell10641) (by decide +kernel) q9018 (directPush (x:=rawCell10642) (by decide +kernel) q9019 (directPush (x:=rawCell10643) (by decide +kernel) q9020 (directPush (x:=rawCell10644) (by decide +kernel) q9021 (directPush (x:=rawCell10645) (by decide +kernel) q9022 (directPush (x:=rawCell10646) (by decide +kernel) q9023 (directPush (x:=rawCell10647) (by decide +kernel) q9024 (directPush (x:=rawCell10648) (by decide +kernel) q9025 (directPush (x:=rawCell10649) (by decide +kernel) q9026 (directPush (x:=rawCell10650) (by decide +kernel) q9027 (directPush (x:=rawCell10651) (by decide +kernel) q9028 (directPush (x:=rawCell10652) (by decide +kernel) q9029 (directPush (x:=rawCell10653) (by decide +kernel) q9030 (directPush (x:=rawCell10654) (by decide +kernel) q9031 (directPush (x:=rawCell10655) (by decide +kernel) q9032 (directPush (x:=rawCell10656) (by decide +kernel) q9033 (directPush (x:=rawCell10657) (by decide +kernel) q9034 (directPush (x:=rawCell10658) (by decide +kernel) q9035 (directPush (x:=rawCell10659) (by decide +kernel) q9036 (directPush (x:=rawCell10660) (by decide +kernel) q9037 (directPush (x:=rawCell10661) (by decide +kernel) q9038 (directPush (x:=rawCell10662) (by decide +kernel) q9039 (directPush (x:=rawCell10663) (by decide +kernel) q9040 (directPush (x:=rawCell10664) (by decide +kernel) q9041 (directPush (x:=rawCell10665) (by decide +kernel) q9042 (directPush (x:=rawCell10666) (by decide +kernel) q9043 (directPush (x:=rawCell10667) (by decide +kernel) q9044 (directPush (x:=rawCell10668) (by decide +kernel) q9045 (directPush (x:=rawCell10669) (by decide +kernel) q9046 (directPush (x:=rawCell10670) (by decide +kernel) q9047 (directPush (x:=rawCell10671) (by decide +kernel) q9048 (directPush (x:=rawCell10672) (by decide +kernel) q9049 (directPush (x:=rawCell10673) (by decide +kernel) q9050 (directPush (x:=rawCell10674) (by decide +kernel) q9051 (directPush (x:=rawCell10675) (by decide +kernel) q9052 (directPush (x:=rawCell10676) (by decide +kernel) q9053 (directPush (x:=rawCell10677) (by decide +kernel) q9054 (directPush (x:=rawCell10678) (by decide +kernel) q9055 (directPush (x:=rawCell10679) (by decide +kernel) q9056 (directPush (x:=rawCell10680) (by decide +kernel) q9057 (directPush (x:=rawCell10681) (by decide +kernel) q9058 (directPush (x:=rawCell10682) (by decide +kernel) q9059 (directPush (x:=rawCell10683) (by decide +kernel) q9060 (directPush (x:=rawCell10684) (by decide +kernel) q9061 (directPush (x:=rawCell10685) (by decide +kernel) q9062 (directPush (x:=rawCell10686) (by decide +kernel) q9063 (directPush (x:=rawCell10687) (by decide +kernel) q9064 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9065 : Good s t9065 := shift hs t9065 71502649098272 0x46a0074e50003000ba40057d7000e000c4400583a0019000ba900585e0013003ead0031a5001a004034003202001a003cc600320400150043f4003333001a00401e0032ea000100401b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9066 : Good s t9066 := shift hs t9066 71502649098240 0x1ea0074e5000800046b0057d700050004790057fa001c00046a00583a000900049500585e001200171900323f001500187a003192000a001454003290000f0011c80031f40018000ba4003202000d000bc9003204001a0014ee0032a90007000d4400321e0005000fdc0032480002000c440033330016000ba90032ea000d000c530033b6000d00425e0016ab0018003ead0012d80017003f2a00130d000f0040340017b80009003cc60013d1001300408f0017f600130041a70017f4001b003fa60013bb00130041b300182600140043f400235e000500401e001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9067 : Good s t9067 := shift hs t9067 71502649098240 0x8fd00587b001000046b0057d7000a0004790057fa001800046a00583a001700049500585e000a00157e00349f000700171900323f00120018650031ac001d00186b0031a8000300187a00319200120018730031cd00090018850031ba0012000d430031a60018000bb70031a5000d000d1c0031db0019000d300031f90002001454003290001e0011c80031f4000f000ba40032020016000bc900320400100014ee0032a90003000d4400321e000d000fdc0032480018000c440033330008000ba90032ea000d000c530033b6001d00425e0016ab0006003ba200127c0003003b5b0012fc0006003ead0012d80012003f2a00130d0017003d8d001a5b0009003b690015e2001b003dad001a890002003cc60013d1000200408f0017f6000b0041a70017f40001003fa60013bb00030041b3001826000b0043f400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9068 : Good s t9068 := shift hs t9068 71502649099264 0x4790074e500030011c80057d7000e000d4400583a0019000fdc00585e001300424f0031a5001a00405a003202001a00405d00320400150041a7003333001a003fa60032ea00010041b30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9069 : Good s t9069 := shift hs t9069 71502649098240 0x1ea0074e500020004640057e4001c00046b0057d700040004790057fa001b00046a00583a001600049500585e000d00157e00349f001500171900323f000a0018650031ac000a00187a0031920015000d430031a60018000d1c0031db0005000d300031f9000200145400329000130011c80031f40009000ba40032020018000bc900320400110014ee0032a90014000d4400321e0002000fdc003248000c000c440033330006000ba90032ea000b000c530033b6000b00425e0016ab000700424f0016fc0018003d8d001a5b001b003b690015e20013003dad001a89001400405a00139a001800405d00139700110040340017b8000e003cc60013d1000b00408f0017f6000b0041a70017f4001c003fa60013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9070 : Good s t9070 := shift hs t9070 71502649131008 0x46b0074e500030014540057d7000e000ba400583a0019000bc900585e00130040240031a5001a0042b7003202001a0042410032040015004034003333001a003cc60032ea000100408f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9071 : Good s t9071 := shift hs t9071 71502650146816 0x4640074e50003000d430057d7000e000d1c00583a0019000d3000585e0013003d3d0031a5001a003ba2003202001a003b5b0032040015003d8d003333001a003b690032ea0001003dad0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9072 : Good s t9072 := shift hs t9072 71503689285633 0x48b0074e50003000bab0057d7000e000ba300583a0019000c4200585e0013003e8f0031a5001a003bb8003202001a003f9d0032040015003ef9003333001a003ec60032ea00010043960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9073 : Good s t9073 := shift hs t9073 71503689285664 0x4520074e50003000ba10057d7000e000c2c00583a0019000ba300585e0013003d890031a5001a003f05003202001a003bb80032040015004231003333001a003ef90032ea0001003ec60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9074 : Good s t9074 := shift hs t9074 71503689285632 0x2130074e5000800045c0057d700050004780057fa001c00045200583a000900048b00585e001200165800323f0015001476003192000a00126b003290000f0010500031f40018000ba1003202000d000bab003204001a0012f70032a90007000f2900321e0005000f310032480002000c2c0033330016000ba30032ea000d000c420033b6000d0041690016ab0018003d890012d80017003e8f00130d000f003f050017b80009003bb80013d10013003f9d0017f600130040ed0017f4001b003ef20013bb001300411f001826001400423100235e0005003ef9001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9075 : Good s t9075 := shift hs t9075 71503689285632 0x74500587b001000045c0057d7000a0004780057fa001800045200583a001700048b00585e000a0014c300349f000700165800323f00120014950031ac001d0013e00031a8000300147600319200120013f90031cd000900141d0031ba0012000ce90031a60018000b930031a5000d000cf40031db0019000ce80031f9000200126b003290001e0010500031f4000f000ba10032020016000bab00320400100012f70032a90003000f2900321e000d000f310032480018000c2c0033330008000ba30032ea000d000c420033b6001d0041690016ab0006003aeb00127c0003003a9e0012fc0006003d890012d80012003e8f00130d0017003ca7001a5b0009003afc0015e2001b003ca6001a890002003bb80013d10002003f9d0017f6000b0040ed0017f40001003ef20013bb000300411f001826000b00423100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9076 : Good s t9076 := shift hs t9076 71503689286656 0x4780074e500030010500057d7000e000f2900583a0019000f3100585e001300418e0031a5001a003faa003202001a003f9100320400150040ed003333001a003ef20032ea000100411f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9077 : Good s t9077 := shift hs t9077 71503689318400 0x45c0074e5000300126b0057d7000e000ba100583a0019000bab00585e0013003f3d0031a5001a004171003202001a0041390032040015003f05003333001a003bb80032ea0001003f9d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9078 : Good s t9078 := shift hs t9078 71503690334208 0x47e0074e50003000ce90057d7000e000cf400583a0019000ce800585e0013003c960031a5001a003aeb003202001a003a9e0032040015003ca7003333001a003afc0032ea0001003ca60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9079 : Good s t9079 := shift hs t9079 71536975282177 0x5b40074e50003000cb60057d7000e000cb000583a0019000e5600585e00130042900031a5001a003edb003202001a00430b003204001500424b003333001a0042080032ea00010046c20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9080 : Good s t9080 := shift hs t9080 71536975282208 0x5940074e50003000c990057d7000e000df500583a0019000cb000585e00130041720031a5001a0041c4003202001a003edb00320400150045aa003333001a00424b0032ea00010042080033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9081 : Good s t9081 := shift hs t9081 71536975282176 0x30c0074e500080005f60057d7000500079c0057fa001c00059400583a00090005b400585e0012001b3400323f0015001940003192000a0018e3003290000f00173b0031f40018000c99003202000d000cb6003204001a001a3a0032a9000700145f00321e00050014b70032480002000df50033330016000cb00032ea000d000e560033b6000d0045f10016ab00180041720012d8001700429000130d000f0041c40017b80009003edb0013d1001300430b0017f600130045560017f4001b0043d00013bb001300457200182600140045aa00235e000500424b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9082 : Good s t9082 := shift hs t9082 71536975282176 0x87b00587b00100005f60057d7000a00079c0057fa001800059400583a00170005b400585e000a00187f00349f0007001b3400323f00120017cc0031ac001d0017fa0031a8000300194000319200120017190031cd00090016da0031ba001200106e0031a60018000d040031a5000d000fac0031db0019000faf0031f900020018e3003290001e00173b0031f4000f000c990032020016000cb60032040010001a3a0032a9000300145f00321e000d0014b70032480018000df50033330008000cb00032ea000d000e560033b6001d0045f10016ab0006003f0100127c0003003eeb0012fc00060041720012d8001200429000130d0017004018001a5b0009003e210015e2001b00404c001a890002003edb0013d1000200430b0017f6000b0045560017f400010043d00013bb0003004572001826000b0045aa00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9083 : Good s t9083 := shift hs t9083 71536975283200 0x79c0074e5000300173b0057d7000e00145f00583a00190014b700585e00130045220031a5001a0043bb003202001a0044180032040015004556003333001a0043d00032ea00010045720033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9084 : Good s t9084 := shift hs t9084 71536975282176 0x30c0074e500020005b50057e4001c0005f60057d7000400079c0057fa001b00059400583a00160005b400585e000d00187f00349f0015001b3400323f000a0017cc0031ac000a001940003192001500106e0031a60018000fac0031db0005000faf0031f900020018e3003290001300173b0031f40009000c990032020018000cb60032040011001a3a0032a9001400145f00321e00020014b7003248000c000df50033330006000cb00032ea000b000e560033b6000b0045f10016ab00070045220016fc0018004018001a5b001b003e210015e2001300404c001a8900140043bb00139a001800441800139700110041c40017b8000e003edb0013d1000b00430b0017f6000b0045560017f4001c0043d00013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9085 : Good s t9085 := shift hs t9085 71536975314944 0x5f60074e500030018e30057d7000e000c9900583a0019000cb600585e001300435a0031a5001a004523003202001a00451c00320400150041c4003333001a003edb0032ea000100430b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9086 : Good s t9086 := shift hs t9086 71536976330752 0x5b50074e5000300106e0057d7000e000fac00583a0019000faf00585e001300404a0031a5001a003f01003202001a003eeb0032040015004018003333001a003e210032ea000100404c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9087 : Good s t9087 := shift hs t9087 72567767433218 0x6690074e50003000d9a0057d7000e000d1600583a0019000fd100585e0013003ed60031a5001a003bf4003202001a0043970032040015003f65003333001a003f780032ea00010047280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9088 : Good s t9088 := shift hs t9088 72567767433249 0x4ef0074e50003000bdd0057d7000e000d1000583a0019000d1600585e00130038d20031a5001a003bf0003202001a003bf40032040015003f44003333001a003f650032ea0001003f780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9089 : Good s t9089 := shift hs t9089 72567767433280 0x5c40074e50003000cc60057d7000e000f0200583a0019000d1000585e0013003b410031a5001a003ecf003202001a003bf000320400150042f0003333001a003f440032ea0001003f650033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9090 : Good s t9090 := shift hs t9090 72567767433248 0x2030074e5000800047d0057d7000500053b0057fa001c0005c400583a00090004ef00585e0012000cd900323f0015000fdd003192000a000d1d003290000f000c090031f40018000cc6003202000d000bdd003204001a000e200032a90007000d4800321e0005000c330032480002000f020033330016000d100032ea000d000d160033b6000d003c700016ab0018003b410012d800170038d200130d000f003ecf0017b80009003bf00013d10013003bf40017f60013003fd50017f4001b003c8c0013bb0013003c8600182600140042f000235e0005003f44001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9091 : Good s t9091 := shift hs t9091 72567767433248 0x63800587b001000047d0057d7000a00053b0057fa00180005c400583a00170004ef00585e000a00117500349f0007000cd900323f0012000f5f0031ac001d000c9f0031a80003000fdd0031920012000e390031cd0009000ccf0031ba0012000b910031a60018000beb0031a5000d000c540031db0019000bba0031f90002000d1d003290001e000c090031f4000f000cc60032020016000bdd0032040010000e200032a90003000d4800321e000d000c330032480018000f020033330008000d100032ea000d000d160033b6001d003c700016ab0006003b1100127c00030038540012fc0006003b410012d800120038d200130d0017003e62001a5b0009003b280015e2001b003b25001a890002003bf00013d10002003bf40017f6000b003fd50017f40001003c8c0013bb0003003c86001826000b0042f000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9092 : Good s t9092 := shift hs t9092 72567767434241 0x5610074e50003000c470057d7000e000c3300583a0019000dad00585e0013003fb60031a5001a0039bf003202001a003fcf0032040015003c8c003333001a003c860032ea00010043b20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9093 : Good s t9093 := shift hs t9093 72567767434272 0x53b0074e50003000c090057d7000e000d4800583a0019000c3300585e0013003c4d0031a5001a003c78003202001a0039bf0032040015003fd5003333001a003c8c0032ea0001003c860033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9094 : Good s t9094 := shift hs t9094 72567767434240 0x2540074e500080005580057d7000500069b0057fa001c00053b00583a000900056100585e001200102500323f00150015b3003192000a001445003290000f0014cd0031f40018000c09003202000d000c47003204001a0017cb0032a90007000e2000321e0005000e3d0032480002000d480033330016000c330032ea000d000dad0033b6000d003e730016ab0018003c4d0012d80017003fb600130d000f003c780017b800090039bf0013d10013003fcf0017f600130044d00017f4001b0041580013bb001300438b0018260014003fd500235e0005003c8c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9095 : Good s t9095 := shift hs t9095 72567767434240 0x62400587b00100005580057d7000a00069b0057fa001800053b00583a001700056100585e000a0015a400349f000700102500323f0012000d220031ac001d0012740031a800030015b30031920012000fdd0031cd00090012a60031ba0012000c160031a60018000d680031a5000d000beb0031db0019000c390031f90002001445003290001e0014cd0031f4000f000c090032020016000c4700320400100017cb0032a90003000e2000321e000d000e3d0032480018000d480033330008000c330032ea000d000dad0033b6001d003e730016ab000600392700127c0003003b780012fc0006003c4d0012d80012003fb600130d0017003b41001a5b00090038d20015e2001b003ed6001a8900020039bf0013d10002003fcf0017f6000b0044d00017f400010041580013bb000300438b001826000b003fd500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9096 : Good s t9096 := shift hs t9096 72567767435264 0x69b0074e500030014cd0057d7000e000e2000583a0019000e3d00585e00130046870031a5001a004303003202001a00435b00320400150044d0003333001a0041580032ea000100438b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9097 : Good s t9097 := shift hs t9097 72567767434240 0x2540074e500020004ed0057e4001c0005580057d7000400069b0057fa001b00053b00583a001600056100585e000d0015a400349f001500102500323f000a000d220031ac000a0015b30031920015000c160031a60018000beb0031db0005000c390031f9000200144500329000130014cd0031f40009000c090032020018000c4700320400110017cb0032a90014000e2000321e0002000e3d003248000c000d480033330006000c330032ea000b000dad0033b6000b003e730016ab00070046870016fc0018003b41001a5b001b0038d20015e20013003ed6001a89001400430300139a001800435b0013970011003c780017b8000e0039bf0013d1000b003fcf0017f6000b0044d00017f4001c0041580013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9098 : Good s t9098 := Bundle.recover ready fiveMask_ok wiredM86R24S0 0 (by decide) t9098 q6438 (by decide +kernel) (by decide +kernel)
lemma q9099 : Good s t9099 := shift hs t9099 72567767465985 0x4d00074e50003000d7a0057d7000e000bdd00583a0019000d9a00585e0013003b780031a5001a003c50003202001a00438a0032040015003bf0003333001a003bf40032ea00010043970033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9100 : Good s t9100 := shift hs t9100 72567767466016 0x47d0074e50003000d1d0057d7000e000cc600583a0019000bdd00585e00130039270031a5001a003f7c003202001a003c500032040015003ecf003333001a003bf00032ea0001003bf40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9101 : Good s t9101 := shift hs t9101 72567767465984 0x24c0074e5000800066e0057d700050005580057fa001c00047d00583a00090004d000585e0012000bd400323f0015001274003192000a001757003290000f0014450031f40018000d1d003202000d000d7a003204001a0014cd0032a90007000c0900321e0005000c470032480002000cc60033330016000bdd0032ea000d000d9a0033b6000d0042b00016ab00180039270012d80017003b7800130d000f003f7c0017b80009003c500013d1001300438a0017f60013003c780017f4001b0039bf0013bb0013003fcf0018260014003ecf00235e0005003bf0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9102 : Good s t9102 := shift hs t9102 72567767465984 0x5fe00587b001000066e0057d7000a0005580057fa001800047d00583a00170004d000585e000a000e3600349f0007000bd400323f0012000ff10031ac001d00152c0031a800030012740031920012000c9f0031cd0009000d230031ba0012000d950031a60018000c160031a5000d000b910031db0019000bb40031f90002001757003290001e0014450031f4000f000d1d0032020016000d7a00320400100014cd0032a90003000c0900321e000d000c470032480018000cc60033330008000bdd0032ea000d000d9a0033b6001d0042b00016ab0006003e7400127c0003003e7a0012fc00060039270012d80012003b7800130d0017003b11001a5b00090038540015e2001b003e56001a890002003c500013d1000200438a0017f6000b003c780017f400010039bf0013bb0003003fcf001826000b003ecf00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9103 : Good s t9103 := shift hs t9103 72567767467008 0x5580074e500030014450057d7000e000c0900583a0019000c4700585e00130042500031a5001a0042b4003202001a0043260032040015003c78003333001a0039bf0032ea0001003fcf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9104 : Good s t9104 := shift hs t9104 72567767465984 0x24c0074e500020004b60057e4001c00066e0057d700040005580057fa001b00047d00583a00160004d000585e000d000e3600349f0015000bd400323f000a000ff10031ac000a0012740031920015000d950031a60018000b910031db0005000bb40031f9000200175700329000130014450031f40009000d1d0032020018000d7a00320400110014cd0032a90014000c0900321e0002000c47003248000c000cc60033330006000bdd0032ea000b000d9a0033b6000b0042b00016ab00070042500016fc0018003b11001a5b001b0038540015e20013003e56001a8900140042b400139a00180043260013970011003f7c0017b8000e003c500013d1000b00438a0017f6000b003c780017f4001c0039bf0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9105 : Good s t9105 := Bundle.recover ready fiveMask_ok wiredM86R24S0 5 (by decide) t9105 q6446 (by decide +kernel) (by decide +kernel)
lemma q9106 : Good s t9106 := shift hs t9106 72567767498752 0x66e0074e500030017570057d7000e000d1d00583a0019000d7a00585e00130042790031a5001a004684003202001a0046690032040015003f7c003333001a003c500032ea000100438a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9107 : Good s t9107 := Bundle.recover ready fiveMask_ok wiredM86R28S0 30 (by decide) t9107 q6388 (by decide +kernel) (by decide +kernel)
lemma q9108 : Good s t9108 := Bundle.recover ready fiveMask_ok wiredM86R28S0 35 (by decide) t9108 q6389 (by decide +kernel) (by decide +kernel)
lemma q9109 : Good s t9109 := Bundle.recover ready fiveMask_ok wiredM86R28S0 40 (by decide) t9109 q6390 (by decide +kernel) (by decide +kernel)
lemma q9110 : Good s t9110 := shift hs t9110 72567768481793 0x4ff0074e50003000bb40057d7000e000bba00583a0019000cb900585e0013003fe50031a5001a003854003202001a003e560032040015003b28003333001a003b250032ea000100431a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9111 : Good s t9111 := shift hs t9111 72567768481824 0x4b80074e50003000b910057d7000e000c5400583a0019000bba00585e0013003b970031a5001a003b11003202001a0038540032040015003e62003333001a003b280032ea0001003b250033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9112 : Good s t9112 := shift hs t9112 72567768481792 0x2770074e500080004b60057d700050004ed0057fa001c0004b800583a00090004ff00585e0012000dec00323f0015000d22003192000a000d95003290000f000c160031f40018000b91003202000d000bb4003204001a000d680032a90007000beb00321e0005000c390032480002000c540033330016000bba0032ea000d000cb90033b6000d0044120016ab0018003b970012d80017003fe500130d000f003b110017b800090038540013d10013003e560017f60013003b410017f4001b0038d20013bb0013003ed60018260014003e6200235e0005003b28001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9113 : Good s t9113 := shift hs t9113 72567768482816 0x4ed0074e50003000c160057d7000e000beb00583a0019000c3900585e00130043b30031a5001a003927003202001a003b780032040015003b41003333001a0038d20032ea0001003ed60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9114 : Good s t9114 := shift hs t9114 72567768481792 0x2770074e5000200066b0057e4001c0004b60057d700040004ed0057fa001b0004b800583a00160004ff00585e000d00130700349f0015000dec00323f000a0015be0031ac000a000d220031920015000d4a0031a60018000fea0031db00050010020031f90002000d950032900013000c160031f40009000b910032020018000bb40032040011000d680032a90014000beb00321e0002000c39003248000c000c540033330006000bba0032ea000b000cb90033b6000b0044120016ab00070043b30016fc0018004292001a5b001b003f5e0015e2001300425d001a89001400392700139a0018003b780013970011003b110017b8000e0038540013d1000b003e560017f6000b003b410017f4001c0038d20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9115 : Good s t9115 := shift hs t9115 72567768514560 0x4b60074e50003000d950057d7000e000b9100583a0019000bb400585e0013003e730031a5001a003e74003202001a003e7a0032040015003b11003333001a0038540032ea0001003e560033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9116 : Good s t9116 := shift hs t9116 72567769530368 0x66b0074e50003000d4a0057d7000e000fea00583a001900100200585e00130045a60031a5001a003c70003202001a003ee80032040015004292003333001a003f5e0032ea000100425d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9117 : Good s t9117 := shift hs t9117 72567800987649 0x64b0074e50003000d230057d7000e000ccf00583a0019000ee300585e00130040510031a5001a003c56003202001a0041870032040015003fd6003333001a003fe60032ea000100454c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9118 : Good s t9118 := shift hs t9118 72567800987680 0x6380074e50003000c9f0057d7000e000e3900583a0019000ccf00585e0013003e1e0031a5001a003fd7003202001a003c56003204001500439a003333001a003fd60032ea0001003fe60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9119 : Good s t9119 := shift hs t9119 72567800987648 0x33a0074e500080005fe0057d700050006240057fa001c00063800583a000900064b00585e001200157e00323f0015001b96003192000a00152c003290000f0012740031f40018000c9f003202000d000d23003204001a0015b30032a90007000fdd00321e00050012a60032480002000e390033330016000ccf0032ea000d000ee30033b6000d0043710016ab0018003e1e0012d8001700405100130d000f003fd70017b80009003c560013d100130041870017f600130042d30017f4001b0040ae0013bb0013004300001826001400439a00235e0005003fd6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9120 : Good s t9120 := shift hs t9120 72567800987648 0xa6d00587b00100005fe0057d7000a0006240057fa001800063800583a001700064b00585e000a00198a00349f000700157e00323f0012001b570031ac001d001b080031a80003001b960031920012001be70031cd0009001c240031ba0012000ff10031a60018000d220031a5000d000f5f0031db00190010090031f9000200152c003290001e0012740031f4000f000c9f0032020016000d2300320400100015b30032a90003000fdd00321e000d0012a60032480018000e390033330008000ccf0032ea000d000ee30033b6001d0043710016ab0006003cf800127c0003003cfa0012fc0006003e1e0012d8001200405100130d0017003f4c001a5b0009003d260015e2001b003f70001a890002003c560013d100020041870017f6000b0042d30017f400010040ae0013bb0003004300001826000b00439a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9121 : Good s t9121 := shift hs t9121 72567800988672 0x6240074e500030012740057d7000e000fdd00583a00190012a600585e00130042a40031a5001a004091003202001a00407f00320400150042d3003333001a0040ae0032ea00010043000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9122 : Good s t9122 := shift hs t9122 72567800987648 0x33a0074e500020006460057e4001c0005fe0057d700040006240057fa001b00063800583a001600064b00585e000d00198a00349f001500157e00323f000a001b570031ac000a001b960031920015000ff10031a60018000f5f0031db00050010090031f9000200152c00329000130012740031f40009000c9f0032020018000d2300320400110015b30032a90014000fdd00321e00020012a6003248000c000e390033330006000ccf0032ea000b000ee30033b6000b0043710016ab00070042a40016fc0018003f4c001a5b001b003d260015e20013003f70001a89001400409100139a001800407f0013970011003fd70017b8000e003c560013d1000b0041870017f6000b0042d30017f4001c0040ae0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9123 : Good s t9123 := shift hs t9123 72567801020416 0x5fe0074e5000300152c0057d7000e000c9f00583a0019000d2300585e00130040370031a5001a004284003202001a0042a60032040015003fd7003333001a003c560032ea00010041870033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9124 : Good s t9124 := shift hs t9124 72567802036224 0x6460074e50003000ff10057d7000e000f5f00583a001900100900585e0013003f080031a5001a003cf8003202001a003cfa0032040015003f4c003333001a003d260032ea0001003f700033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9125 : Good s t9125 := shift hs t9125 72567834542080 0xa6d0074e50003001b080057d7000e001be700583a0019001c2400585e0013004a860031a5001a004aaf003202001a004acb0032040015004c19003333001a004af70032ea0001004c390033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9126 : Good s t9126 := shift hs t9126 72568841175041 0x6070074e50003000c8e0057d7000e000cb300583a0019000dbf00585e0013003f9a0031a5001a003bc9003202001a0040ea0032040015003eb0003333001a003eec0032ea00010044d40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9127 : Good s t9127 := shift hs t9127 72568841175072 0x5c80074e50003000c6d0057d7000e000e5000583a0019000cb300585e0013003d6b0031a5001a003ebd003202001a003bc9003204001500421b003333001a003eb00032ea0001003eec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9128 : Good s t9128 := shift hs t9128 72568841175040 0x34d0074e500080005fa0057d700050005e60057fa001c0005c800583a000900060700585e00120014c300323f0015001705003192000a0013f3003290000f00117d0031f40018000c6d003202000d000c8e003204001a00143a0032a9000700118b00321e00050011910032480002000e500033330016000cb30032ea000d000dbf0033b6000d0042dc0016ab0018003d6b0012d80017003f9a00130d000f003ebd0017b80009003bc90013d100130040ea0017f600130041e70017f4001b003fc10013bb0013004211001826001400421b00235e0005003eb0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
noncomputable def cells167 : List ℕ := [rawCell10688, rawCell10689, rawCell10690, rawCell10691, rawCell10692, rawCell10693, rawCell10694, rawCell10695, rawCell10696, rawCell10697, rawCell10698, rawCell10699, rawCell10700, rawCell10701, rawCell10702, rawCell10703, rawCell10704, rawCell10705, rawCell10706, rawCell10707, rawCell10708, rawCell10709, rawCell10710, rawCell10711, rawCell10712, rawCell10713, rawCell10714, rawCell10715, rawCell10716, rawCell10717, rawCell10718, rawCell10719, rawCell10720, rawCell10721, rawCell10722, rawCell10723, rawCell10724, rawCell10725, rawCell10726, rawCell10727, rawCell10728, rawCell10729, rawCell10730, rawCell10731, rawCell10732, rawCell10733, rawCell10734, rawCell10735, rawCell10736, rawCell10737, rawCell10738, rawCell10739, rawCell10740, rawCell10741, rawCell10742, rawCell10743, rawCell10744, rawCell10745, rawCell10746, rawCell10747, rawCell10748, rawCell10749, rawCell10750, rawCell10751]
noncomputable def group167 : Short.Bucket s stream stride := ⟨cells167,by decide +kernel,directPush (x:=rawCell10688) (by decide +kernel) q9065 (directPush (x:=rawCell10689) (by decide +kernel) q9066 (directPush (x:=rawCell10690) (by decide +kernel) q9067 (directPush (x:=rawCell10691) (by decide +kernel) q9068 (directPush (x:=rawCell10692) (by decide +kernel) q9069 (directPush (x:=rawCell10693) (by decide +kernel) q9070 (directPush (x:=rawCell10694) (by decide +kernel) q9071 (directPush (x:=rawCell10695) (by decide +kernel) q9072 (directPush (x:=rawCell10696) (by decide +kernel) q9073 (directPush (x:=rawCell10697) (by decide +kernel) q9074 (directPush (x:=rawCell10698) (by decide +kernel) q9075 (directPush (x:=rawCell10699) (by decide +kernel) q9076 (directPush (x:=rawCell10700) (by decide +kernel) q9077 (directPush (x:=rawCell10701) (by decide +kernel) q9078 (directPush (x:=rawCell10702) (by decide +kernel) q9079 (directPush (x:=rawCell10703) (by decide +kernel) q9080 (directPush (x:=rawCell10704) (by decide +kernel) q9081 (directPush (x:=rawCell10705) (by decide +kernel) q9082 (directPush (x:=rawCell10706) (by decide +kernel) q9083 (directPush (x:=rawCell10707) (by decide +kernel) q9084 (directPush (x:=rawCell10708) (by decide +kernel) q9085 (directPush (x:=rawCell10709) (by decide +kernel) q9086 (directPush (x:=rawCell10710) (by decide +kernel) q9087 (directPush (x:=rawCell10711) (by decide +kernel) q9088 (directPush (x:=rawCell10712) (by decide +kernel) q9089 (directPush (x:=rawCell10713) (by decide +kernel) q9090 (directPush (x:=rawCell10714) (by decide +kernel) q9091 (directPush (x:=rawCell10715) (by decide +kernel) q9092 (directPush (x:=rawCell10716) (by decide +kernel) q9093 (directPush (x:=rawCell10717) (by decide +kernel) q9094 (directPush (x:=rawCell10718) (by decide +kernel) q9095 (directPush (x:=rawCell10719) (by decide +kernel) q9096 (directPush (x:=rawCell10720) (by decide +kernel) q9097 (directPush (x:=rawCell10721) (by decide +kernel) q9098 (directPush (x:=rawCell10722) (by decide +kernel) q9099 (directPush (x:=rawCell10723) (by decide +kernel) q9100 (directPush (x:=rawCell10724) (by decide +kernel) q9101 (directPush (x:=rawCell10725) (by decide +kernel) q9102 (directPush (x:=rawCell10726) (by decide +kernel) q9103 (directPush (x:=rawCell10727) (by decide +kernel) q9104 (directPush (x:=rawCell10728) (by decide +kernel) q9105 (directPush (x:=rawCell10729) (by decide +kernel) q9106 (directPush (x:=rawCell10730) (by decide +kernel) q9107 (directPush (x:=rawCell10731) (by decide +kernel) q9108 (directPush (x:=rawCell10732) (by decide +kernel) q9109 (directPush (x:=rawCell10733) (by decide +kernel) q9110 (directPush (x:=rawCell10734) (by decide +kernel) q9111 (directPush (x:=rawCell10735) (by decide +kernel) q9112 (directPush (x:=rawCell10736) (by decide +kernel) q9113 (directPush (x:=rawCell10737) (by decide +kernel) q9114 (directPush (x:=rawCell10738) (by decide +kernel) q9115 (directPush (x:=rawCell10739) (by decide +kernel) q9116 (directPush (x:=rawCell10740) (by decide +kernel) q9117 (directPush (x:=rawCell10741) (by decide +kernel) q9118 (directPush (x:=rawCell10742) (by decide +kernel) q9119 (directPush (x:=rawCell10743) (by decide +kernel) q9120 (directPush (x:=rawCell10744) (by decide +kernel) q9121 (directPush (x:=rawCell10745) (by decide +kernel) q9122 (directPush (x:=rawCell10746) (by decide +kernel) q9123 (directPush (x:=rawCell10747) (by decide +kernel) q9124 (directPush (x:=rawCell10748) (by decide +kernel) q9125 (directPush (x:=rawCell10749) (by decide +kernel) q9126 (directPush (x:=rawCell10750) (by decide +kernel) q9127 (directPush (x:=rawCell10751) (by decide +kernel) q9128 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q9129 : Good s t9129 := shift hs t9129 72568841175040 0x90d00587b00100005fa0057d7000a0005e60057fa00180005c800583a001700060700585e000a001a3900349f00070014c300323f00120018380031ac001d00165b0031a80003001705003192001200176b0031cd00090017f90031ba0012000f1e0031a60018000c6e0031a5000d0010580031db0019000f830031f900020013f3003290001e00117d0031f4000f000c6d0032020016000c8e003204001000143a0032a9000300118b00321e000d0011910032480018000e500033330008000cb30032ea000d000dbf0033b6001d0042dc0016ab0006003c4f00127c0003003c4a0012fc0006003d6b0012d80012003f9a00130d0017003e3b001a5b0009003c340015e2001b003ea7001a890002003bc90013d100020040ea0017f6000b0041e70017f40001003fc10013bb0003004211001826000b00421b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9130 : Good s t9130 := shift hs t9130 72568841176064 0x5e60074e5000300117d0057d7000e00118b00583a001900119100585e001300418f0031a5001a003fb9003202001a003fc600320400150041e7003333001a003fc10032ea00010042110033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9131 : Good s t9131 := shift hs t9131 72568841175040 0x34d0074e5000200060c0057e4001c0005fa0057d700040005e60057fa001b0005c800583a001600060700585e000d001a3900349f00150014c300323f000a0018380031ac000a0017050031920015000f1e0031a600180010580031db0005000f830031f900020013f3003290001300117d0031f40009000c6d0032020018000c8e003204001100143a0032a9001400118b00321e0002001191003248000c000e500033330006000cb30032ea000b000dbf0033b6000b0042dc0016ab000700418f0016fc0018003e3b001a5b001b003c340015e20013003ea7001a890014003fb900139a0018003fc60013970011003ebd0017b8000e003bc90013d1000b0040ea0017f6000b0041e70017f4001c003fc10013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9132 : Good s t9132 := shift hs t9132 72568841207808 0x5fa0074e500030013f30057d7000e000c6d00583a0019000c8e00585e0013003f510031a5001a0041c5003202001a0041880032040015003ebd003333001a003bc90032ea00010040ea0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9133 : Good s t9133 := shift hs t9133 72568842223616 0x60c0074e50003000f1e0057d7000e00105800583a0019000f8300585e0013003e430031a5001a003c4f003202001a003c4a0032040015003e3b003333001a003c340032ea0001003ea70033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9134 : Good s t9134 := shift hs t9134 72568874729472 0x90d0074e5000300165b0057d7000e00176b00583a00190017f900585e00130044c30031a5001a004502003202001a00451d0032040015004680003333001a00456a0032ea00010046720033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9135 : Good s t9135 := shift hs t9135 72569914916864 0x9c70074e50003001b170057d7000e0019a500583a0019001ba000585e00130047e10031a5001a004829003202001a00485b0032040015004a63003333001a0048890032ea0001004a4e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9136 : Good s t9136 := shift hs t9136 72602127171585 0x5670074e50003000be70057d7000e000bfb00583a0019000cfe00585e0013003e060031a5001a0039ee003202001a003f5b0032040015003ce7003333001a003cd80032ea00010042e30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9137 : Good s t9137 := shift hs t9137 72602127171616 0x5470074e50003000bd40057d7000e000cd900583a0019000bfb00585e0013003be40031a5001a003cb6003202001a0039ee003204001500401f003333001a003ce70032ea0001003cd80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9138 : Good s t9138 := shift hs t9138 72602127171584 0x35c0074e500080005310057d700050005730057fa001c00054700583a000900056700585e001200187f00323f0015001629003192000a0014cb003290000f0011f00031f40018000bd4003202000d000be7003204001a0015120032a9000700102500321e00050010990032480002000cd90033330016000bfb0032ea000d000cfe0033b6000d0041110016ab0018003be40012d80017003e0600130d000f003cb60017b800090039ee0013d10013003f5b0017f600130040450017f4001b003e230013bb00130040ac001826001400401f00235e0005003ce7001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9139 : Good s t9139 := shift hs t9139 72602127171584 0x89800587b00100005310057d7000a0005730057fa001800054700583a001700056700585e000a00177900349f000700187f00323f00120015d60031ac001d0015c80031a80003001629003192001200157e0031cd00090015c20031ba0012000dcb0031a60018000bf30031a5000d000dec0031db0019000df90031f900020014cb003290001e0011f00031f4000f000bd40032020016000be700320400100015120032a9000300102500321e000d0010990032480018000cd90033330008000bfb0032ea000d000cfe0033b6001d0041110016ab0006003a2b00127c0003003a180012fc0006003be40012d80012003e0600130d0017003c30001a5b0009003a370015e2001b003be8001a8900020039ee0013d10002003f5b0017f6000b0040450017f40001003e230013bb00030040ac001826000b00401f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9140 : Good s t9140 := shift hs t9140 72602127172608 0x5730074e500030011f00057d7000e00102500583a001900109900585e001300411b0031a5001a003ed0003202001a003ec70032040015004045003333001a003e230032ea00010040ac0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9141 : Good s t9141 := shift hs t9141 72602127171584 0x35c0074e500020005510057e4001c0005310057d700040005730057fa001b00054700583a001600056700585e000d00177900349f001500187f00323f000a0015d60031ac000a0016290031920015000dcb0031a60018000dec0031db0005000df90031f900020014cb00329000130011f00031f40009000bd40032020018000be700320400110015120032a9001400102500321e0002001099003248000c000cd90033330006000bfb0032ea000b000cfe0033b6000b0041110016ab000700411b0016fc0018003c30001a5b001b003a370015e20013003be8001a890014003ed000139a0018003ec70013970011003cb60017b8000e0039ee0013d1000b003f5b0017f6000b0040450017f4001c003e230013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9142 : Good s t9142 := shift hs t9142 72602127204352 0x5310074e500030014cb0057d7000e000bd400583a0019000be700585e0013003e910031a5001a0040f4003202001a0040ee0032040015003cb6003333001a0039ee0032ea0001003f5b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9143 : Good s t9143 := shift hs t9143 72602128220160 0x5510074e50003000dcb0057d7000e000dec00583a0019000df900585e0013003c140031a5001a003a2b003202001a003a180032040015003c30003333001a003a370032ea0001003be80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9144 : Good s t9144 := shift hs t9144 72602160726016 0x8980074e500030015c80057d7000e00157e00583a00190015c200585e00130043040031a5001a004335003202001a00436f00320400150044eb003333001a00436b0032ea00010044e80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9145 : Good s t9145 := shift hs t9145 72603200913408 0x8660074e500030016ca0057d7000e0014c300583a00190016b400585e00130041f00031a5001a004200003202001a00420c0032040015004420003333001a00425b0032ea00010043d50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9146 : Good s t9146 := shift hs t9146 72636486909952 0x9490074e50003001a7b0057d7000e00187f00583a00190019d900585e00130045ab0031a5001a0045cb003202001a0045d20032040015004769003333001a0045c30032ea00010047610033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9147 : Good s t9147 := shift hs t9147 73667279060993 0x76d0074e50003000e470057d7000e000f2700583a00190010cc00585e00130042c00031a5001a003d4c003202001a00426700320400150040dc003333001a0040bd0032ea000100462d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9148 : Good s t9148 := shift hs t9148 73667279061024 0x7520074e50003000e360057d7000e00117500583a0019000f2700585e0013003f3f0031a5001a004096003202001a003d4c0032040015004445003333001a0040dc0032ea00010040bd0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9149 : Good s t9149 := shift hs t9149 73667279060992 0x4c90074e5000800070a0057d700050007400057fa001c00075200583a000900076d00585e001200177900323f0015001b36003192000a0017ad003290000f00150c0031f40018000e36003202000d000e47003204001a0018130032a900070015a400321e000500151e00324800020011750033330016000f270032ea000d0010cc0033b6000d0044f20016ab0018003f3f0012d800170042c000130d000f0040960017b80009003d4c0013d100130042670017f600130043e20017f4001b0041760013bb001300440f001826001400444500235e00050040dc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9150 : Good s t9150 := shift hs t9150 73667279060992 0xa1b00587b001000070a0057d7000a0007400057fa001800075200583a001700076d00585e000a001dfa00349f000700177900323f0012001b910031ac001d0019290031a80003001b36003192001200198a0031cd0009001a730031ba00120012380031a60018000f6e0031a5000d0013070031db00190013b90031f900020017ad003290001e00150c0031f4000f000e360032020016000e4700320400100018130032a900030015a400321e000d00151e00324800180011750033330008000f270032ea000d0010cc0033b6001d0044f20016ab0006003de800127c0003003df30012fc0006003f3f0012d800120042c000130d0017004027001a5b0009003e090015e2001b0041cb001a890002003d4c0013d100020042670017f6000b0043e20017f400010041760013bb000300440f001826000b00444500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q9151 : Good s t9151 := shift hs t9151 73667279062016 0x7400074e5000300150c0057d7000e0015a400583a001900151e00585e00130045570031a5001a004161003202001a00414c00320400150043e2003333001a0041760032ea000100440f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
