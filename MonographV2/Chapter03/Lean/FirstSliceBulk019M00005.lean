module
public import FirstSliceBulk019M00004
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell750 : ℕ := by
  run_tac
    let w := short (thin 10 0x81e519d4cae6fa972e672cea8cad021a1aaba2aa96c86939500a80a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t640 : ℕ := Short.expand stream stride rawCell750
def rawCell751 : ℕ := by
  run_tac
    let w := short (thin 10 0x113251b434ae0252b2df52ccda10d20a21a04342b0268692d900a72a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t641 : ℕ := Short.expand stream stride rawCell751
def rawCell752 : ℕ := by
  run_tac
    let w := short (thin 28 0x27295034729507a5e2264a92079647a52d566e55333caf681970d0d2b4ea65d00b14700628ae0b288094ab37d4ad73395b34a560da10bd5194f41441208684eae8a9bfda1b4c042698285204d02a5b201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t642 : ℕ := Short.expand stream stride rawCell752
def rawCell753 : ℕ := by
  run_tac
    let w := short (thin 40 0x1709603472a907a5c2264b720795527929cf4a59145cbd280946b372c960a5496acb22e2970c5b2b59525c9c5ca266797cd032bda1a5b1d4cb001628600c535c165c0129486fa95ae672f6694a34a314359528c6d084aa8cab9d1a09a702b754450810d0155d14b7fb40298080d30505c09a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t643 : ℕ := Short.expand stream stride rawCell753
def rawCell754 : ℕ := by
  run_tac
    let w := short (thin 10 0x106e51b794ae70597203454d0a50d55f15a48742a98086930500c17201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t644 : ℕ := Short.expand stream stride rawCell754
def rawCell755 : ℕ := by
  run_tac
    let w := short (thin 10 0x107a51b40cae0062b2e0b2cd0110d21521aabe2aaff686930100a60a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t645 : ℕ := Short.expand stream stride rawCell755
def rawCell756 : ℕ := by
  run_tac
    let w := short (thin 28 0x50d950727295c2a5e20f4a941b9648092d64de555494afac0970d032b5bca5d22f94701628a09e508018ab382cad01a29a6ea8610110ba14a0f42a41357c54d21d09c2ba1b4fa42706a851fed02a60201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t646 : ℕ := Short.expand stream stride rawCell756
def rawCell757 : ℕ := by
  run_tac
    let w := short (thin 40 0x2f09607272a9c2a5c20f4b741b95522529d012592954bd56494726f2c966e54ae9cb25e29714ad2b58b65cb294a2a9297d5812bda065b3794b045f28602c53413cac00314870595a034574dd5034e7943a5028c8088490a50b9b4209aa32b67e280aaf8a1243a0b8574029f480e0d505bfda01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t647 : ℕ := Short.expand stream stride rawCell757
def rawCell758 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c2a51d604ae0162b209e54dee90d23d21a4b742b0ae8693e900c1aa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t648 : ℕ := Short.expand stream stride rawCell758
def rawCell759 : ℕ := by
  run_tac
    let w := short (thin 35 0xa1b288d365e1c9ca470a97683d2d906e56c894b5404954a552aa4de5aaf14b862d94aca528aa4a59d604a9681970de52c517caa00b14204f29800c519c165580d14b37540ef74860da10dd519533f14288f48612dd08a1520eabe29690e82e15d0e27d201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t649 : ℕ := Short.expand stream stride rawCell759
def rawCell760 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 46)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t650 : ℕ := Short.expand stream stride rawCell760
def rawCell761 : ℕ := by
  run_tac
    let w := short (thin 10 0x103a51d564ae77197357d2ce78cad217a1a7fd42a93086924900c14a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t651 : ℕ := Short.expand stream stride rawCell761
def rawCell762 : ℕ := by
  run_tac
    let w := short (thin 10 0x10c251d37cae01b2b2def2ce518ad432a1a46c42b00886937500a4c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t652 : ℕ := Short.expand stream stride rawCell762
def rawCell763 : ℕ := by
  run_tac
    let w := short (thin 28 0x25995078129468e5e2184a91e296479d2d4a025500794f6679714df2b5d025d340ca768694a75328806cab37bcad77195a748862518abaca94f8654128d884d0bd09a0a21b04342757455201102a6ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t653 : ℕ := Short.expand stream stride rawCell763
def rawCell764 : ℕ := by
  run_tac
    let w := short (thin 40 0x1569607812a868e5c2184b71e295516f29cf3a59133cbd6139465012c96ae5496c4b26399705c52b59865c9a04a200f2bcccf2be9be5b3a04b0681946d0d2b4ea65c00d9486f795aee32f4e910318e203a3c28d28c549654ab9e0a09a4a2b60008091b101217a0b41440208680eae8a5c02201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t654 : ℕ := Short.expand stream stride rawCell764
def rawCell765 : ℕ := by
  run_tac
    let w := short (thin 10 0x6fa51b494ae3a9972ceb2ce940ad02821a45e42a08686aae8a0a17201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t655 : ℕ := Short.expand stream stride rawCell765
def rawCell766 : ℕ := by
  run_tac
    let w := short (thin 10 0x68e51b33cae6869727532ce73cad1fe21a05042a82886810d00d5d141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t656 : ℕ := Short.expand stream stride rawCell766
def rawCell767 : ℕ := by
  run_tac
    let w := short (thin 28 0x23d9507b5294e4e5e0d1ca91be96430b2d55925553bcafa92970ccf2b5a4a5d5604a768194ade5289a1a5b1d4cad67595a79086273cabd2814f3fc4120a084d17909a1521babe2a690e85105102821a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t657 : ℕ := Short.expand stream stride rawCell767
def rawCell768 : ℕ := by
  run_tac
    let w := short (thin 40 0x1469607b52a8e4e5c0d1cb71be9549a529c6165913d4bd569946ac92c8a02549604b25d2970bc52b4b8a5c97f4a2a7797d5252bd99e5b3494b0ac0946d032b5bca5c3434a83a995aceb2f4f210354a943ac028d39e54a940abca31495952b73c65081410122f20b42a40357c50d21d05a0a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t658 : ℕ := Short.expand stream stride rawCell768
def rawCell769 : ℕ := by
  run_tac
    let w := short (thin 10 0xe4e51d494ae681972de52cce410d20ea1a4b842a85486aaf8a0a43a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t659 : ℕ := Short.expand stream stride rawCell769
def rawCell770 : ℕ := by
  run_tac
    let w := short (thin 35 0x47b2886065e1ed4a43939763472d86fa56a694b51859544f52a95925aae94b82e294a5fd28a9de59d494a9667970d252c6b025a340ca26f2958d0d298ea655b3acab3c840e720862518adaca9539e32a883a8612e1089fe20e0504168bc82d0a90e55f141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t660 : ℕ := Short.expand stream stride rawCell770
def rawCell771 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 58)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t661 : ℕ := Short.expand stream stride rawCell771
def rawCell772 : ℕ := by
  run_tac
    let w := short (thin 10 0x10865181494e7409735592ceb00ad23b21a84142a8d88690bd00bfea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t662 : ℕ := Short.expand stream stride rawCell772
def rawCell773 : ℕ := by
  run_tac
    let w := short (thin 10 0xf025180794ea6f972e812cea54ad3dfa1a47642b0ca8691b100a17a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t663 : ℕ := Short.expand stream stride rawCell773
def rawCell774 : ℕ := by
  run_tac
    let w := short (thin 28 0x59f950e7d294f6a5e1e04a94219647df2d55a65521b14fa7797001e5340a4ad5494a766794ad2528a9be5b3a04adaac95aeb4862a54abd6014f7bf4128ec84e105099fe21b0504268bc85219502a36201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t664 : ℕ := Short.expand stream stride rawCell774
def rawCell775 : ℕ := by
  run_tac
    let w := short (thin 40 0x2ed960e7d2a8f6a5c1e04b742195505129cfbe5928c4bd911946ad32c984e54ad04b29e6970ba52b58e65cb244a24362bd4ef2bc03cab014950a92946ccf2b5a4a5c537ca874095b5592f5d69031faa0346040d52a54ab00ab98e209a3c2b67848091d901420a0b3fc4020a080d17905c32a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t665 : ℕ := Short.expand stream stride rawCell775
def rawCell776 : ℕ := by
  run_tac
    let w := short (thin 10 0xf6a51d3bcae667972d252ccf1d0d24ca1a4a042a7f886814100a2f201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t666 : ℕ := Short.expand stream stride rawCell776
def rawCell777 : ℕ := by
  run_tac
    let w := short (thin 35 0xb3f288dd65e39f4a43da9767812d908656c144b53ef954a312a95a65acf34b863994ac912890d8a9d3bca900f2b0052546a4a5a333ca26929594df299d0255d564ab75a40e78e860c710dd1e1533c242893286128108bdfa0e47641708282cff10e028201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t667 : ℕ := Short.expand stream stride rawCell777
def rawCell778 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 168)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t668 : ℕ := Short.expand stream stride rawCell778
def rawCell779 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 154)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t669 : ℕ := Short.expand stream stride rawCell779
def rawCell780 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cfa51a1b14e00f2b205254ce790d41821a84442af7e8691d900c20a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t670 : ℕ := Short.expand stream stride rawCell780
def rawCell781 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t671 : ℕ := Short.expand stream stride rawCell781
def rawCell782 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 151)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t672 : ℕ := Short.expand stream stride rawCell782
def rawCell783 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 152)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t673 : ℕ := Short.expand stream stride rawCell783
def rawCell784 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 153)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t674 : ℕ := Short.expand stream stride rawCell784
def rawCell785 : ℕ := by
  run_tac
    let w := short (thin 10 0x136651b1c4ae71297216254ced50d00021a39a42a8688691f500c0c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t675 : ℕ := Short.expand stream stride rawCell785
def rawCell786 : ℕ := by
  run_tac
    let w := short (thin 10 0x8a6519a04ae722972e252ce96cad52515a00042a8c68690d100a3ea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t676 : ℕ := Short.expand stream stride rawCell786
def rawCell787 : ℕ := by
  run_tac
    let w := short (thin 10 0x120251b30caeab9972e452cce450d1e0a1aa4a2aafb686918d00a1a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t677 : ℕ := Short.expand stream stride rawCell787
def rawCell788 : ℕ := by
  run_tac
    let w := short (thin 28 0x26f9503392946c25e2404a922996482d2d4a2e5531ccaf2e2970cc32b4d025d316ca765494a71728aae65b3914ad71295a72c860e450bd2d94f3c141349454c001099d1a1ba702a7544551f6d02a31a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t678 : ℕ := Short.expand stream stride rawCell788
def rawCell789 : ℕ := by
  run_tac
    let w := short (thin 40 0x1739603392a86c25c2404b72299552ad29d05a592bfcbd2679465172c965a5495bcb261c970d112b6ab65cb92ca263997c5c52bd9865b1a04b062d946ca92b4e2e5c55cca872295ae252f4e59031c92039fd28c72284a96cabbe52094184368a880a928a100020b3a34034e050ea88a5beda01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t679 : ℕ := Short.expand stream stride rawCell789
def rawCell790 : ℕ := by
  run_tac
    let w := short (thin 10 0x7165197f4ae38b972cc52cd0690d2ca95a9e32ab4e056aa88a09f8201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t680 : ℕ := Short.expand stream stride rawCell790
def rawCell791 : ℕ := by
  run_tac
    let w := short (thin 10 0x6c2519714ae6549727172cce810d4a315a5952aa74686a9c0a0d51141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t681 : ℕ := Short.expand stream stride rawCell791
def rawCell792 : ℕ := by
  run_tac
    let w := short (thin 28 0x226950303294d365e0d84a91c59642fb2d54aa552e94af5e29705c52b4bfa5d52b4a762d94aca52899525b1c5cad66295a6fa860e810ba0d20f946292b2a54e78ca99b421baa32a67e2850e8d02d38141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t682 : ℕ := Short.expand stream stride rawCell792
def rawCell793 : ℕ := by
  run_tac
    let w := short (thin 40 0x1659603032a8d365c0d84b71c5954a8f29c5f6592b54bd27a946a552c8a2e54943cb261a9714912b5a225cb7aca25d297cbc52bcb8a5b17f4b0a56946c5b2b594a5c32a4a838b95acc52f4df5034d29439df28c7408490690b9c8a09a5b2b676a809654a14f194b36840354650cfc5059d1a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t683 : ℕ := Short.expand stream stride rawCell793
def rawCell794 : ℕ := by
  run_tac
    let w := short (thin 10 0xd3651af14ae62d972ca52cddfd0d4e795aa502aa6d086aa8ca09f8a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t684 : ℕ := Short.expand stream stride rawCell794
def rawCell795 : ℕ := by
  run_tac
    let w := short (thin 35 0x44d288efa5e0c0ca434d9763612d871656aa3cb517d954ad52a94aa5ab0d4b868894adeb28974a59af14a92e29705fd2c695a5a316ca2652958ca9298e2e55b314ab37d40eefe860e450dd2d9533b542939e562940a8ca314e5952973c652cda10e551941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t685 : ℕ := Short.expand stream stride rawCell795
def rawCell796 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 166)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t686 : ℕ := Short.expand stream stride rawCell796
def rawCell797 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t687 : ℕ := Short.expand stream stride rawCell797
def rawCell798 : ℕ := by
  run_tac
    let w := short (thin 10 0x64a51b244ae340972c712ce77cad51e15a3c242b494568001009cd201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t688 : ℕ := Short.expand stream stride rawCell798
def rawCell799 : ℕ := by
  run_tac
    let w := short (thin 10 0x67251b1ccae6619726812ce694ad18e21aa3c2aa78286a928a0800201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t689 : ℕ := Short.expand stream stride rawCell799
def rawCell800 : ℕ := by
  run_tac
    let w := short (thin 28 0x25a9506eb2946065e0ce4a91929642c92d49ea554f34af5d2970c732b59225d2f14a72e294a5fd2899865b1a04ad63895ae1e862694abcef94f31c41347854cf0909ca315b5952a73c6550f0502d25141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t690 : ℕ := Short.expand stream stride rawCell800
def rawCell801 : ℕ := by
  run_tac
    let w := short (thin 40 0x1459606eb2a86065c0ce4b719295497729c59259285cbd5189464f52c899e54948cb29a3970c352b58725cb22ca29e697cba52bd8e65b3244b05e29465c52b4bfa5c330ca834095ac712f5c3d031d220340b40d34a54a77cab9c92099fd2b675a80a8f0a11e120b946282b2a50e78ca59e0a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t691 : ℕ := Short.expand stream stride rawCell801
def rawCell802 : ℕ := by
  run_tac
    let w := short (thin 10 0x60651ae94ae2e29725fd2ccdd50d54a95aac02ab28c569654a0cf1941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t692 : ℕ := Short.expand stream stride rawCell802
def rawCell803 : ℕ := by
  run_tac
    let w := short (thin 35 0x4b5288d9a5e1baca41819763392d864a56a5dcb5164954a172a89ea5acd1cb861c94ac8b28a79a59ae94a9639970c912c578a5a1714a22fe958cc3298d0255b1c4ab70f40e6ea860e490dcfe9533ad42952a562b00a898e20ea3c29678482e518ae2ca941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t693 : ℕ := Short.expand stream stride rawCell803
def rawCell804 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 175)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t694 : ℕ := Short.expand stream stride rawCell804
def rawCell805 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t695 : ℕ := Short.expand stream stride rawCell805
def rawCell806 : ℕ := by
  run_tac
    let w := short (thin 10 0xdd651cf34ae639972c912ccf210d1faa1a46042a63886a8f0a09e1201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t696 : ℕ := Short.expand stream stride rawCell806
def rawCell807 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 179)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t697 : ℕ := Short.expand stream stride rawCell807
def rawCell808 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 180)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t698 : ℕ := Short.expand stream stride rawCell808
def rawCell809 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 181)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t699 : ℕ := Short.expand stream stride rawCell809
def rawCell810 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t700 : ℕ := Short.expand stream stride rawCell810
def rawCell811 : ℕ := by
  run_tac
    let w := short (thin 10 0x118651b22cae72597206a54d11d0d4fe95a3ad42a83086915100bfba01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t701 : ℕ := Short.expand stream stride rawCell811
def rawCell812 : ℕ := by
  run_tac
    let w := short (thin 10 0x128251b0e4aeaad972e4b2ccff50d1c921a9fd2aaf9486906100a2a201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t702 : ℕ := Short.expand stream stride rawCell812
def rawCell813 : ℕ := by
  run_tac
    let w := short (thin 28 0x51c9506cd294efa5e2504a94619647e32d55aa554d1caf61a970c392b59165d5244a768894adeb28aab65b392cad03529b3ec860ff50ba23a0f3924133fa54ceb5099c8a1ba5b2a676a851f2902a0c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t703 : ℕ := Short.expand stream stride rawCell813
def rawCell814 : ℕ := by
  run_tac
    let w := short (thin 40 0x3189606cd2a8efa5c2504b746195524529cfc6594db4bd50b946ad52c95fe54aed4b2a30970014534104ac8551429a397cc352bd8725b322cb0a48946d112b5bd65c556ca872595a06a5767d9031cb20347440c7fa84911d0bbd8a094674370cc80a7f4a11d6a0b3914034b650ced505be5201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t704 : ℕ := Short.expand stream stride rawCell814
def rawCell815 : ℕ := by
  run_tac
    let w := short (thin 10 0xefa51b0d4ae688972deb2cde190d4d295a9df2aa72286a96ca09daa01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t705 : ℕ := Short.expand stream stride rawCell815
def rawCell816 : ℕ := by
  run_tac
    let w := short (thin 35 0xa39289f725e1b34a43be9769412d918656c914b53f195536d2a95aa5ad184b804128a15450a68e59b0d4a961c970c8b2c69225a3444a26f595955b299c965581a94b9f640ef0c861ec50da33a1386642934a56277ca89c920e9fd29675a82ce450e52d941)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t706 : ℕ := Short.expand stream stride rawCell816
def rawCell817 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 190)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t707 : ℕ := Short.expand stream stride rawCell817
def rawCell818 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 192)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t708 : ℕ := Short.expand stream stride rawCell818
def rawCell819 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t709 : ℕ := Short.expand stream stride rawCell819
def rawCell820 : ℕ := by
  run_tac
    let w := short (thin 10 0xd9a51cd1cae61c972c8b2ccdf50d1d221a40b42a72486a7f4a09d6a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t710 : ℕ := Short.expand stream stride rawCell820
def rawCell821 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 197)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t711 : ℕ := Short.expand stream stride rawCell821
def rawCell822 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 199)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t712 : ℕ := Short.expand stream stride rawCell822
def rawCell823 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t713 : ℕ := Short.expand stream stride rawCell823
def rawCell824 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t714 : ℕ := Short.expand stream stride rawCell824
def rawCell825 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 205)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t715 : ℕ := Short.expand stream stride rawCell825
def rawCell826 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3d71970000000000000000000000000000000000000000000000000000000000000000000000000,1), (0x260,2), (0x281e983408a00301dc907812581d2f0000be5ac124e01f0a34fbb98940003400000000000000000,3), (0xbcfc2dd0f248340d3ace0544000080070000000000000029206838000000001e0018000016058c11,4), (0xbece5107a7886e28f6728a08102f7dbf4b8c4bd136883549efadc3e9981988000204389300c00011,5), (0x86c0005f00020007f80030c00000cba02ca68b1c5386adb6a2e9e74d5039c3ccfd8333d74f33a590,6), (0xc4d302bee284e41bae4daa91036000d83425d2a9883bc5a94083000b341200580dd804c523ea44fe,7), (0x9c007383388e0a1ebd9a61888417d9aa4c1f25a19bf6d6b57e400649c107f162e122ed962eac7b94,8), (0x61dc9a6dcd1b813e4d9970afca5328a9c82e2bc0f6c00180ebbd948004160001d00120067400000c,9), (0x502fd0000908d82222d1af36c1971444557f5e8fa0dd14426280232516727b232c2205276c545277,10), (0x25d26bafa1d37c3a852e56293bae2adc5cab00000000000000000000180003760000200400010160,11), (0x35dcf35de9ae80e4447924675ba6120ae1618d94c4950c4474e904342f12a361efd87f290,12)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v110 : ℕ := Short.expand stream stride rawCell826
def wireM5R24S0 : ℕ × ℕ := by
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
    let y ← collect [760, 771, 778, 779, 781, 782, 783, 784, 796, 797, 804, 805]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM5R24S0 : Bundle.Follows s 1099511627776 wireM5R24S0.1 wireM5R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM5R24S1 : ℕ × ℕ := by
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
    let y ← collect [807, 808, 809, 810, 817, 818, 819, 821, 822, 823, 824, 825]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM5R24S1 : Bundle.Follows s 1099511627776 wireM5R24S1.1 wireM5R24S1.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

lemma q640 : Good s t640 := shift hs t640 1099511628833 0xcd30074e50003000e750057d7000e0011c600583a00190011ff00585e001300203a0031a5001a0020a5003202001a0020510032040015002518003333001a0025470032ea00010025630033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q641 : Good s t641 := shift hs t641 1099511628864 0xf180074e500030011520057d7000e0015bc00583a00190011c600585e00130023ca0031a5001a002476003202001a0020a50032040015002875003333001a0025180032ea00010025470033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q642 : Good s t642 := shift hs t642 1099511628832 0xd3e0074e50008000c6f0057d70005000eea0057fa001c000f1800583a0009000cd300585e0012000e9e00323f0015001067003192000a001133003290000f00114d0031f40018001152003202000d000e75003204001a0015ad0032a9000700159d00321e00050011d100324800020015bc00333300160011c60032ea000d0011ff0033b6000d001f3c0016ab00180023ca0012d8001700203a00130d000f0024760017b800090020a50013d100130020510017f6001300285d0017f4001b0025220013bb0013002523001826001400287500235e0005002518001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q643 : Good s t643 := shift hs t643 1099511628832 0xc3c00587b0010000c6f0057d7000a000eea0057fa0018000f1800583a0017000cd300585e000a00140800349f0007000e9e00323f0012000d570031ac001d000d4c0031a80003001067003192001200104e0031cd0009000da10031ba0012000dae0031a600180010f90031a5000d0011200031db0019000e570031f90002001133003290001e00114d0031f4000f0011520032020016000e7500320400100015ad0032a9000300159d00321e000d0011d100324800180015bc00333300080011c60032ea000d0011ff0033b6001d001f3c0016ab0006001edd00127c0003001b2c0012fc00060023ca0012d8001200203a00130d0017002405001a5b00090020070015e2001b002039001a8900020020a50013d100020020510017f6000b00285d0017f400010025220013bb0003002523001826000b00287500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q644 : Good s t644 := shift hs t644 1099511629825 0xee70074e500030011be0057d7000e0011d100583a00190015b100585e001300248b0031a5001a002055003202001a0024e90032040015002522003333001a0025230032ea00010028900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q645 : Good s t645 := shift hs t645 1099511629856 0xeea0074e5000300114d0057d7000e00159d00583a00190011d100585e00130024660031a5001a00248c003202001a002055003204001500285d003333001a0025220032ea00010025230033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q646 : Good s t646 := shift hs t646 1099511629824 0xfd90074e50008000e5f0057d700050011d60057fa001c000eea00583a0009000ee700585e0012000ed000323f0015001403003192000a00155e003290000f00158c0031f4001800114d003202000d0011be003204001a0019f60032a900070015ad00321e00050015e6003248000200159d00333300160011d10032ea000d0015b10033b6000d0023d70016ab00180024660012d8001700248b00130d000f00248c0017b800090020550013d100130024e90017f600130028b90017f4001b00255c0013bb0013002897001826001400285d00235e0005002522001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q647 : Good s t647 := shift hs t647 1099511629824 0xdbc00587b0010000e5f0057d7000a0011d60057fa0018000eea00583a0017000ee700585e000a0013de00349f0007000ed000323f0012000ff60031ac001d0010300031a8000300140300319200120010670031cd000900109f0031ba00120010ae0031a600180015220031a5000d0010f90031db001900111e0031f9000200155e003290001e00158c0031f4000f00114d00320200160011be00320400100019f60032a900030015ad00321e000d0015e6003248001800159d00333300080011d10032ea000d0015b10033b6001d0023d70016ab0006001f6600127c0003001fe70012fc00060024660012d8001200248b00130d00170023ca001a5b000900203a0015e2001b002453001a8900020020550013d100020024e90017f6000b0028b90017f4000100255c0013bb0003002897001826000b00285d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q648 : Good s t648 := shift hs t648 1099511630848 0x11d60074e5000300158c0057d7000e0015ad00583a00190015e600585e001300281c0031a5001a0024dc003202001a00251900320400150028b9003333001a00255c0032ea00010028970033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q649 : Good s t649 := shift hs t649 1099511629824 0xfd90074e50002000e190057e4001c000e5f0057d700040011d60057fa001b000eea00583a0016000ee700585e000d0013de00349f0015000ed000323f000a000ff60031ac000a00140300319200150010ae0031a600180010f90031db000500111e0031f9000200155e003290001300158c0031f4000900114d00320200180011be00320400110019f60032a900140015ad00321e00020015e6003248000c00159d00333300060011d10032ea000b0015b10033b6000b0023d70016ab000700281c0016fc00180023ca001a5b001b00203a0015e20013002453001a8900140024dc00139a0018002519001397001100248c0017b8000e0020550013d1000b0024e90017f6000b0028b90017f4001c00255c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q650 : Good s t650 := Bundle.recover ready fiveMask_ok wiredM5R24S0 0 (by decide) t650 q30 (by decide +kernel) (by decide +kernel)
lemma q651 : Good s t651 := shift hs t651 1099511660546 0xeda0074e500030015780057d7000e00123d00583a001900158a00585e0013001f7a0031a5001a002491003202001a00285f00320400150024fa003333001a0024f40032ea000100288b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q652 : Good s t652 := shift hs t652 1099511660608 0xefc0074e5000300153b0057d7000e0015b200583a00190011c300585e0013001edd0031a5001a0028c7003202001a0024ce0032040015002866003333001a00253f0032ea00010024fa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q653 : Good s t653 := shift hs t653 1099511660576 0xd250074e50008000e8c0057d70005000c6f0057fa001c000efc00583a0009000cae00585e0012000e9a00323f0015000d4c003192000a0015a6003290000f0011330031f4001800153b003202000d00120c003204001a00114d0032a9000700115200321e0005000e7500324800020015b200333300160011c30032ea000d00123d0033b6000d0024060016ab0018001edd0012d80017001b2c00130d000f0028c70017b800090024ce0013d100130024910017f600130024760017f4001b0020a50013bb0013002051001826001400286600235e000500253f001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q654 : Good s t654 := shift hs t654 1099511660576 0xc2200587b0010000e8c0057d7000a000c6f0057fa0018000efc00583a0017000cae00585e000a00138300349f0007000e9a00323f0012000d330031ac001d0010df0031a80003000d4c00319200120010770031cd0009000da40031ba00120011050031a60018000dae0031a5000d00112d0031db0019000e0c0031f900020015a6003290001e0011330031f4000f00153b003202001600120c003204001000114d0032a9000300115200321e000d000e7500324800180015b200333300080011c30032ea000d00123d0033b6001d0024060016ab000600237e00127c0003001fd30012fc0006001edd0012d80012001b2c00130d0017002423001a5b0009001fe10015e2001b002062001a8900020024ce0013d100020024910017f6000b0024760017f400010020a50013bb0003002051001826000b00286600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q655 : Good s t655 := shift hs t655 1099511661569 0xc8a0074e5000300115e0057d7000e000e7500583a001900114100585e0013001fe70031a5001a0020b2003202001a0024c000320400150020a5003333001a0020510032ea00010024900033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q656 : Good s t656 := shift hs t656 1099511661600 0xc6f0074e500030011330057d7000e00115200583a0019000e7500585e0013001f660031a5001a00245e003202001a0020b20032040015002476003333001a0020a50032ea00010020510033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q657 : Good s t657 := shift hs t657 1099511661568 0xd090074e50008000ea60057d70005000e5f0057fa001c000c6f00583a0009000c8a00585e0012000c5100323f0015001030003192000a001543003290000f00155e0031f40018001133003202000d00115e003204001a00158c0032a9000700114d00321e00050011be00324800020011520033330016000e750032ea000d0011410033b6000d00242a0016ab0018001f660012d80017001fe700130d000f00245e0017b800090020b20013d100130024c00017f6001300248c0017f4001b0020550013bb00130024e9001826001400247600235e00050020a5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells11 : List ℕ := [rawCell704, rawCell705, rawCell706, rawCell707, rawCell708, rawCell709, rawCell710, rawCell711, rawCell712, rawCell713, rawCell714, rawCell715, rawCell716, rawCell717, rawCell718, rawCell719, rawCell720, rawCell721, rawCell722, rawCell723, rawCell724, rawCell725, rawCell726, rawCell727, rawCell728, rawCell729, rawCell730, rawCell731, rawCell732, rawCell733, rawCell734, rawCell735, rawCell736, rawCell737, rawCell738, rawCell739, rawCell740, rawCell741, rawCell742, rawCell743, rawCell744, rawCell745, rawCell746, rawCell747, rawCell748, rawCell749, rawCell750, rawCell751, rawCell752, rawCell753, rawCell754, rawCell755, rawCell756, rawCell757, rawCell758, rawCell759, rawCell760, rawCell761, rawCell762, rawCell763, rawCell764, rawCell765, rawCell766, rawCell767]
def group11 : Short.Bucket s stream stride := ⟨cells11,by decide +kernel,directPush (x:=rawCell704) (by decide +kernel) q602 (directPush (x:=rawCell705) (by decide +kernel) p102 (directPush (x:=rawCell706) (by decide +kernel) q603 (directPush (x:=rawCell707) (by decide +kernel) p103 (directPush (x:=rawCell708) (by decide +kernel) q604 (directPush (x:=rawCell709) (by decide +kernel) q605 (directPush (x:=rawCell710) (by decide +kernel) p104 (directPush (x:=rawCell711) (by decide +kernel) q606 (directPush (x:=rawCell712) (by decide +kernel) q607 (directPush (x:=rawCell713) (by decide +kernel) q608 (directPush (x:=rawCell714) (by decide +kernel) p105 (directPush (x:=rawCell715) (by decide +kernel) q609 (directPush (x:=rawCell716) (by decide +kernel) q610 (directPush (x:=rawCell717) (by decide +kernel) q611 (directPush (x:=rawCell718) (by decide +kernel) p106 (directPush (x:=rawCell719) (by decide +kernel) q612 (directPush (x:=rawCell720) (by decide +kernel) q613 (directPush (x:=rawCell721) (by decide +kernel) q614 (directPush (x:=rawCell722) (by decide +kernel) p107 (directPush (x:=rawCell723) (by decide +kernel) q615 (directPush (x:=rawCell724) (by decide +kernel) q616 (directPush (x:=rawCell725) (by decide +kernel) q617 (directPush (x:=rawCell726) (by decide +kernel) q618 (directPush (x:=rawCell727) (by decide +kernel) q619 (directPush (x:=rawCell728) (by decide +kernel) q620 (directPush (x:=rawCell729) (by decide +kernel) q621 (directPush (x:=rawCell730) (by decide +kernel) q622 (directPush (x:=rawCell731) (by decide +kernel) q623 (directPush (x:=rawCell732) (by decide +kernel) q624 (directPush (x:=rawCell733) (by decide +kernel) q625 (directPush (x:=rawCell734) (by decide +kernel) q626 (directPush (x:=rawCell735) (by decide +kernel) q627 (directPush (x:=rawCell736) (by decide +kernel) q628 (directPush (x:=rawCell737) (by decide +kernel) p108 (directPush (x:=rawCell738) (by decide +kernel) q629 (directPush (x:=rawCell739) (by decide +kernel) q630 (directPush (x:=rawCell740) (by decide +kernel) p109 (directPush (x:=rawCell741) (by decide +kernel) q631 (directPush (x:=rawCell742) (by decide +kernel) q632 (directPush (x:=rawCell743) (by decide +kernel) q633 (directPush (x:=rawCell744) (by decide +kernel) q634 (directPush (x:=rawCell745) (by decide +kernel) q635 (directPush (x:=rawCell746) (by decide +kernel) q636 (directPush (x:=rawCell747) (by decide +kernel) q637 (directPush (x:=rawCell748) (by decide +kernel) q638 (directPush (x:=rawCell749) (by decide +kernel) q639 (directPush (x:=rawCell750) (by decide +kernel) q640 (directPush (x:=rawCell751) (by decide +kernel) q641 (directPush (x:=rawCell752) (by decide +kernel) q642 (directPush (x:=rawCell753) (by decide +kernel) q643 (directPush (x:=rawCell754) (by decide +kernel) q644 (directPush (x:=rawCell755) (by decide +kernel) q645 (directPush (x:=rawCell756) (by decide +kernel) q646 (directPush (x:=rawCell757) (by decide +kernel) q647 (directPush (x:=rawCell758) (by decide +kernel) q648 (directPush (x:=rawCell759) (by decide +kernel) q649 (directPush (x:=rawCell760) (by decide +kernel) q650 (directPush (x:=rawCell761) (by decide +kernel) q651 (directPush (x:=rawCell762) (by decide +kernel) q652 (directPush (x:=rawCell763) (by decide +kernel) q653 (directPush (x:=rawCell764) (by decide +kernel) q654 (directPush (x:=rawCell765) (by decide +kernel) q655 (directPush (x:=rawCell766) (by decide +kernel) q656 (directPush (x:=rawCell767) (by decide +kernel) q657 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q658 : Good s t658 := shift hs t658 1099511661568 0xc1200587b0010000ea60057d7000a000e5f0057fa0018000c6f00583a0017000c8a00585e000a000f9e00349f0007000c5100323f0012000d460031ac001d0010350031a800030010300031920012000d4c0031cd0009000d8c0031ba001200109e0031a600180010ae0031a5000d000dae0031db0019000dca0031f90002001543003290001e00155e0031f4000f001133003202001600115e003204001000158c0032a9000300114d00321e000d0011be00324800180011520033330008000e750032ea000d0011410033b6001d00242a0016ab000600202c00127c00030020570012fc0006001f660012d80012001fe700130d0017001edd001a5b0009001b2c0015e2001b001f7a001a8900020020b20013d100020024c00017f6000b00248c0017f400010020550013bb00030024e9001826000b00247600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q659 : Good s t659 := shift hs t659 1099511662592 0xe5f0074e5000300155e0057d7000e00114d00583a00190011be00585e00130023f20031a5001a00247f003202001a00251a003204001500248c003333001a0020550032ea00010024e90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q660 : Good s t660 := shift hs t660 1099511661568 0xd090074e50002000c4d0057e4001c000ea60057d70004000e5f0057fa001b000c6f00583a0016000c8a00585e000d000f9e00349f0015000c5100323f000a000d460031ac000a001030003192001500109e0031a60018000dae0031db0005000dca0031f90002001543003290001300155e0031f40009001133003202001800115e003204001100158c0032a9001400114d00321e00020011be003248000c0011520033330006000e750032ea000b0011410033b6000b00242a0016ab00070023f20016fc0018001edd001a5b001b001b2c0015e20013001f7a001a89001400247f00139a001800251a001397001100245e0017b8000e0020b20013d1000b0024c00017f6000b00248c0017f4001c0020550013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q661 : Good s t661 := Bundle.recover ready fiveMask_ok wiredM5R24S0 5 (by decide) t661 q42 (by decide +kernel) (by decide +kernel)
lemma q662 : Good s t662 := shift hs t662 1099511693313 0xeed0074e500030015c00057d7000e00120c00583a001900157800585e00130020570031a5001a0024d8003202001a0028a300320400150024ce003333001a0024910032ea000100285f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q663 : Good s t663 := shift hs t663 1099511693344 0xe8c0074e500030015a60057d7000e00153b00583a001900120c00585e001300202c0031a5001a002821003202001a0024d800320400150028c7003333001a0024ce0032ea00010024910033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q664 : Good s t664 := shift hs t664 1099511693312 0x106b0074e5000800120a0057d70005000ea60057fa001c000e8c00583a0009000eed00585e0012000ebb00323f0015001035003192000a0019cd003290000f0015430031f400180015a6003202000d0015c0003204001a00155e0032a9000700113300321e000500115e003248000200153b003333001600120c0032ea000d0015780033b6000d0027bc0016ab001800202c0012d8001700205700130d000f0028210017b800090024d80013d100130028a30017f6001300245e0017f4001b0020b20013bb00130024c000182600140028c700235e00050024ce001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q665 : Good s t665 := shift hs t665 1099511693312 0xdb900587b001000120a0057d7000a000ea60057fa0018000e8c00583a0017000eed00585e000a0012f400349f0007000ebb00323f0012000fe40031ac001d0013dd0031a8000300103500319200120010df0031cd000900106c0031ba00120014b20031a6001800109e0031a5000d0011050031db00190011140031f900020019cd003290001e0015430031f4000f0015a600320200160015c0003204001000155e0032a9000300113300321e000d00115e003248001800153b003333000800120c0032ea000d0015780033b6001d0027bc0016ab000600245700127c00030024c20012fc000600202c0012d8001200205700130d001700237e001a5b0009001fd30015e2001b002424001a8900020024d80013d100020028a30017f6000b00245e0017f400010020b20013bb00030024c0001826000b0028c700235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q666 : Good s t666 := shift hs t666 1099511694336 0xea60074e500030015430057d7000e00113300583a001900115e00585e00130024290031a5001a0024fb003202001a002502003204001500245e003333001a0020b20032ea00010024c00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q667 : Good s t667 := shift hs t667 1099511693312 0x106b0074e50002000e410057e4001c00120a0057d70004000ea60057fa001b000e8c00583a0016000eed00585e000d0012f400349f0015000ebb00323f000a000fe40031ac000a00103500319200150014b20031a600180011050031db00050011140031f900020019cd00329000130015430031f400090015a600320200180015c0003204001100155e0032a9001400113300321e000200115e003248000c00153b003333000600120c0032ea000b0015780033b6000b0027bc0016ab00070024290016fc001800237e001a5b001b001fd30015e20013002424001a8900140024fb00139a001800250200139700110028210017b8000e0024d80013d1000b0028a30017f6000b00245e0017f4001c0020b20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q668 : Good s t668 := Bundle.recover ready fiveMask_ok wiredM5R24S0 10 (by decide) t668 q140 (by decide +kernel) (by decide +kernel)
lemma q669 : Good s t669 := Bundle.recover ready fiveMask_ok wiredM5R24S0 15 (by decide) t669 q127 (by decide +kernel) (by decide +kernel)
lemma q670 : Good s t670 := shift hs t670 1099511726080 0x120a0074e500030019cd0057d7000e0015a600583a00190015c000585e00130024000031a5001a002892003202001a0028a60032040015002821003333001a0024d80032ea00010028a30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q671 : Good s t671 := Bundle.recover ready fiveMask_ok wiredM5R24S0 20 (by decide) t671 q124 (by decide +kernel) (by decide +kernel)
lemma q672 : Good s t672 := Bundle.recover ready fiveMask_ok wiredM5R24S0 25 (by decide) t672 q125 (by decide +kernel) (by decide +kernel)
lemma q673 : Good s t673 := Bundle.recover ready fiveMask_ok wiredM5R24S0 30 (by decide) t673 q126 (by decide +kernel) (by decide +kernel)
lemma q674 : Good s t674 := Bundle.recover ready fiveMask_ok wiredM5R24S0 35 (by decide) t674 p26 (by decide +kernel) (by decide +kernel)
lemma q675 : Good s t675 := shift hs t675 1099512676354 0xfa50074e500030011040057d7000e0011de00583a001900164800585e00130024170031a5001a002062003202001a0023fc0032040015002496003333001a0024df0032ea000100287a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q676 : Good s t676 := shift hs t676 1099512676385 0xcf50074e50003000e0c0057d7000e0011ee00583a00190011de00585e0013001ff20031a5001a001fe1003202001a00206200320400150024c5003333001a0024960032ea00010024df0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q677 : Good s t677 := shift hs t677 1099512676416 0xf4c0074e5000300112d0057d7000e00158500583a00190011ee00585e00130023f30031a5001a002423003202001a001fe1003204001500283d003333001a0024c50032ea00010024960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q678 : Good s t678 := shift hs t678 1099512676384 0xd3b0074e50008000c680057d70005000c7c0057fa001c000f4c00583a0009000cf500585e0012000ee200323f0015000d57003192000a001105003290000f000dae0031f4001800112d003202000d000e0c003204001a0010f90032a9000700112000321e0005000e57003248000200158500333300160011ee0032ea000d0011de0033b6000d0023f80016ab00180023f30012d80017001ff200130d000f0024230017b80009001fe10013d100130020620017f600130024050017f4001b0020070013bb0013002039001826001400283d00235e00050024c5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q679 : Good s t679 := shift hs t679 1099512676384 0xc3f00587b0010000c680057d7000a000c7c0057fa0018000f4c00583a0017000cf500585e000a00142200349f0007000ee200323f001200104b0031ac001d000d330031a80003000d5700319200120010620031cd0009000d830031ba00120010e80031a600180011540031a5000d0015790031db00190011f10031f90002001105003290001e000dae0031f4000f00112d0032020016000e0c00320400100010f90032a9000300112000321e000d000e57003248001800158500333300080011ee0032ea000d0011de0033b6001d0023f80016ab00060023f400127c0003001f940012fc00060023f30012d80012001ff200130d001700282c001a5b000900247a0015e2001b0024b6001a890002001fe10013d100020020620017f6000b0024050017f400010020070013bb0003002039001826000b00283d00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q680 : Good s t680 := shift hs t680 1099512677377 0xc910074e50003000dca0057d7000e000e5700583a001900112e00585e001300247c0031a5001a001b2c003202001a001f7a0032040015002007003333001a0020390032ea00010024520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q681 : Good s t681 := shift hs t681 1099512677408 0xc7c0074e50003000dae0057d7000e00112000583a0019000e5700585e00130024020031a5001a001edd003202001a001b2c0032040015002405003333001a0020070032ea00010020390033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q682 : Good s t682 := shift hs t682 1099512677376 0xcf20074e50008000c4d0057d70005000e190057fa001c000c7c00583a0009000c9100585e0012000c4900323f0015000ff6003192000a00109e003290000f0010ae0031f40018000dae003202000d000dca003204001a0015220032a900070010f900321e000500111e00324800020011200033330016000e570032ea000d00112e0033b6000d0023df0016ab00180024020012d8001700247c00130d000f001edd0017b80009001b2c0013d10013001f7a0017f600130023ca0017f4001b00203a0013bb0013002453001826001400240500235e0005002007001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q683 : Good s t683 := shift hs t683 1099512677376 0xc3100587b0010000c4d0057d7000a000e190057fa0018000c7c00583a0017000c9100585e000a00101300349f0007000c4900323f00120010360031ac001d000d460031a80003000ff60031920012000d570031cd0009000d530031ba00120010e60031a600180015140031a5000d0011540031db00190011c10031f9000200109e003290001e0010ae0031f4000f000dae0032020016000dca00320400100015220032a900030010f900321e000d00111e00324800180011200033330008000e570032ea000d00112e0033b6001d0023df0016ab0006001f3c00127c0003001f760012fc00060024020012d8001200247c00130d00170023f3001a5b0009001ff20015e2001b002417001a890002001b2c0013d10002001f7a0017f6000b0023ca0017f4000100203a0013bb0003002453001826000b00240500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q684 : Good s t684 := shift hs t684 1099512678400 0xe190074e500030010ae0057d7000e0010f900583a001900111e00585e00130027e10031a5001a001f66003202001a001fe700320400150023ca003333001a00203a0032ea00010024530033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q685 : Good s t685 := shift hs t685 1099512677376 0xcf20074e50002000e8a0057e4001c000c4d0057d70004000e190057fa001b000c7c00583a0016000c9100585e000d00101300349f0015000c4900323f000a0010360031ac000a000ff600319200150010e60031a600180011540031db00050011c10031f9000200109e00329000130010ae0031f40009000dae0032020018000dca00320400110015220032a900140010f900321e000200111e003248000c0011200033330006000e570032ea000b00112e0033b6000b0023df0016ab00070027e10016fc00180023f3001a5b001b001ff20015e20013002417001a890014001f6600139a0018001fe70013970011001edd0017b8000e001b2c0013d1000b001f7a0017f6000b0023ca0017f4001c00203a0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q686 : Good s t686 := Bundle.recover ready fiveMask_ok wiredM5R24S0 40 (by decide) t686 q139 (by decide +kernel) (by decide +kernel)
lemma q687 : Good s t687 := Bundle.recover ready fiveMask_ok wiredM5R24S0 45 (by decide) t687 p27 (by decide +kernel) (by decide +kernel)
lemma q688 : Good s t688 := shift hs t688 1099512709121 0xc5e0074e500030011140057d7000e000e0c00583a001900110400585e0013001f760031a5001a001fd3003202001a0024240032040015001fe1003333001a0020620032ea00010023fc0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q689 : Good s t689 := shift hs t689 1099512709152 0xc680074e500030011050057d7000e00112d00583a0019000e0c00585e0013001f3c0031a5001a00237e003202001a001fd30032040015002423003333001a001fe10032ea00010020620033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q690 : Good s t690 := shift hs t690 1099512709120 0xd260074e50008000e410057d70005000c4d0057fa001c000c6800583a0009000c5e00585e0012000c3000323f0015000d46003192000a0014b2003290000f00109e0031f40018001105003202000d001114003204001a0010ae0032a90007000dae00321e0005000dca003248000200112d0033330016000e0c0032ea000d0011040033b6000d0027710016ab0018001f3c0012d80017001f7600130d000f00237e0017b80009001fd30013d100130024240017f60013001edd0017f4001b001b2c0013bb0013001f7a001826001400242300235e0005001fe1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q691 : Good s t691 := shift hs t691 1099512709120 0xc1100587b0010000e410057d7000a000c4d0057fa0018000c6800583a0017000c5e00585e000a000f8700349f0007000c3000323f0012000fd70031ac001d000fe40031a80003000d460031920012000d330031cd0009000d5d0031ba001200146f0031a600180010e60031a5000d0010e80031db00190011110031f900020014b2003290001e00109e0031f4000f001105003202001600111400320400100010ae0032a90003000dae00321e000d000dca003248001800112d0033330008000e0c0032ea000d0011040033b6001d0027710016ab000600240600127c000300246d0012fc0006001f3c0012d80012001f7600130d00170023f4001a5b0009001f940015e2001b00240f001a890002001fd30013d100020024240017f6000b001edd0017f40001001b2c0013bb0003001f7a001826000b00242300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q692 : Good s t692 := shift hs t692 1099512710144 0xc4d0074e5000300109e0057d7000e000dae00583a0019000dca00585e00130023d70031a5001a00202c003202001a0020570032040015001edd003333001a001b2c0032ea0001001f7a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q693 : Good s t693 := shift hs t693 1099512709120 0xd260074e50002000e320057e4001c000e410057d70004000c4d0057fa001b000c6800583a0016000c5e00585e000d000f8700349f0015000c3000323f000a000fd70031ac000a000d46003192001500146f0031a600180010e80031db00050011110031f900020014b2003290001300109e0031f40009001105003202001800111400320400110010ae0032a90014000dae00321e0002000dca003248000c00112d0033330006000e0c0032ea000b0011040033b6000b0027710016ab00070023d70016fc00180023f4001a5b001b001f940015e2001300240f001a89001400202c00139a0018002057001397001100237e0017b8000e001fd30013d1000b0024240017f6000b001edd0017f4001c001b2c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q694 : Good s t694 := Bundle.recover ready fiveMask_ok wiredM5R24S0 50 (by decide) t694 q147 (by decide +kernel) (by decide +kernel)
lemma q695 : Good s t695 := Bundle.recover ready fiveMask_ok wiredM5R24S0 55 (by decide) t695 p28 (by decide +kernel) (by decide +kernel)
lemma q696 : Good s t696 := shift hs t696 1099512741888 0xe410074e500030014b20057d7000e00110500583a001900111400585e001300242a0031a5001a002457003202001a0024c2003204001500237e003333001a001fd30032ea00010024240033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q697 : Good s t697 := Bundle.recover ready fiveMask_ok wiredM5R24S1 0 (by decide) t697 q150 (by decide +kernel) (by decide +kernel)
lemma q698 : Good s t698 := Bundle.recover ready fiveMask_ok wiredM5R24S1 5 (by decide) t698 q151 (by decide +kernel) (by decide +kernel)
lemma q699 : Good s t699 := Bundle.recover ready fiveMask_ok wiredM5R24S1 10 (by decide) t699 q152 (by decide +kernel) (by decide +kernel)
lemma q700 : Good s t700 := Bundle.recover ready fiveMask_ok wiredM5R24S1 15 (by decide) t700 p29 (by decide +kernel) (by decide +kernel)
lemma q701 : Good s t701 := shift hs t701 1099513724929 0xf2d0074e500030011110057d7000e0011f100583a00190015cc00585e00130024a90031a5001a001f94003202001a00240f003204001500247a003333001a0024b60032ea00010028590033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q702 : Good s t702 := shift hs t702 1099513724960 0xf6c0074e500030010e80057d7000e00157900583a00190011f100585e001300245f0031a5001a0023f4003202001a001f94003204001500282c003333001a00247a0032ea00010024b60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q703 : Good s t703 := shift hs t703 1099513724928 0xfe80074e50008000e320057d70005000e8a0057fa001c000f6c00583a0009000f2d00585e0012000ebd00323f0015001036003192000a00146f003290000f0010e60031f400180010e8003202000d001111003204001a0015140032a9000700115400321e00050011c1003248000200157900333300160011f10032ea000d0015cc0033b6000d002a580016ab001800245f0012d800170024a900130d000f0023f40017b80009001f940013d1001300240f0017f600130023f30017f4001b001ff20013bb0013002417001826001400282c00235e000500247a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q704 : Good s t704 := shift hs t704 1099513724928 0xde400587b0010000e320057d7000a000e8a0057fa0018000f6c00583a0017000f2d00585e000a0013ee00349f0007000ebd00323f00120014820031ac001d000fd70031a80003001036003192001200104b0031cd00090010a60031ba00120014fc0031a600180015a10031a5000d0015d80031db00190016410031f9000200146f003290001e0010e60031f4000f0010e8003202001600111100320400100015140032a9000300115400321e000d0011c1003248001800157900333300080011f10032ea000d0015cc0033b6001d002a580016ab00060023f800127c00030024d60012fc000600245f0012d800120024a900130d0017002813001a5b00090024c90015e2001b0028c8001a890002001f940013d1000200240f0017f6000b0023f30017f40001001ff20013bb0003002417001826000b00282c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q705 : Good s t705 := shift hs t705 1099513725952 0xe8a0074e500030010e60057d7000e00115400583a00190011c100585e00130027e80031a5001a001f3c003202001a001f7600320400150023f3003333001a001ff20032ea00010024170033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q706 : Good s t706 := shift hs t706 1099513724928 0xfe80074e500020012a80057e4001c000e320057d70004000e8a0057fa001b000f6c00583a0016000f2d00585e000d0013ee00349f0015000ebd00323f000a0014820031ac000a00103600319200150014fc0031a600180015d80031db00050016410031f9000200146f00329000130010e60031f400090010e8003202001800111100320400110015140032a9001400115400321e00020011c1003248000c00157900333300060011f10032ea000b0015cc0033b6000b002a580016ab00070027e80016fc0018002813001a5b001b0024c90015e200130028c8001a890014001f3c00139a0018001f7600139700110023f40017b8000e001f940013d1000b00240f0017f6000b0023f30017f4001c001ff20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q707 : Good s t707 := Bundle.recover ready fiveMask_ok wiredM5R24S1 20 (by decide) t707 p30 (by decide +kernel) (by decide +kernel)
lemma q708 : Good s t708 := Bundle.recover ready fiveMask_ok wiredM5R24S1 25 (by decide) t708 p31 (by decide +kernel) (by decide +kernel)
lemma q709 : Good s t709 := Bundle.recover ready fiveMask_ok wiredM5R24S1 30 (by decide) t709 p32 (by decide +kernel) (by decide +kernel)
lemma q710 : Good s t710 := shift hs t710 1099513757696 0xe320074e5000300146f0057d7000e0010e800583a001900111100585e00130023df0031a5001a002406003202001a00246d00320400150023f4003333001a001f940032ea000100240f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q711 : Good s t711 := Bundle.recover ready fiveMask_ok wiredM5R24S1 35 (by decide) t711 p33 (by decide +kernel) (by decide +kernel)
lemma q712 : Good s t712 := Bundle.recover ready fiveMask_ok wiredM5R24S1 40 (by decide) t712 p34 (by decide +kernel) (by decide +kernel)
lemma q713 : Good s t713 := Bundle.recover ready fiveMask_ok wiredM5R24S1 45 (by decide) t713 p35 (by decide +kernel) (by decide +kernel)
lemma q714 : Good s t714 := Bundle.recover ready fiveMask_ok wiredM5R24S1 50 (by decide) t714 p36 (by decide +kernel) (by decide +kernel)
lemma q715 : Good s t715 := Bundle.recover ready fiveMask_ok wiredM5R24S1 55 (by decide) t715 p37 (by decide +kernel) (by decide +kernel)
lemma p110 : Good s v110 := Short.verify (d:=stride) hs stream_ok v110 [(0x3d71970000000000000000000000000000000000000000000000000000000000000000000000000,packedGroup1), (0x260,packedGroup2), (0x281e983408a00301dc907812581d2f0000be5ac124e01f0a34fbb98940003400000000000000000,packedGroup3), (0xbcfc2dd0f248340d3ace0544000080070000000000000029206838000000001e0018000016058c11,group4), (0xbece5107a7886e28f6728a08102f7dbf4b8c4bd136883549efadc3e9981988000204389300c00011,group5), (0x86c0005f00020007f80030c00000cba02ca68b1c5386adb6a2e9e74d5039c3ccfd8333d74f33a590,group6), (0xc4d302bee284e41bae4daa91036000d83425d2a9883bc5a94083000b341200580dd804c523ea44fe,group7), (0x9c007383388e0a1ebd9a61888417d9aa4c1f25a19bf6d6b57e400649c107f162e122ed962eac7b94,group8), (0x61dc9a6dcd1b813e4d9970afca5328a9c82e2bc0f6c00180ebbd948004160001d00120067400000c,group9), (0x502fd0000908d82222d1af36c1971444557f5e8fa0dd14426280232516727b232c2205276c545277,group10), (0x25d26bafa1d37c3a852e56293bae2adc5cab00000000000000000000180003760000200400010160,group11)] (Packet.join (Packet.join (Packet.add 16 q658 (Packet.add 20 q659 (Packet.add 28 q660 (Packet.add 15 q661 (Packet.add 24 q662 (Packet.add 30 q663 (Packet.add 27 q664 (Packet.add 3 q665 (Packet.add 22 q666 (Packet.add 17 q667 (Packet.add 10 q668 (Packet.add 2 q669 (Packet.add 15 q670 (Packet.add 1 q671 (Packet.add 13 q672 (Packet.add 8 q673 (partial_zero s))))))))))))))))) (Packet.add 16 q674 (Packet.add 20 q675 (Packet.add 19 q676 (Packet.add 14 q677 (Packet.add 4 q678 (Packet.add 2 q679 (Packet.add 3 q680 (Packet.add 10 q681 (Packet.add 9 q682 (Packet.add 2 q683 (Packet.add 19 q684 (Packet.add 18 q685 (Packet.add 13 q686 (Packet.add 12 q687 (Packet.add 24 q688 (Packet.add 2 q689 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 14 q690 (Packet.add 5 q691 (Packet.add 8 q692 (Packet.add 2 q693 (Packet.add 6 q694 (Packet.add 29 q695 (Packet.add 22 q696 (Packet.add 14 q697 (Packet.add 6 q698 (Packet.add 18 q699 (Packet.add 4 q700 (Packet.add 15 q701 (Packet.add 4 q702 (Packet.add 2 q703 (Packet.add 25 q704 (Packet.add 1 q705 (partial_zero s))))))))))))))))) (Packet.add 8 q706 (Packet.add 23 q707 (Packet.add 6 q708 (Packet.add 29 q709 (Packet.add 29 q710 (Packet.add 26 q711 (Packet.add 28 q712 (Packet.add 25 q713 (Packet.add 29 q714 (Packet.add 26 q715 (partial_zero s))))))))))))) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
