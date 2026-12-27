module
public import FirstSliceBulk019M00012
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell1880 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 808)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1667 : ℕ := Short.expand stream stride rawCell1880
def rawCell1881 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 809)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1668 : ℕ := Short.expand stream stride rawCell1881
def rawCell1882 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1669 : ℕ := Short.expand stream stride rawCell1882
def rawCell1883 : ℕ := by
  run_tac
    let w := short (thin 10 0xd4a19d6a0e454432fee84dbcdad192b5a6fb6aaeaed69e1da08e5c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1670 : ℕ := Short.expand stream stride rawCell1883
def rawCell1884 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c9651cfe94e4184328a884cc9dad1b935a3256aafa6d69d5da0bc3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1671 : ℕ := Short.expand stream stride rawCell1884
def rawCell1885 : ℕ := by
  run_tac
    let w := short (thin 10 0x2ab6519c920e7ca43283084da31ad38235a3726aa263069f4da0babb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1672 : ℕ := Short.expand stream stride rawCell1885
def rawCell1886 : ℕ := by
  run_tac
    let w := short (thin 28 0x4a0950c39295a225e556ca9725965428556130a51d220f9a52b07248367f4ad1d020739140b4b6509f290b20c20d45441b2ead61a31ab993b4f7046926e4d4cc95a9b54b5b3446a666ad504c602be9b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1673 : ℕ := Short.expand stream stride rawCell1886
def rawCell1887 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bd651cef94ea5b2b276a84dc69ad003b5a2f76aa688d68cd5a0b76341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1674 : ℕ := Short.expand stream stride rawCell1887
def rawCell1888 : ℕ := by
  run_tac
    let w := short (thin 28 0x3be950c352969225e3444a96f5964a285548c5051e420f37543134a53677cad3bfa073a040a834808e450b52d94d3b541ac9cd61ad5abb8d34f30569200ed4cbdda9b6735b34e6a6dc0d51aa5a29a2341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1675 : ℕ := Short.expand stream stride rawCell1888
def rawCell1889 : ℕ := by
  run_tac
    let w := short (thin 40 0x56a960c352aa9225c3444b76f595408881d450a916321d7f828646284a130a4c5215237d430f0c834ff50ca23a023c843c6ea83e694ab4ef95077f4067408350690c1c8a08a5b29a76a875939a3175b432de68cd6ad49c69abb463493276b6de6d0801da117bb4b6ce68269cd0db81a5b54b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1676 : ℕ := Short.expand stream stride rawCell1889
def rawCell1890 : ℕ := by
  run_tac
    let w := short (thin 10 0x2922519baa0e3a043283484c2d20d17cb5a3116aad9cd68d39a0b70341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1677 : ℕ := Short.expand stream stride rawCell1890
def rawCell1891 : ℕ := by
  run_tac
    let w := short (thin 35 0x77d288028ae30d4a4a48976d112d9bd65682221551429458c8288c50a9bea183fd40a88e808f21099baa099a52b13be545dfd0a1d020241a41872281a96ca59daa0b64e68e169061a31ad993b536f36a85f2d60c45a8982b4e0076965eed2db39ae1a7341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1678 : ℕ := Short.expand stream stride rawCell1891
def rawCell1892 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 796)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1679 : ℕ := Short.expand stream stride rawCell1892
def rawCell1893 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 818)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1680 : ℕ := Short.expand stream stride rawCell1893
def rawCell1894 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 819)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1681 : ℕ := Short.expand stream stride rawCell1894
def rawCell1895 : ℕ := by
  run_tac
    let w := short (thin 10 0x191651a05a0e9fd2b275a84cb79ad1ac35a70d6aa6e4d68c95a0b7db41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1682 : ℕ := Short.expand stream stride rawCell1895
def rawCell1896 : ℕ := by
  run_tac
    let w := short (thin 10 0x1872519d220e3924333fa54cbadad35db5a3586aae08d68dc9a0992b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1683 : ℕ := Short.expand stream stride rawCell1896
def rawCell1897 : ℕ := by
  run_tac
    let w := short (thin 28 0x36695134729586a5e30e4a9645964a78555fe0a53ad20f3c843074883502d0d1baa079a528b3be508e490b4fe94d3ad41a09f060badab96f34f6bb6926b0d4dc35a9982b5b0076a65eed51c11a29b9341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1684 : ℕ := Short.expand stream stride rawCell1897
def rawCell1898 : ℕ := by
  run_tac
    let w := short (thin 40 0x50b9613472a986a5c30e4b764595554c51d4f0a90fba1d237406ff054a06ca4c6515270f4306fa834e590ca3a20275a43c79083ce910b205a1037540734a53677cac1c92089fd29a75a87413e03347b436dd68c5d6d48b79abb503493246b6e58d08d61a1386b4b30568200ed0cbdda5b82341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1685 : ℕ := Short.expand stream stride rawCell1898
def rawCell1899 : ℕ := by
  run_tac
    let w := short (thin 10 0x186a519e420e9a52b33be54d9b5ad17ab5a3216aa60ad6801da097bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1686 : ℕ := Short.expand stream stride rawCell1899
def rawCell1900 : ℕ := by
  run_tac
    let w := short (thin 35 0x6cd28a8c25e4d1ca461a976c392d991656d5315553c2943ee829fe0aab87a1839640a8e8809d69099e42093a4430816844dd50a4d29429df29872481a7f4a59d6a0b04f80ecdad61a81ad99235372c6a85ead60c85a8b5db4e358696e1ad2cc15ae003b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1687 : ℕ := Short.expand stream stride rawCell1900
def rawCell1901 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 804)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1688 : ℕ := Short.expand stream stride rawCell1901
def rawCell1902 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 805)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1689 : ℕ := Short.expand stream stride rawCell1902
def rawCell1903 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 824)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1690 : ℕ := Short.expand stream stride rawCell1903
def rawCell1904 : ℕ := by
  run_tac
    let w := short (thin 10 0x268e51bad20e3a443281684da91ad39435a6f96aad76d68d61a0b86b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1691 : ℕ := Short.expand stream stride rawCell1904
def rawCell1905 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 807)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1692 : ℕ := Short.expand stream stride rawCell1905
def rawCell1906 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5004f016055c090125501408e0194d8000bf65b468cb82d00343474b80004800000000000000000,3), (0xdef1ddce154814073e7d01f20000600500000000003200490040040000130034004400000a06f019,4), (0x9d1f08b7a4eb70ef4b3a5c2601cc64b5b4f7eacccbb4a30858b3d69c74163800a9ee2b6259d01bca,5), (0xdca60f76a00140000000944000024f58043801b11613b6800134a52c036a88954d36010a2bb49a87,6), (0x89713788678fb303933605000170170576044c16983870ad91,7), (0xd01c000000000190041b002ca00000000000000000000,9), (0x2800000000000000000000000000000000000000000000000000000000000000000000,10), (0x19953875251644b5400000000000078000000000000,11), (0x457b3c6a2cc367981cde341620761b9063745d24f5df954c19a10160000000000000000000000000,13), (0x7ecec682112bfd1b23631e9cc6e63aa0a2f2a5a2521253aef72026e184bdd173082152dc4e613139,14), (0x59b67ad2e9d0f43c8a7d4b8c78820be9ae2ae26af008e098e3c13203001102400078000026000000,15), (0x8000500005000002c0401200000a61d35a617010d581a2553f5402be129aefe92eac01f589634b,16), (0xd5c624ba27bd13b565f8b8c99508a38c54ee914a7481737b2b8cb670000074400003c00000000120,17), (0xbc400c0011002e000b200608db6c0000270e900651b0bda47244e04c0e022ac30c2562a5361615c0,18), (0x21015c98d9b0009e01ed02405d000f04420cd800b800a022600301a302e100f206d4f10155305d20,19), (0x1c00640002ba0e80804001d1df84cd68ebdf8a0e8a568787d7955c20fede842cb258c11a0,20), (0x301a002402001405400a0017712c02cc1d03a200000a003207800001814ba7cd63d000000080000,21), (0x6d00034a00002200004c047003028903c80f301e062c0,22), (0x4754c4ea06b6a0ef0e05d34000490000c00a00021893b8000004c000000000400002400000000000,28), (0x383be51e5adf8120348b6f80bdb61a9baec76545dcfa7755d96b8311e3dbc59,29)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v213 : ℕ := Short.expand stream stride rawCell1906
def rawCell1907 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1693 : ℕ := Short.expand stream stride rawCell1907
def rawCell1908 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 301)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1694 : ℕ := Short.expand stream stride rawCell1908
def rawCell1909 : ℕ := by
  run_tac
    let w := short (thin 10 0x281251a67a0e56043316a84e7e1ad2deb5a9e06ab4ded6aaa5a0a56401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1695 : ℕ := Short.expand stream stride rawCell1909
def rawCell1910 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a025187220e549432ac084d6d1ad2df35a5bd6ab4aed6a9bda0d54b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1696 : ℕ := Short.expand stream stride rawCell1910
def rawCell1911 : ℕ := by
  run_tac
    let w := short (thin 10 0x27e651a6820e87c432a9284e6e1ad4dbb5a5be6aa8c506a95da0d37b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1697 : ℕ := Short.expand stream stride rawCell1911
def rawCell1912 : ℕ := by
  run_tac
    let w := short (thin 28 0x305950c332958865e4fcca9680964f468556d10526ba0f00e4309a08343910d265a074ad40a1dc80a1f10b2a4a0d56041b354d626e1abada34f9b7692b7cd4d6f5a9cd835b5b16a6bd0d5118a02d2bb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1698 : ℕ := Short.expand stream stride rawCell1912
def rawCell1913 : ℕ := by
  run_tac
    let w := short (thin 40 0xab5960c332a98865c4fccb76809548d251de8d0949d21d51d406b6884a40504afaa124974309488361a50ca99a024d743c01c83d3410b0722104cb40695a8343b90c43e20854941aac08766a9a34d93435ac68d370d496d1aba0ec09a3d6b74a0d096f9a12deb4b9b0682b62d0d7a1a5a31401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1699 : ℕ := Short.expand stream stride rawCell1913
def rawCell1914 : ℕ := by
  run_tac
    let w := short (thin 10 0x195651831a0e0ee4329e284e875ad12035a5996aab62d697a1a0cebb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1700 : ℕ := Short.expand stream stride rawCell1914
def rawCell1915 : ℕ := by
  run_tac
    let w := short (thin 10 0x18865180720e4ad4321dc84e729ad2ab35a2406ab360d696c5a0af4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1701 : ℕ := Short.expand stream stride rawCell1915
def rawCell1916 : ℕ := by
  run_tac
    let w := short (thin 28 0x2c5950bad29686a5e310ca965596481c8563b905275a0f4d443001c83418d0d437a074cb40aa868092b50b07720d4f141b336d62729abd0eb4f556692480d4d665a9d0535b5f66a7446d526c1a2ad8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1702 : ℕ := Short.expand stream stride rawCell1916
def rawCell1917 : ℕ := by
  run_tac
    let w := short (thin 40 0x432a0bad2aa86a5c310cb765595552f29d0390949621d5784071dc8496d104afea1243c4310588352910ca942024eb43c9a883c0390b031a1086f40699683550d0c256a080ee41a9e287666da329f34358168d394d4a875abcdc3495b46b73f0d08901a12ccb4ba0a682becd0e88da5cd8341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1703 : ℕ := Short.expand stream stride rawCell1917
def rawCell1918 : ℕ := by
  run_tac
    let w := short (thin 10 0x286a51a6a20e4cb432a8684d03e0d2a135a5bc6ab414d697d9a0d11b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1704 : ℕ := Short.expand stream stride rawCell1918
def rawCell1919 : ℕ := by
  run_tac
    let w := short (thin 35 0x58b28a8de5e2eb4a4a1a976c432d995656d4bcb540e41525882a3b90aa1e2184a440aa508093ad09a6a20900e4300c68461bd0a265a0254341895a8183b905a78a0b99b68e81f0626e1adada3539f86a8a84d616f1a8aab34e240696b32d2e829ae2fb341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1705 : ℕ := Short.expand stream stride rawCell1919
def rawCell1920 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 665)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1706 : ℕ := Short.expand stream stride rawCell1920
def rawCell1921 : ℕ := by
  run_tac
    let w := short (thin 10 0x188251a8820e0e443299e84d605ad2ef35a9fb6aab7cd696f5a0cf0341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1707 : ℕ := Short.expand stream stride rawCell1921
def rawCell1922 : ℕ := by
  run_tac
    let w := short (thin 10 0x186651a6ba0e4d04321c884d4f9ad4f535a5de6ab36ed696f9a0adeb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1708 : ℕ := Short.expand stream stride rawCell1922
def rawCell1923 : ℕ := by
  run_tac
    let w := short (thin 28 0x32b9513c929575a5e30cca96209648148555e10547820f4eb4309ae8354410d26a20700e40a0c68093410b07220d4cf41a84b0614f9abac0b4f9ea692bbcd4e7eda9aab35b2406a6b32d526dda2adf341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1709 : ℕ := Short.expand stream stride rawCell1923
def rawCell1924 : ℕ := by
  run_tac
    let w := short (thin 40 0x132a13c92a975a5c30ccb762095554b29d02909493a1d954406af084947504af1a1287743087883525d0ca71a028f043c9d683d35d0b2882104d440601c83418d0c2682080e441a99e875096034e2b43a3768ca7cd49605abcd93495ac6b73c2d09779a14fdb4b556682480d0d665a5cdbb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1710 : ℕ := Short.expand stream stride rawCell1924
def rawCell1925 : ℕ := by
  run_tac
    let w := short (thin 10 0x175a51a75a0e00e4320c684e6bdad2b0b5a5606aaaacd68901a0accb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1711 : ℕ := Short.expand stream stride rawCell1925
def rawCell1926 : ℕ := by
  run_tac
    let w := short (thin 35 0x65728a6e25e4f24a45d6976c332d988256d52cb540a41524e8295e10ac3ba1849740a9c680a3c109a75a094d7430a208453510a0072020634189a081839105a67a0b42580f35ed626c9adad63539e16a8ac2d61581a8cf534e5de6973f6d2d559ae120341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1712 : ℕ := Short.expand stream stride rawCell1926
def rawCell1927 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 673)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1713 : ℕ := Short.expand stream stride rawCell1927
def rawCell1928 : ℕ := by
  run_tac
    let w := short (thin 10 0x279251c7820e4d7432a2084e76dad51b35a9fe6ab3d4d69779a0cfdb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1714 : ℕ := Short.expand stream stride rawCell1928
def rawCell1929 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 676)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1715 : ℕ := Short.expand stream stride rawCell1929
def rawCell1930 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 677)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1716 : ℕ := Short.expand stream stride rawCell1930
def rawCell1931 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 678)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1717 : ℕ := Short.expand stream stride rawCell1931
def rawCell1932 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 679)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1718 : ℕ := Short.expand stream stride rawCell1932
def rawCell1933 : ℕ := by
  run_tac
    let w := short (thin 10 0x292a51a71a0e53343310884e7bdad2d635a9e16ab47ad6a941a0a23401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1719 : ℕ := Short.expand stream stride rawCell1933
def rawCell1934 : ℕ := by
  run_tac
    let w := short (thin 10 0x271651a4ba0e869432a6684e6a5ad4d935a5ac6aa83b06a8f5a0d28341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1720 : ℕ := Short.expand stream stride rawCell1934
def rawCell1935 : ℕ := by
  run_tac
    let w := short (thin 28 0x6059513712968de5e4e2ca9a4a964f6e8564b10543ba0f43c43092e83538d0d4162074a440aa5080a1a50b299a0d88441a9dd0626a5abcf7b4f9b2692b58d4e785a9cdc35b5b46a73f0d5107602d1eb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1721 : ℕ := Short.expand stream stride rawCell1935
def rawCell1936 : ℕ := by
  run_tac
    let w := short (thin 10 0x28de51a1e20e4a4432a5084cff60d29f35a5816ab370d696d1a0cfc341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1722 : ℕ := Short.expand stream stride rawCell1936
def rawCell1937 : ℕ := by
  run_tac
    let w := short (thin 35 0xc0b288f50ae4dc4a4a3797738b2da92a56a081557b7414301aaa4b10ac4121884d40b14880a1dd09a1e2094974309c68460b10a2522025284190d28194cd05c4220b4ee80e7fb0610860dd2735341e828a7cd61605a8cd934e5ac6973c2d2e6e1ae2da341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1723 : ℕ := Short.expand stream stride rawCell1937
def rawCell1938 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 686)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1724 : ℕ := Short.expand stream stride rawCell1938
def rawCell1939 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 687)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1725 : ℕ := Short.expand stream stride rawCell1939
def rawCell1940 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 688)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1726 : ℕ := Short.expand stream stride rawCell1940
def rawCell1941 : ℕ := by
  run_tac
    let w := short (thin 10 0x26e251c3ba0e4974329c684e66dad4e2b5aa376ab364d696b1a0cf0b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1727 : ℕ := Short.expand stream stride rawCell1941
def rawCell1942 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 696)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1728 : ℕ := Short.expand stream stride rawCell1942
def rawCell1943 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 691)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1729 : ℕ := Short.expand stream stride rawCell1943
def rawCell1944 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 692)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1730 : ℕ := Short.expand stream stride rawCell1944
def rawCell1945 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 693)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1731 : ℕ := Short.expand stream stride rawCell1945
def rawCell1946 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1233)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1732 : ℕ := Short.expand stream stride rawCell1946
def rawCell1947 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1236)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1733 : ℕ := Short.expand stream stride rawCell1947
def rawCell1948 : ℕ := by
  run_tac
    let w := short (thin 10 0x14a8a1ceb20e9f9432427ace8e1ad007c1a4e582aa6d06951600d4bc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1734 : ℕ := Short.expand stream stride rawCell1948
def rawCell1949 : ℕ := by
  run_tac
    let w := short (thin 10 0x284a1b27a0e9c74333f284d78dad552b5a00f82aaaf0694da00aa2c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1735 : ℕ := Short.expand stream stride rawCell1949
def rawCell1950 : ℕ := by
  run_tac
    let w := short (thin 10 0x12c8a1caf20e1f3d7338e84e805ad24d41aaa56ab52d06955e00a9b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1736 : ℕ := Short.expand stream stride rawCell1950
def rawCell1951 : ℕ := by
  run_tac
    let w := short (thin 28 0x7779500d05141b8ae2591490a12a45b5ad4387554caa0f5f74312bc83593d0d4d120796840aca48087cf5b4e3a0d9f941b468d62805abaf1b4f49a81354ad4c03e09a4c41b00d8260c9052a5a02aabc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1737 : ℕ := Short.expand stream stride rawCell1951
def rawCell1952 : ℕ := by
  run_tac
    let w := short (thin 40 0x7272a00d05281b8ac2591570a12940be81cb6b5904cebd13bd461c3ac8d5f548ae6b251d430b688364050cafaa0299543cbee83e5790b327a109a24072d08359490c0f9ea89c741b3f28768d1a35033435d468d402d4978daba36409a736b7502d0aa95a1007c0b49880201b00c19205d4b401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1738 : ℕ := Short.expand stream stride rawCell1952
def rawCell1953 : ℕ := by
  run_tac
    let w := short (thin 10 0x3a0a1b1a20e6524333f684e86dad319b5aa9b6aa01b06819200a67c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1739 : ℕ := Short.expand stream stride rawCell1953
def rawCell1954 : ℕ := by
  run_tac
    let w := short (thin 10 0x1b8a1afba0e968432ca484e845ad53335a6336aa93106803600832401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1740 : ℕ := Short.expand stream stride rawCell1954
def rawCell1955 : ℕ := by
  run_tac
    let w := short (thin 28 0x7ca9501085151c8ae0371490e82a42b7ad515b55028eaf016d70bee8358d10d1856a79a240b3ca80a5a10b32920d9fb41b3f2d62845abd0db4fa66692c66d4ea6da9a82c1b055826a5105126202806c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1741 : ℕ := Short.expand stream stride rawCell1955
def rawCell1956 : ℕ := by
  run_tac
    let w := short (thin 40 0x83f2a01085291c8ac0371570e8294e9851c56f590846bd2c7d468adac8387548c1eb25784311dc8356d10cafea02051d7c02dabd7dd0b31a21030ad473448367950c4b420865241b3f68767e5a32beb4358c68d422d4a86dabd00b495e36b7470d098cda154db4b5058020ab00d4a205a4c401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1742 : ℕ := Short.expand stream stride rawCell1956
def rawCell1957 : ℕ := by
  run_tac
    let w := short (thin 10 0x11c8a180b6ae9a24333ca84d3fa0d02ec1a08182aa0b06815600a94401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1743 : ℕ := Short.expand stream stride rawCell1957
def rawCell1958 : ℕ := by
  run_tac
    let w := short (thin 35 0xf9528810cae0421444722b60dc5583a0a6ba615515bd54211aa915b5aabc2185b440abfa8081475980b6a95f7430c68844c2b5a4d12029e54192d081994905cfda0b9f968e9fd062805adaf1b53a386a80bb06020608d3334e633697536d2d4160e02ac01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1744 : ℕ := Short.expand stream stride rawCell1958
def rawCell1959 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1264)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1745 : ℕ := Short.expand stream stride rawCell1959
def rawCell1960 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1260)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1746 : ℕ := Short.expand stream stride rawCell1960
def rawCell1961 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1265)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1747 : ℕ := Short.expand stream stride rawCell1961
def rawCell1962 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1268)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1748 : ℕ := Short.expand stream stride rawCell1962
def rawCell1963 : ℕ := by
  run_tac
    let w := short (thin 10 0x2dca1cfaa0e64f4333ac84d631ad002c1a4fa82b54ad6803e00a72c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1749 : ℕ := Short.expand stream stride rawCell1963
def rawCell1964 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a0a1ccaa0e95e432c9e84d5f5ad25c41a00582a93506aa95a0807c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1750 : ℕ := Short.expand stream stride rawCell1964
def rawCell1965 : ℕ := by
  run_tac
    let w := short (thin 40 0x3e420a82528210ac0341570b7294d9c51c53b590b46bd4d9d4658fac84ef548e46b2954430af08354750caf1a02311d7c0a3abe6550b4faa10016d46bee8358d10c4af20864f41b3ac87511e03515343a0c68cafad49631abd033495d46b7438d080160127d40ba66682c66d0ea6da5a4d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1751 : ℕ := Short.expand stream stride rawCell1965
def rawCell1966 : ℕ := by
  run_tac
    let w := short (thin 10 0x210a1828eae5f7432c6884eab1ad02441a05a82b4ccd698cda0d4db41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1752 : ℕ := Short.expand stream stride rawCell1966
def rawCell1967 : ℕ := by
  run_tac
    let w := short (thin 35 0xf9128804cae2a09440842b60d05582dca6b6715514ed542d1aa8b1f5acaa21851d40abc6808c4759828ea99954313ea84405b5a2fba026344192bc81993d05ceb20b44780f558d62819adaea353a1c6a809106016a08a5c40e0058169f502e999ae319b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1753 : ℕ := Short.expand stream stride rawCell1967
def rawCell1968 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1754 : ℕ := Short.expand stream stride rawCell1968
def rawCell1969 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1279)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1755 : ℕ := Short.expand stream stride rawCell1969
def rawCell1970 : ℕ := by
  run_tac
    let w := short (thin 10 0x1504a1988eae9954333ea84ea4dad2c141a56c82a97106801600a7d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1756 : ℕ := Short.expand stream stride rawCell1970
def rawCell1971 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1327)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1757 : ℕ := Short.expand stream stride rawCell1971
def rawCell1972 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1329)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1758 : ℕ := Short.expand stream stride rawCell1972
def rawCell1973 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1353)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1759 : ℕ := Short.expand stream stride rawCell1973
def rawCell1974 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1330)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1760 : ℕ := Short.expand stream stride rawCell1974
def rawCell1975 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a0a1af1a0e5f54331ce84e799ad2ea35aa1c6ab4e6d6aa05a0a4dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1761 : ℕ := Short.expand stream stride rawCell1975
def rawCell1976 : ℕ := by
  run_tac
    let w := short (thin 10 0x2ad651a8ea0e901432bea84e879ad50335a5d46aa8d906a9cda0d40b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1762 : ℕ := Short.expand stream stride rawCell1976
def rawCell1977 : ℕ := by
  run_tac
    let w := short (thin 28 0x75c95002651410cae55aca90a82a555a854423554aa20f578430a3a83578d0d4772075b440abfa80a4050b2faa0d8e741a893062879abcf334fa06692ba8d4e871a9d00b5b5e36a7470d511b202d39b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1763 : ℕ := Short.expand stream stride rawCell1977
def rawCell1978 : ℕ := by
  run_tac
    let w := short (thin 40 0x8db2a002652810cac55acb70a8294df651eab5091a26bd168d46211ac8267548fceb29274312588364e90ccb7a0295443caf083d4750b2f1a108ee406b688357f50c480a085f541b1ce8751260351a343a4568d43cd4a799aba3fc09a5a6b68f9009751a150e34ba01682bc6d0e8e1a5a36401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1764 : ℕ := Short.expand stream stride rawCell1978
def rawCell1979 : ℕ := by
  run_tac
    let w := short (thin 10 0x10ca1abc20e5b4432bfa84d01e0d2beb5a58c6ab402d6978da0d1c341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1765 : ℕ := Short.expand stream stride rawCell1979
def rawCell1980 : ℕ := by
  run_tac
    let w := short (thin 35 0xeb928923cae0099440432b756b2d82a0a6b7d955aad414689aa84235ac93a1893a40b2de80a55109abc20951d430bc68463b90a2da2025fd4192028197d505c73a0b44980e80f0611fe0dd2d35347c828afad61631a8d0334e5d4697438d2e805ae2f1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1766 : ℕ := Short.expand stream stride rawCell1980
def rawCell1981 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1360)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1767 : ℕ := Short.expand stream stride rawCell1981
def rawCell1982 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1367)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1768 : ℕ := Short.expand stream stride rawCell1982
def rawCell1983 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1372)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1769 : ℕ := Short.expand stream stride rawCell1983
def rawCell1984 : ℕ := by
  run_tac
    let w := short (thin 10 0x4ca1caa20e51d432bc684e7e5ad51535aa0c6ab40cd69751a0d0e341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1770 : ℕ := Short.expand stream stride rawCell1984
def rawCell1985 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1378)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1771 : ℕ := Short.expand stream stride rawCell1985
def rawCell1986 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1380)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1772 : ℕ := Short.expand stream stride rawCell1986
def rawCell1987 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1383)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1773 : ℕ := Short.expand stream stride rawCell1987
def rawCell1988 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1394)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1774 : ℕ := Short.expand stream stride rawCell1988
def rawCell1989 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1399)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1775 : ℕ := Short.expand stream stride rawCell1989
def rawCell1990 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1404)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1776 : ℕ := Short.expand stream stride rawCell1990
def rawCell1991 : ℕ := by
  run_tac
    let w := short (thin 10 0x123ca1c93a0e93a4332de84d08a0d51a35aa456aa8ff06a969a0a3e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1777 : ℕ := Short.expand stream stride rawCell1991
def rawCell1992 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1410)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1778 : ℕ := Short.expand stream stride rawCell1992
def rawCell1993 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1412)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1779 : ℕ := Short.expand stream stride rawCell1993
def rawCell1994 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1415)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1780 : ℕ := Short.expand stream stride rawCell1994
def rawCell1995 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1418)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1781 : ℕ := Short.expand stream stride rawCell1995
def rawCell1996 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1421)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1782 : ℕ := Short.expand stream stride rawCell1996
def rawCell1997 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1423)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1783 : ℕ := Short.expand stream stride rawCell1997
def rawCell1998 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1426)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1784 : ℕ := Short.expand stream stride rawCell1998
def rawCell1999 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1439)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1785 : ℕ := Short.expand stream stride rawCell1999
def rawCell2000 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1443)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1786 : ℕ := Short.expand stream stride rawCell2000
def rawCell2001 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1801)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1787 : ℕ := Short.expand stream stride rawCell2001
def rawCell2002 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1806)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1788 : ℕ := Short.expand stream stride rawCell2002
def rawCell2003 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1814)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1789 : ℕ := Short.expand stream stride rawCell2003
def rawCell2004 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 1811)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1790 : ℕ := Short.expand stream stride rawCell2004
def rawCell2005 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x24000000000000000000000000000000000000000000000000000000000000000000,26), (0xe00233000130036006000000000015c001400499000000480000000000000,28), (0x1259e48bcd5e0b170000000000000000000000000000000000000000000000000000000000000000,29), (0x2d1b6b75e92424ae865c2abc4f421d5d655241147cdd156a042cde60afbbdb63721c967fb5ca6a9d,30), (0xc372da83ac5d8fd46defe2a328,31)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v214 : ℕ := Short.expand stream stride rawCell2005
def rawCell2006 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1791 : ℕ := Short.expand stream stride rawCell2006
def rawCell2007 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 259)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1792 : ℕ := Short.expand stream stride rawCell2007
def rawCell2008 : ℕ := by
  run_tac
    let w := short (thin 10 0x2afa51bfea0e49243305284cc5dad3d8b5a15682afb2d69f89a08a9401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1793 : ℕ := Short.expand stream stride rawCell2008
def rawCell2009 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bde51a3620e4dd43293084c001ad3e635a7b96aaf96d69fa1a0becb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1794 : ℕ := Short.expand stream stride rawCell2009
def rawCell2010 : ℕ := by
  run_tac
    let w := short (thin 10 0x6ca1c32a0e8044329ba84cbc9ad0b341a7cc6aa2b1069f2da0bf4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1795 : ℕ := Short.expand stream stride rawCell2010
def rawCell2011 : ℕ := by
  run_tac
    let w := short (thin 28 0x4309514df295a1a5e00d9496f79654fc556204a53dfa0f3fc4310ca8351b10d21520741440a08680a0110b26ea0d49841ad76d60bc9ab80034f166812f98d4dee5a9bb2b5b37a6a66e6d5056202be5b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1796 : ℕ := Short.expand stream stride rawCell2011
def rawCell2012 : ℕ := by
  run_tac
    let w := short (thin 40 0x5ab9614df2a9a1a5c00d9576f795496281e9f8a943c15d2a0407102548a2d04ca815231c43128c534f050cd251427bf43c7f883e1950b23621042a40682883410d0c4022084dd41a930875aeda337934333068c5e4d48001abb8bb493296b66aed09f31a13dcb4b7656826f4d0cdcda58ac401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1797 : ℕ := Short.expand stream stride rawCell2012
def rawCell2013 : ℕ := by
  run_tac
    let w := short (thin 10 0x19d651a2f20eaba2b285c84cc09ad1c5b5a74f6aa6e6d68e75a0bb0341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1798 : ℕ := Short.expand stream stride rawCell2013
def rawCell2014 : ℕ := by
  run_tac
    let w := short (thin 10 0xea65182820e04343357454c021ad1d1b5a38b6aa6f4d68dcda09ceb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1799 : ℕ := Short.expand stream stride rawCell2014
def rawCell2015 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a1a519fe20e41443208684cc11ad393b5a3a36aaecad68de9a09b9b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1800 : ℕ := Short.expand stream stride rawCell2015
def rawCell2016 : ℕ := by
  run_tac
    let w := short (thin 28 0x1a3950ccf295a065e3434a93a9964b0a556394a524ca0f41d4307f88341410d23d20742a40b57c5090510b021a0daba29a5ead60c11ab80434f727692746d4ce2da9bb135b3b96a673cd51d95a29bd341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1801 : ℕ := Short.expand stream stride rawCell2016
def rawCell2017 : ℕ := by
  run_tac
    let w := short (thin 40 0x280960ccf2a9a065c3434b73a995558a51d614a91ce15d9032871ca54a204a4a21952a952b139e536518acaca94249943c83a83cff10b02821047a406854836af8ac20a20804341b574574bd5a3177b4300e68c608d48021ab9793490006b601ad08e8da11c5b4b762682772d0ce79a5bb2b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1802 : ℕ := Short.expand stream stride rawCell2017
def rawCell2018 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bca51a5c20eabe2b290e84cc8dad1dbb5a7b66aa772d68e79a0bb3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1803 : ℕ := Short.expand stream stride rawCell2018
def rawCell2019 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a0651a0ea0e42a43357c54cc29ad39fb5a3b76aaec4d68ee5a09cf341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1804 : ℕ := Short.expand stream stride rawCell2019
def rawCell2020 : ℕ := by
  run_tac
    let w := short (thin 28 0x393951525296b025e340ca96f2964bfa554a850545320f83743083a8352e10d419a0747a40a96e8090a90b55f14d48741ad36d60c29ab991b4f73f69276ed4ded9a9bcab5b3a96a6f5ed51d89a29dcb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1805 : ℕ := Short.expand stream stride rawCell2020
def rawCell2021 : ℕ := by
  run_tac
    let w := short (thin 40 0x5649615252aab025c340cb76f295407881d7f4a942e15d2d240654284a394a4cb99523c743072083673cacd281428a643d06e83d0750b25c2108334068f48352dd0c215208abe29a90e875a6da316d34335d68c614d48c8dab9823490086b6604d08edda13db34b795682752d0debda5bb1341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1806 : ℕ := Short.expand stream stride rawCell2021
def rawCell2022 : ℕ := by
  run_tac
    let w := short (thin 10 0x2b0251c1ba0e47a43296e84db71ad3c2b5a7776aaf2ad68ea5a0bd7b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1807 : ℕ := Short.expand stream stride rawCell2022
def rawCell2023 : ℕ := by
  run_tac
    let w := short (thin 35 0x72728978a5e5494a4ac0976d032d9bca5681e2155fd2950b8528a850a9e3a189cf28b4a050a29909c1ba0941d4309708460cd0a23d2024b741885481aaf8a5a43a0b69b68edb8d60c11ad8043533026a8f0ad61ddda8b9fb4e3b7696f6cd2de55ae1d4b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1808 : ℕ := Short.expand stream stride rawCell2023
def rawCell2024 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 771)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1809 : ℕ := Short.expand stream stride rawCell2024
def rawCell2025 : ℕ := by
  run_tac
    let w := short (thin 10 0x2ab251c20a0e42f432ffa84cc19ad400b5a15d82af72d69ec5a08ab401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1810 : ℕ := Short.expand stream stride rawCell2025
def wireM13R9S0 : ℕ × ℕ := by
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
    let x ← collect [808, 809, 740]
    let y ← collect [1880, 1881, 2006]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM13R9S0 : Bundle.Follows s 32768 wireM13R9S0.1 wireM13R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM13R12S0 : ℕ × ℕ := by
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
    let x ← collect [784, 796, 804, 805, 807, 722]
    let y ← collect [1882, 1892, 1901, 1902, 1905, 1907]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM13R12S0 : Bundle.Follows s 1048576 wireM13R12S0.1 wireM13R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM13R6S0 : ℕ × ℕ := by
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
    let x ← collect [818, 819, 824, 771]
    let y ← collect [1893, 1894, 1903, 2024]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM13R6S0 : Bundle.Follows s 1024 wireM13R6S0.1 wireM13R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM13R21S0 : ℕ × ℕ := by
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
    let x ← collect [301, 1233, 1236, 1264, 1260, 1265, 1268, 1278, 1279, 1327, 1329, 1353]
    let y ← collect [1908, 1946, 1947, 1959, 1960, 1961, 1962, 1968, 1969, 1971, 1972, 1973]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM13R21S0 : Bundle.Follows s 34359738368 wireM13R21S0.1 wireM13R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM13R21S1 : ℕ × ℕ := by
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
    let x ← collect [1330, 1360, 1367, 1372, 1378, 1380, 1383, 1394, 1399, 1404, 1410, 1412]
    let y ← collect [1974, 1981, 1982, 1983, 1985, 1986, 1987, 1988, 1989, 1990, 1992, 1993]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM13R21S1 : Bundle.Follows s 34359738368 wireM13R21S1.1 wireM13R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM13R21S2 : ℕ × ℕ := by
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
    let x ← collect [1415, 1418, 1421, 1423, 1426, 1439, 1443, 1801, 1806, 1814, 1811, 259]
    let y ← collect [1994, 1995, 1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2007]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM13R21S2 : Bundle.Follows s 34359738368 wireM13R21S2.1 wireM13R21S2.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM13R15S0 : ℕ × ℕ := by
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
    let x ← collect [665, 673, 676, 677, 678, 679, 686, 687, 688, 696, 691, 692]
    let y ← collect [1920, 1927, 1929, 1930, 1931, 1932, 1938, 1939, 1940, 1942, 1943, 1944]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM13R15S0 : Bundle.Follows s 33554432 wireM13R15S0.1 wireM13R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

lemma q1667 : Good s t1667 := Bundle.recover ready fiveMask_ok wiredM13R9S0 0 (by decide) t1667 q698 (by decide +kernel) (by decide +kernel)
lemma q1668 : Good s t1668 := Bundle.recover ready fiveMask_ok wiredM13R9S0 5 (by decide) t1668 q699 (by decide +kernel) (by decide +kernel)
lemma q1669 : Good s t1669 := Bundle.recover ready fiveMask_ok wiredM13R12S0 0 (by decide) t1669 q674 (by decide +kernel) (by decide +kernel)
lemma q1670 : Good s t1670 := shift hs t1670 1099513724930 0x15cc0074e5000300240f0057d7000e0024b600583a001900285900585e0013003cec0031a5001a00391e003202001a003cf40032040015003d50003333001a003d800032ea000100428f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1671 : Good s t1671 := shift hs t1671 1099513724961 0x11f10074e50003001f940057d7000e00247a00583a00190024b600585e00130039200031a5001a00396b003202001a00391e0032040015003dcc003333001a003d500032ea0001003d800033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1672 : Good s t1672 := shift hs t1672 1099513724992 0x15790074e500030023f40057d7000e00282c00583a001900247a00585e0013003c850031a5001a003cfd003202001a00396b00320400150041f5003333001a003dcc0032ea0001003d500033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1673 : Good s t1673 := shift hs t1673 1099513724960 0xf6c0074e500080010e80057d700050011540057fa001c00157900583a00090011f100585e0012001fab00323f0015001de3003192000a002406003290000f001f3c0031f400180023f4003202000d001f94003204001a0024020032a900070023f300321e0005001ff2003248000200282c003333001600247a0032ea000d0024b60033b6000d003f6e0016ab0018003c850012d8001700392000130d000f003cfd0017b8000900396b0013d1001300391e0017f60013003ca20017f4001b00393d0013bb001300392e00182600140041f500235e0005003dcc001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1674 : Good s t1674 := shift hs t1674 1099513725953 0x11c10074e50003001f760057d7000e001ff200583a001900241700585e0013003d130031a5001a003600003202001a0038f0003204001500393d003333001a00392e0032ea0001003ce50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1675 : Good s t1675 := shift hs t1675 1099513725952 0xe8a0074e500080010e60057d700050015140057fa001c00115400583a00090011c100585e0012001aab00323f0015002293003192000a00242a003290000f0023d70031f40018001f3c003202000d001f76003204001a0027e10032a9000700240200321e000500247c00324800020023f30033330016001ff20032ea000d0024170033b6000d003c470016ab0018003cae0012d80017003d1300130d000f0038fe0017b800090036000013d100130038f00017f60013003cc70017f4001b0039470013bb0013003cd90018260014003ca200235e000500393d001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1676 : Good s t1676 := shift hs t1676 1099513725952 0x103600587b00100010e60057d7000a0015140057fa001800115400583a00170011c100585e000a0020a600349f0007001aab00323f00120023280031ac001d001d8f0031a800030022930031920012001de30031cd0009001e3b0031ba00120023df0031a600180027e80031a5000d00245f0031db00190024a90031f9000200242a003290001e0023d70031f4000f001f3c0032020016001f7600320400100027e10032a9000300240200321e000d00247c00324800180023f30033330008001ff20032ea000d0024170033b6001d003c470016ab00060038e400127c00030038d70012fc0006003cae0012d80012003d1300130d0017003c85001a5b00090039200015e2001b003cec001a8900020036000013d100020038f00017f6000b003cc70017f400010039470013bb0003003cd9001826000b003ca200235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1677 : Good s t1677 := shift hs t1677 1099513726976 0x15140074e500030023d70057d7000e00240200583a001900247c00585e00130041780031a5001a0038f2003202001a00390a0032040015003cc7003333001a0039470032ea0001003cd90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1678 : Good s t1678 := shift hs t1678 1099513725952 0xe8a0074e500020015a10057e4001c0010e60057d700040015140057fa001b00115400583a00160011c100585e000d0020a600349f0015001aab00323f000a0023280031ac000a00229300319200150023df0031a6001800245f0031db00050024a90031f9000200242a00329000130023d70031f40009001f3c0032020018001f7600320400110027e10032a9001400240200321e000200247c003248000c0023f30033330006001ff20032ea000b0024170033b6000b003c470016ab00070041780016fc0018003c85001a5b001b0039200015e20013003cec001a8900140038f200139a001800390a00139700110038fe0017b8000e0036000013d1000b0038f00017f6000b003cc70017f4001c0039470013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1679 : Good s t1679 := Bundle.recover ready fiveMask_ok wiredM13R12S0 5 (by decide) t1679 q686 (by decide +kernel) (by decide +kernel)
lemma q1680 : Good s t1680 := Bundle.recover ready fiveMask_ok wiredM13R6S0 0 (by decide) t1680 q708 (by decide +kernel) (by decide +kernel)
lemma q1681 : Good s t1681 := Bundle.recover ready fiveMask_ok wiredM13R6S0 5 (by decide) t1681 q709 (by decide +kernel) (by decide +kernel)
lemma q1682 : Good s t1682 := shift hs t1682 1099513757697 0x11110074e5000300246d0057d7000e001f9400583a001900240f00585e00130038d70031a5001a003951003202001a003d06003204001500396b003333001a00391e0032ea0001003cf40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1683 : Good s t1683 := shift hs t1683 1099513757728 0x10e80074e500030024060057d7000e0023f400583a0019001f9400585e00130038e40031a5001a003cb4003202001a0039510032040015003cfd003333001a00396b0032ea000100391e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1684 : Good s t1684 := shift hs t1684 1099513757696 0xe320074e5000800146f0057d700050010e60057fa001c0010e800583a000900111100585e0012001ad300323f0015001d8f003192000a0027bc003290000f00242a0031f40018002406003202000d00246d003204001a0023d70032a90007001f3c00321e0005001f7600324800020023f40033330016001f940032ea000d00240f0033b6000d0041130016ab00180038e40012d800170038d700130d000f003cb40017b800090039510013d10013003d060017f600130038fe0017f4001b0036000013bb00130038f00018260014003cfd00235e000500396b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1685 : Good s t1685 := shift hs t1685 1099513757696 0xfd700587b001000146f0057d7000a0010e60057fa00180010e800583a001700111100585e000a00203d00349f0007001ad300323f00120022590031ac001d0022990031a80003001d8f0031920012001db20031cd0009001e610031ba00120027710031a600180023df0031a5000d0023f80031db00190024d60031f900020027bc003290001e00242a0031f4000f002406003202001600246d00320400100023d70032a90003001f3c00321e000d001f7600324800180023f40033330008001f940032ea000d00240f0033b6001d0041130016ab0006003c8800127c0003003cd60012fc00060038e40012d800120038d700130d0017003c99001a5b000900391d0015e2001b003d25001a8900020039510013d10002003d060017f6000b0038fe0017f400010036000013bb00030038f0001826000b003cfd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1686 : Good s t1686 := shift hs t1686 1099513758720 0x10e60074e5000300242a0057d7000e001f3c00583a0019001f7600585e0013003c660031a5001a0038ee003202001a00391a00320400150038fe003333001a0036000032ea00010038f00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1687 : Good s t1687 := shift hs t1687 1099513757696 0xe320074e500020014fc0057e4001c00146f0057d700040010e60057fa001b0010e800583a001600111100585e000d00203d00349f0015001ad300323f000a0022590031ac000a001d8f00319200150027710031a600180023f80031db00050024d60031f900020027bc003290001300242a0031f40009002406003202001800246d00320400110023d70032a90014001f3c00321e0002001f76003248000c0023f40033330006001f940032ea000b00240f0033b6000b0041130016ab0007003c660016fc0018003c99001a5b001b00391d0015e20013003d25001a8900140038ee00139a001800391a0013970011003cb40017b8000e0039510013d1000b003d060017f6000b0038fe0017f4001c0036000013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1688 : Good s t1688 := Bundle.recover ready fiveMask_ok wiredM13R12S0 10 (by decide) t1688 q694 (by decide +kernel) (by decide +kernel)
lemma q1689 : Good s t1689 := Bundle.recover ready fiveMask_ok wiredM13R12S0 15 (by decide) t1689 q695 (by decide +kernel) (by decide +kernel)
lemma q1690 : Good s t1690 := Bundle.recover ready fiveMask_ok wiredM13R6S0 10 (by decide) t1690 q714 (by decide +kernel) (by decide +kernel)
lemma q1691 : Good s t1691 := shift hs t1691 1099513790464 0x146f0074e500030027bc0057d7000e00240600583a001900246d00585e0013003c9d0031a5001a003d21003202001a003cf20032040015003cb4003333001a0039510032ea0001003d060033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1692 : Good s t1692 := Bundle.recover ready fiveMask_ok wiredM13R12S0 20 (by decide) t1692 q697 (by decide +kernel) (by decide +kernel)
lemma p213 : Good s v213 := Short.verify (d:=stride) hs stream_ok v213 [(0x5004f016055c090125501408e0194d8000bf65b468cb82d00343474b80004800000000000000000,packedGroup3), (0xdef1ddce154814073e7d01f20000600500000000003200490040040000130034004400000a06f019,group4), (0x9d1f08b7a4eb70ef4b3a5c2601cc64b5b4f7eacccbb4a30858b3d69c74163800a9ee2b6259d01bca,group5), (0xdca60f76a00140000000944000024f58043801b11613b6800134a52c036a88954d36010a2bb49a87,group6), (0x89713788678fb303933605000170170576044c16983870ad91,group7), (0xd01c000000000190041b002ca00000000000000000000,group9), (0x2800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x19953875251644b5400000000000078000000000000,group11), (0x457b3c6a2cc367981cde341620761b9063745d24f5df954c19a10160000000000000000000000000,group13), (0x7ecec682112bfd1b23631e9cc6e63aa0a2f2a5a2521253aef72026e184bdd173082152dc4e613139,group14), (0x59b67ad2e9d0f43c8a7d4b8c78820be9ae2ae26af008e098e3c13203001102400078000026000000,group15), (0x8000500005000002c0401200000a61d35a617010d581a2553f5402be129aefe92eac01f589634b,group16), (0xd5c624ba27bd13b565f8b8c99508a38c54ee914a7481737b2b8cb670000074400003c00000000120,group17), (0xbc400c0011002e000b200608db6c0000270e900651b0bda47244e04c0e022ac30c2562a5361615c0,group18), (0x21015c98d9b0009e01ed02405d000f04420cd800b800a022600301a302e100f206d4f10155305d20,group19), (0x1c00640002ba0e80804001d1df84cd68ebdf8a0e8a568787d7955c20fede842cb258c11a0,group20), (0x301a002402001405400a0017712c02cc1d03a200000a003207800001814ba7cd63d000000080000,group21), (0x6d00034a00002200004c047003028903c80f301e062c0,group22), (0x4754c4ea06b6a0ef0e05d34000490000c00a00021893b8000004c000000000400002400000000000,group28)] (Packet.join (Packet.join (Packet.add 25 q1643 (Packet.add 2 q1644 (Packet.add 15 q1645 (Packet.add 27 q1646 (Packet.add 3 q1647 (Packet.add 15 q1648 (Packet.add 4 q1649 (Packet.add 6 q1650 (Packet.add 24 q1651 (Packet.add 21 q1652 (Packet.add 5 q1653 (Packet.add 27 q1654 (Packet.add 21 q1655 (Packet.add 26 q1656 (Packet.add 29 q1657 (Packet.add 20 q1658 (partial_zero s))))))))))))))))) (Packet.add 15 q1659 (Packet.add 14 q1660 (Packet.add 23 q1661 (Packet.add 8 q1662 (Packet.add 5 q1663 (Packet.add 27 q1664 (Packet.add 17 q1665 (Packet.add 29 q1666 (Packet.add 26 q1667 (Packet.add 13 q1668 (Packet.add 10 q1669 (Packet.add 3 q1670 (Packet.add 22 q1671 (Packet.add 13 q1672 (Packet.add 15 q1673 (Packet.add 1 q1674 (partial_zero s)))))))))))))))))) (Packet.join (Packet.add 24 q1675 (Packet.add 23 q1676 (Packet.add 13 q1677 (Packet.add 17 q1678 (Packet.add 20 q1679 (Packet.add 1 q1680 (Packet.add 8 q1681 (Packet.add 2 q1682 (Packet.add 24 q1683 (Packet.add 15 q1684 (Packet.add 11 q1685 (Packet.add 11 q1686 (Packet.add 30 q1687 (Packet.add 8 q1688 (Packet.add 25 q1689 (Packet.add 23 q1690 (partial_zero s))))))))))))))))) (Packet.add 3 q1691 (Packet.add 28 q1692 (partial_zero s))))) (by decide +kernel)
lemma q1693 : Good s t1693 := Bundle.recover ready fiveMask_ok wiredM13R12S0 25 (by decide) t1693 p107 (by decide +kernel) (by decide +kernel)
lemma q1694 : Good s t1694 := Bundle.recover ready fiveMask_ok wiredM13R21S0 0 (by decide) t1694 p67 (by decide +kernel) (by decide +kernel)
lemma q1695 : Good s t1695 := shift hs t1695 34394341378 0x14d00074e500030025310057d7000e0025c200583a001900291700585e0013003ff10031a5001a003bb6003202001a003fd90032040015004068003333001a0040a20032ea00010045700033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1696 : Good s t1696 := shift hs t1696 34394341409 0x114c0074e500030021460057d7000e0025ab00583a00190025c200585e0013003bad0031a5001a003bb7003202001a003bb60032040015004050003333001a0040680032ea00010040a20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1697 : Good s t1697 := shift hs t1697 34394341440 0x14c50074e500030025320057d7000e0028de00583a00190025ab00585e0013003fb10031a5001a003fb0003202001a003bb70032040015004526003333001a0040500032ea00010040680033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1698 : Good s t1698 := shift hs t1698 34394341408 0xdd10074e500080010e50057d700050010ed0057fa001c0014c500583a000900114c00585e001200280500323f0015002616003192000a002539003290000f0020700031f40018002532003202000d002146003204001a00252d0032a9000700250f00321e000500215000324800020028de00333300160025ab0032ea000d0025c20033b6000d003fa30016ab0018003fb10012d80017003bad00130d000f003fb00017b80009003bb70013d10013003bb60017f60013003fa90017f4001b003baa0013bb0013003be1001826001400452600235e0005004050001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1699 : Good s t1699 := shift hs t1699 34394341408 0x158100587b00100010e50057d7000a0010ed0057fa00180014c500583a001700114c00585e000a001a0000349f000700280500323f001200299c0031ac001d00257f0031a8000300261600319200120029630031cd00090026570031ba00120024f90031a600180025060031a5000d0028cb0031db00190025950031f90002002539003290001e0020700031f4000f0025320032020016002146003204001000252d0032a9000300250f00321e000d00215000324800180028de00333300080025ab0032ea000d0025c20033b6001d003fa30016ab0006003fab00127c0003003ba50012fc0006003fb10012d80012003bad00130d00170044e1001a5b00090040360015e2001b004049001a890002003bb70013d10002003bb60017f6000b003fa90017f40001003baa0013bb0003003be1001826000b00452600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1700 : Good s t1700 := shift hs t1700 34394342401 0x11210074e500030020c50057d7000e00215000583a001900255300585e00130040160031a5001a003839003202001a003b920032040015003baa003333001a003be10032ea0001003fd00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1701 : Good s t1701 := shift hs t1701 34394342432 0x10ed0074e500030020700057d7000e00250f00583a001900215000585e0013003fc30031a5001a003b4f003202001a0038390032040015003fa9003333001a003baa0032ea0001003be10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1702 : Good s t1702 := shift hs t1702 34394342400 0xd910074e500080010a20057d700050014e60057fa001c0010ed00583a000900112100585e001200247000323f0015002950003192000a00254d003290000f0025360031f40018002070003202000d0020c5003204001a0028d10032a9000700252d00321e00050025a5003248000200250f00333300160021500032ea000d0025530033b6000d003f940016ab0018003fc30012d8001700401600130d000f003b4f0017b800090038390013d10013003b920017f600130040030017f4001b003bef0013bb001300401c0018260014003fa900235e0005003baa001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1703 : Good s t1703 := shift hs t1703 34394342400 0x15da00587b00100010a20057d7000a0014e60057fa00180010ed00583a001700112100585e000a00156300349f000700247000323f001200298e0031ac001d0025da0031a8000300295000319200120026160031cd000900265f0031ba001200249e0031a6001800288e0031a5000d0025060031db001900258a0031f9000200254d003290001e0025360031f4000f00207000320200160020c500320400100028d10032a9000300252d00321e000d0025a5003248001800250f00333300080021500032ea000d0025530033b6001d003f940016ab0006003b3700127c0003003b7a0012fc0006003fc30012d8001200401600130d0017003fb1001a5b0009003bad0015e2001b003ff1001a8900020038390013d10002003b920017f6000b0040030017f40001003bef0013bb000300401c001826000b003fa900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1704 : Good s t1704 := shift hs t1704 34394343424 0x14e60074e500030025360057d7000e00252d00583a00190025a500585e00130044d30031a5001a003b3b003202001a003bb50032040015004003003333001a003bef0032ea000100401c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1705 : Good s t1705 := shift hs t1705 34394342400 0xd910074e500020015030057e4001c0010a20057d700040014e60057fa001b0010ed00583a001600112100585e000d00156300349f001500247000323f000a00298e0031ac000a002950003192001500249e0031a600180025060031db000500258a0031f9000200254d00329000130025360031f4000900207000320200180020c500320400110028d10032a9001400252d00321e00020025a5003248000c00250f00333300060021500032ea000b0025530033b6000b003f940016ab00070044d30016fc0018003fb1001a5b001b003bad0015e20013003ff1001a890014003b3b00139a0018003bb50013970011003b4f0017b8000e0038390013d1000b003b920017f6000b0040030017f4001c003bef0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells29 : List ℕ := [rawCell1856, rawCell1857, rawCell1858, rawCell1859, rawCell1860, rawCell1861, rawCell1862, rawCell1863, rawCell1864, rawCell1865, rawCell1866, rawCell1867, rawCell1868, rawCell1869, rawCell1870, rawCell1871, rawCell1872, rawCell1873, rawCell1874, rawCell1875, rawCell1876, rawCell1877, rawCell1878, rawCell1879, rawCell1880, rawCell1881, rawCell1882, rawCell1883, rawCell1884, rawCell1885, rawCell1886, rawCell1887, rawCell1888, rawCell1889, rawCell1890, rawCell1891, rawCell1892, rawCell1893, rawCell1894, rawCell1895, rawCell1896, rawCell1897, rawCell1898, rawCell1899, rawCell1900, rawCell1901, rawCell1902, rawCell1903, rawCell1904, rawCell1905, rawCell1906, rawCell1907, rawCell1908, rawCell1909, rawCell1910, rawCell1911, rawCell1912, rawCell1913, rawCell1914, rawCell1915, rawCell1916, rawCell1917, rawCell1918, rawCell1919]
def group29 : Short.Bucket s stream stride := ⟨cells29,by decide +kernel,directPush (x:=rawCell1856) (by decide +kernel) q1643 (directPush (x:=rawCell1857) (by decide +kernel) q1644 (directPush (x:=rawCell1858) (by decide +kernel) q1645 (directPush (x:=rawCell1859) (by decide +kernel) q1646 (directPush (x:=rawCell1860) (by decide +kernel) q1647 (directPush (x:=rawCell1861) (by decide +kernel) q1648 (directPush (x:=rawCell1862) (by decide +kernel) q1649 (directPush (x:=rawCell1863) (by decide +kernel) q1650 (directPush (x:=rawCell1864) (by decide +kernel) q1651 (directPush (x:=rawCell1865) (by decide +kernel) q1652 (directPush (x:=rawCell1866) (by decide +kernel) q1653 (directPush (x:=rawCell1867) (by decide +kernel) q1654 (directPush (x:=rawCell1868) (by decide +kernel) q1655 (directPush (x:=rawCell1869) (by decide +kernel) q1656 (directPush (x:=rawCell1870) (by decide +kernel) q1657 (directPush (x:=rawCell1871) (by decide +kernel) q1658 (directPush (x:=rawCell1872) (by decide +kernel) q1659 (directPush (x:=rawCell1873) (by decide +kernel) q1660 (directPush (x:=rawCell1874) (by decide +kernel) q1661 (directPush (x:=rawCell1875) (by decide +kernel) q1662 (directPush (x:=rawCell1876) (by decide +kernel) q1663 (directPush (x:=rawCell1877) (by decide +kernel) q1664 (directPush (x:=rawCell1878) (by decide +kernel) q1665 (directPush (x:=rawCell1879) (by decide +kernel) q1666 (directPush (x:=rawCell1880) (by decide +kernel) q1667 (directPush (x:=rawCell1881) (by decide +kernel) q1668 (directPush (x:=rawCell1882) (by decide +kernel) q1669 (directPush (x:=rawCell1883) (by decide +kernel) q1670 (directPush (x:=rawCell1884) (by decide +kernel) q1671 (directPush (x:=rawCell1885) (by decide +kernel) q1672 (directPush (x:=rawCell1886) (by decide +kernel) q1673 (directPush (x:=rawCell1887) (by decide +kernel) q1674 (directPush (x:=rawCell1888) (by decide +kernel) q1675 (directPush (x:=rawCell1889) (by decide +kernel) q1676 (directPush (x:=rawCell1890) (by decide +kernel) q1677 (directPush (x:=rawCell1891) (by decide +kernel) q1678 (directPush (x:=rawCell1892) (by decide +kernel) q1679 (directPush (x:=rawCell1893) (by decide +kernel) q1680 (directPush (x:=rawCell1894) (by decide +kernel) q1681 (directPush (x:=rawCell1895) (by decide +kernel) q1682 (directPush (x:=rawCell1896) (by decide +kernel) q1683 (directPush (x:=rawCell1897) (by decide +kernel) q1684 (directPush (x:=rawCell1898) (by decide +kernel) q1685 (directPush (x:=rawCell1899) (by decide +kernel) q1686 (directPush (x:=rawCell1900) (by decide +kernel) q1687 (directPush (x:=rawCell1901) (by decide +kernel) q1688 (directPush (x:=rawCell1902) (by decide +kernel) q1689 (directPush (x:=rawCell1903) (by decide +kernel) q1690 (directPush (x:=rawCell1904) (by decide +kernel) q1691 (directPush (x:=rawCell1905) (by decide +kernel) q1692 (directPush (x:=rawCell1906) (by decide +kernel) p213 (directPush (x:=rawCell1907) (by decide +kernel) q1693 (directPush (x:=rawCell1908) (by decide +kernel) q1694 (directPush (x:=rawCell1909) (by decide +kernel) q1695 (directPush (x:=rawCell1910) (by decide +kernel) q1696 (directPush (x:=rawCell1911) (by decide +kernel) q1697 (directPush (x:=rawCell1912) (by decide +kernel) q1698 (directPush (x:=rawCell1913) (by decide +kernel) q1699 (directPush (x:=rawCell1914) (by decide +kernel) q1700 (directPush (x:=rawCell1915) (by decide +kernel) q1701 (directPush (x:=rawCell1916) (by decide +kernel) q1702 (directPush (x:=rawCell1917) (by decide +kernel) q1703 (directPush (x:=rawCell1918) (by decide +kernel) q1704 (directPush (x:=rawCell1919) (by decide +kernel) q1705 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1706 : Good s t1706 := Bundle.recover ready fiveMask_ok wiredM13R15S0 0 (by decide) t1706 q566 (by decide +kernel) (by decide +kernel)
lemma q1707 : Good s t1707 := shift hs t1707 34394374145 0x10ec0074e500030025720057d7000e00214600583a001900253100585e0013003b7a0031a5001a003bd7003202001a003ff40032040015003bb7003333001a003bb60032ea0001003fd90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1708 : Good s t1708 := shift hs t1708 34394374176 0x10e50074e500030025390057d7000e00253200583a001900214600585e0013003b370031a5001a003fe3003202001a003bd70032040015003fb0003333001a003bb70032ea0001003bb60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1709 : Good s t1709 := shift hs t1709 34394374144 0xdf70074e500080014b00057d700050010a20057fa001c0010e500583a00090010ec00585e001200246c00323f00150025da003192000a002952003290000f00254d0031f40018002539003202000d002572003204001a0025360032a9000700207000321e00050020c5003248000200253200333300160021460032ea000d0025310033b6000d0044e90016ab0018003b370012d80017003b7a00130d000f003fe30017b80009003bd70013d10013003ff40017f60013003b4f0017f4001b0038390013bb0013003b920018260014003fb000235e0005003bb7001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1710 : Good s t1710 := shift hs t1710 34394374144 0x15aa00587b00100014b00057d7000a0010a20057fa00180010e500583a00170010ec00585e000a00157100349f000700246c00323f00120029890031ac001d0029b60031a800030025da003192001200257f0031cd00090026450031ba00120028d90031a6001800249e0031a5000d0024f90031db00190025450031f90002002952003290001e00254d0031f4000f002539003202001600257200320400100025360032a9000300207000321e000d0020c5003248001800253200333300080021460032ea000d0025310033b6001d0044e90016ab0006003fbe00127c00030040300012fc0006003b370012d80012003b7a00130d0017003fab001a5b0009003ba50015e2001b003fda001a890002003bd70013d10002003ff40017f6000b003b4f0017f400010038390013bb0003003b92001826000b003fb000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1711 : Good s t1711 := shift hs t1711 34394375168 0x10a20074e5000300254d0057d7000e00207000583a00190020c500585e0013003fa80031a5001a003b5a003202001a003b590032040015003b4f003333001a0038390032ea0001003b920033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1712 : Good s t1712 := shift hs t1712 34394374144 0xdf70074e500020014840057e4001c0014b00057d700040010a20057fa001b0010e500583a00160010ec00585e000d00157100349f001500246c00323f000a0029890031ac000a0025da00319200150028d90031a600180024f90031db00050025450031f90002002952003290001300254d0031f40009002539003202001800257200320400110025360032a9001400207000321e00020020c5003248000c00253200333300060021460032ea000b0025310033b6000b0044e90016ab0007003fa80016fc0018003fab001a5b001b003ba50015e20013003fda001a890014003b5a00139a0018003b590013970011003fe30017b8000e003bd70013d1000b003ff40017f6000b003b4f0017f4001c0038390013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1713 : Good s t1713 := Bundle.recover ready fiveMask_ok wiredM13R15S0 5 (by decide) t1713 q574 (by decide +kernel) (by decide +kernel)
lemma q1714 : Good s t1714 := shift hs t1714 34394406912 0x14b00074e500030029520057d7000e00253900583a001900257200585e0013003fd40031a5001a00402f003202001a003ff70032040015003fe3003333001a003bd70032ea0001003ff40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1715 : Good s t1715 := Bundle.recover ready fiveMask_ok wiredM13R15S0 10 (by decide) t1715 q577 (by decide +kernel) (by decide +kernel)
lemma q1716 : Good s t1716 := Bundle.recover ready fiveMask_ok wiredM13R15S0 15 (by decide) t1716 q578 (by decide +kernel) (by decide +kernel)
lemma q1717 : Good s t1717 := Bundle.recover ready fiveMask_ok wiredM13R15S0 20 (by decide) t1717 q579 (by decide +kernel) (by decide +kernel)
lemma q1718 : Good s t1718 := Bundle.recover ready fiveMask_ok wiredM13R15S0 25 (by decide) t1718 q580 (by decide +kernel) (by decide +kernel)
lemma q1719 : Good s t1719 := shift hs t1719 34395389953 0x15160074e500030025450057d7000e00259500583a00190028e600585e0013003fe80031a5001a003ba5003202001a003fda0032040015004036003333001a0040490032ea000100450a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1720 : Good s t1720 := shift hs t1720 34395389984 0x14910074e500030024f90057d7000e0028cb00583a001900259500585e0013003fa20031a5001a003fab003202001a003ba500320400150044e1003333001a0040360032ea00010040490033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1721 : Good s t1721 := shift hs t1721 34395389952 0x10d10074e500080014840057d700050015030057fa001c00149100583a000900151600585e001200281900323f001500298e003192000a0028d9003290000f00249e0031f400180024f9003202000d002545003204001a00288e0032a9000700250600321e000500258a00324800020028cb00333300160025950032ea000d0028e60033b6000d0045b20016ab0018003fa20012d80017003fe800130d000f003fab0017b80009003ba50013d10013003fda0017f60013003fb10017f4001b003bad0013bb0013003ff100182600140044e100235e0005004036001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1722 : Good s t1722 := shift hs t1722 34395390976 0x15030074e5000300249e0057d7000e00250600583a001900258a00585e00130044c10031a5001a003b37003202001a003b7a0032040015003fb1003333001a003bad0032ea0001003ff10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1723 : Good s t1723 := shift hs t1723 34395389952 0x10d10074e5000200196b0057e4001c0014840057d700040015030057fa001b00149100583a001600151600585e000d0019a700349f001500281900323f000a002cae0031ac000a00298e00319200150028e40031a600180028af0031db00050029060031f900020028d9003290001300249e0031f400090024f90032020018002545003204001100288e0032a9001400250600321e000200258a003248000c0028cb00333300060025950032ea000b0028e60033b6000b0045b20016ab00070044c10016fc00180044e5001a5b001b0040470015e200130044e2001a890014003b3700139a0018003b7a0013970011003fab0017b8000e003ba50013d1000b003fda0017f6000b003fb10017f4001c003bad0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1724 : Good s t1724 := Bundle.recover ready fiveMask_ok wiredM13R15S0 30 (by decide) t1724 q587 (by decide +kernel) (by decide +kernel)
lemma q1725 : Good s t1725 := Bundle.recover ready fiveMask_ok wiredM13R15S0 35 (by decide) t1725 q588 (by decide +kernel) (by decide +kernel)
lemma q1726 : Good s t1726 := Bundle.recover ready fiveMask_ok wiredM13R15S0 40 (by decide) t1726 q589 (by decide +kernel) (by decide +kernel)
lemma q1727 : Good s t1727 := shift hs t1727 34395422720 0x14840074e500030028d90057d7000e0024f900583a001900254500585e0013003f940031a5001a003fbe003202001a0040300032040015003fab003333001a003ba50032ea0001003fda0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1728 : Good s t1728 := Bundle.recover ready fiveMask_ok wiredM13R15S0 45 (by decide) t1728 q596 (by decide +kernel) (by decide +kernel)
lemma q1729 : Good s t1729 := Bundle.recover ready fiveMask_ok wiredM13R15S0 50 (by decide) t1729 q592 (by decide +kernel) (by decide +kernel)
lemma q1730 : Good s t1730 := Bundle.recover ready fiveMask_ok wiredM13R15S0 55 (by decide) t1730 q593 (by decide +kernel) (by decide +kernel)
lemma q1731 : Good s t1731 := Quick.move hs ready readyGate15 t1731 q594 (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1732 : Good s t1732 := Bundle.recover ready fiveMask_ok wiredM13R21S0 5 (by decide) t1732 p146 (by decide +kernel) (by decide +kernel)
lemma q1733 : Good s t1733 := Bundle.recover ready fiveMask_ok wiredM13R21S0 10 (by decide) t1733 p147 (by decide +kernel) (by decide +kernel)
lemma q1734 : Good s t1734 := shift hs t1734 34426847234 0x1ac10074e50003002a380057d7000e002a5b00583a0019002d4100585e00130040310031a5001a0040d3003202001a0045a900320400150045fa003333001a0046090032ea0001004b5b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1735 : Good s t1735 := shift hs t1735 34426847265 0x16380074e500030026b10057d7000e002a2900583a0019002a5b00585e0013003bdc0031a5001a00409e003202001a0040d3003204001500461b003333001a0045fa0032ea00010046090033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1736 : Good s t1736 := shift hs t1736 34426847296 0x1a490074e500030029c00057d7000e002d2100583a0019002a2900585e0013003ffa0031a5001a00455e003202001a00409e0032040015004b5a003333001a00461b0032ea00010045fa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1737 : Good s t1737 := shift hs t1737 34426847264 0x12430074e500080015ff0057d700050016050057fa001c001a4900583a000900163800585e0012002e0800323f0015002c0f003192000a0029f7003290000f0026590031f400180029c0003202000d0026b1003204001a002a040032a900070029ca00321e00050026b40032480002002d210033330016002a290032ea000d002a5b0033b6000d00402d0016ab0018003ffa0012d80017003bdc00130d000f00455e0017b8000900409e0013d100130040d30017f6001300455c0017f4001b0040d10013bb00130041280018260014004b5a00235e000500461b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1738 : Good s t1738 := shift hs t1738 34426847264 0x1cbe00587b00100015ff0057d7000a0016050057fa0018001a4900583a001700163800585e000a0020c100349f0007002e0800323f0012002bc70031ac001d002c690031a80003002c0f0031920012002e850031cd0009002c8a0031ba001200257f0031a600180026160031a5000d0029630031db00190026570031f900020029f7003290001e0026590031f4000f0029c000320200160026b10032040010002a040032a900030029ca00321e000d0026b40032480018002d210033330008002a290032ea000d002a5b0033b6001d00402d0016ab0006003fff00127c0003003bcd0012fc0006003ffa0012d80012003bdc00130d0017004530001a5b000900406c0015e2001b00407a001a89000200409e0013d100020040d30017f6000b00455c0017f400010040d10013bb0003004128001826000b004b5a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1739 : Good s t1739 := shift hs t1739 34426848257 0x167f0074e500030026960057d7000e0026b400583a0019002a5d00585e00130040140031a5001a003c2c003202001a00409400320400150040d1003333001a0041280032ea00010045930033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1740 : Good s t1740 := shift hs t1740 34426848288 0x16050074e500030026590057d7000e0029ca00583a00190026b400585e001300400a0031a5001a00405f003202001a003c2c003204001500455c003333001a0040d10032ea00010041280033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1741 : Good s t1741 := shift hs t1741 34426848256 0x12960074e5000800161b0057d70005001a090057fa001c00160500583a000900167f00585e0012002c8900323f0015002f84003192000a002b7f003290000f002b440031f40018002659003202000d002696003204001a002e380032a90007002a0400321e0005002a4700324800020029ca00333300160026b40032ea000d002a5d0033b6000d003ff20016ab001800400a0012d8001700401400130d000f00405f0017b80009003c2c0013d100130040940017f600130045c90017f4001b0041190013bb00130045ec001826001400455c00235e00050040d1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1742 : Good s t1742 := shift hs t1742 34426848256 0x1dd600587b001000161b0057d7000a001a090057fa001800160500583a001700167f00585e000a001ce300349f0007002c8900323f0012002c360031ac001d002df50031a80003002f840031920012002c0f0031cd0009002cb10031ba00120025da0031a600180029500031a5000d0026160031db001900265f0031f90002002b7f003290001e002b440031f4000f00265900320200160026960032040010002e380032a90003002a0400321e000d002a4700324800180029ca00333300080026b40032ea000d002a5d0033b6001d003ff20016ab0006003b7600127c0003003b850012fc000600400a0012d8001200401400130d0017003ffa001a5b0009003bdc0015e2001b004031001a890002003c2c0013d100020040940017f6000b0045c90017f400010041190013bb00030045ec001826000b00455c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1743 : Good s t1743 := shift hs t1743 34426849280 0x1a090074e50003002b440057d7000e002a0400583a0019002a4700585e00130045c20031a5001a004121003202001a00414500320400150045c9003333001a0041190032ea00010045ec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1744 : Good s t1744 := shift hs t1744 34426848256 0x12960074e500020015da0057e4001c00161b0057d70004001a090057fa001b00160500583a001600167f00585e000d001ce300349f0015002c8900323f000a002c360031ac000a002f8400319200150025da0031a600180026160031db000500265f0031f90002002b7f0032900013002b440031f4000900265900320200180026960032040011002e380032a90014002a0400321e0002002a47003248000c0029ca00333300060026b40032ea000b002a5d0033b6000b003ff20016ab00070045c20016fc0018003ffa001a5b001b003bdc0015e20013004031001a89001400412100139a0018004145001397001100405f0017b8000e003c2c0013d1000b0040940017f6000b0045c90017f4001c0041190013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1745 : Good s t1745 := Bundle.recover ready fiveMask_ok wiredM13R21S0 15 (by decide) t1745 q1115 (by decide +kernel) (by decide +kernel)
lemma q1746 : Good s t1746 := Bundle.recover ready fiveMask_ok wiredM13R21S0 20 (by decide) t1746 p148 (by decide +kernel) (by decide +kernel)
lemma q1747 : Good s t1747 := Bundle.recover ready fiveMask_ok wiredM13R21S0 25 (by decide) t1747 p149 (by decide +kernel) (by decide +kernel)
lemma q1748 : Good s t1748 := Bundle.recover ready fiveMask_ok wiredM13R21S0 30 (by decide) t1748 p150 (by decide +kernel) (by decide +kernel)
lemma q1749 : Good s t1749 := shift hs t1749 34426880001 0x164e0074e50003002a570057d7000e0026b100583a0019002a3800585e0013003b850031a5001a0040c9003202001a0045be003204001500409e003333001a0040d30032ea00010045a90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1750 : Good s t1750 := shift hs t1750 34426880032 0x15ff0074e500030029f70057d7000e0029c000583a00190026b100585e0013003b760031a5001a00457c003202001a0040c9003204001500455e003333001a00409e0032ea00010040d30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1751 : Good s t1751 := shift hs t1751 34426880000 0x20a000587b0010001ad80057d7000a00161b0057fa00180015ff00583a001700164e00585e000a001c6500349f0007002c7c00323f0012002c960031ac001d0030070031a80003002df50031920012002c690031cd0009002cf60031ba00120029b60031a600180025da0031a5000d00257f0031db00190026450031f90002002e3f003290001e002b7f0031f4000f0029f70032020016002a570032040010002b440032a9000300265900321e000d00269600324800180029c000333300080026b10032ea000d002a380033b6001d00450b0016ab000600402300127c00030040050012fc0006003b760012d80012003b8500130d0017003fff001a5b0009003bcd0015e2001b004015001a8900020040c90013d100020045be0017f6000b00405f0017f40001003c2c0013bb0003004094001826000b00455e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1752 : Good s t1752 := shift hs t1752 34426881024 0x161b0074e50003002b7f0057d7000e00265900583a001900269600585e00130040a50031a5001a00410c003202001a00411e003204001500405f003333001a003c2c0032ea00010040940033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1753 : Good s t1753 := shift hs t1753 34426880000 0x12940074e500020015aa0057e4001c001ad80057d7000400161b0057fa001b0015ff00583a001600164e00585e000d001c6500349f0015002c7c00323f000a002c960031ac000a002df500319200150029b60031a6001800257f0031db00050026450031f90002002e3f0032900013002b7f0031f400090029f70032020018002a570032040011002b440032a9001400265900321e0002002696003248000c0029c000333300060026b10032ea000b002a380033b6000b00450b0016ab00070040a50016fc0018003fff001a5b001b003bcd0015e20013004015001a89001400410c00139a001800411e001397001100457c0017b8000e0040c90013d1000b0045be0017f6000b00405f0017f4001c003c2c0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1754 : Good s t1754 := Bundle.recover ready fiveMask_ok wiredM13R21S0 35 (by decide) t1754 q1127 (by decide +kernel) (by decide +kernel)
lemma q1755 : Good s t1755 := Bundle.recover ready fiveMask_ok wiredM13R21S0 40 (by decide) t1755 p151 (by decide +kernel) (by decide +kernel)
lemma q1756 : Good s t1756 := shift hs t1756 34426912768 0x1ad80074e50003002e3f0057d7000e0029f700583a0019002a5700585e001300408c0031a5001a004646003202001a004630003204001500457c003333001a0040c90032ea00010045be0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1757 : Good s t1757 := Bundle.recover ready fiveMask_ok wiredM13R21S0 45 (by decide) t1757 q1174 (by decide +kernel) (by decide +kernel)
lemma q1758 : Good s t1758 := Bundle.recover ready fiveMask_ok wiredM13R21S0 50 (by decide) t1758 q1176 (by decide +kernel) (by decide +kernel)
lemma q1759 : Good s t1759 := Bundle.recover ready fiveMask_ok wiredM13R21S0 55 (by decide) t1759 q1193 (by decide +kernel) (by decide +kernel)
lemma q1760 : Good s t1760 := Bundle.recover ready fiveMask_ok wiredM13R21S1 0 (by decide) t1760 p153 (by decide +kernel) (by decide +kernel)
lemma q1761 : Good s t1761 := shift hs t1761 34427895809 0x163f0074e500030026450057d7000e00265700583a001900294900585e0013003fdf0031a5001a003bcd003202001a004015003204001500406c003333001a00407a0032ea000100455f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1762 : Good s t1762 := shift hs t1762 34427895840 0x15810074e5000300257f0057d7000e00296300583a001900265700585e00130040170031a5001a003fff003202001a003bcd0032040015004530003333001a00406c0032ea000100407a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1763 : Good s t1763 := shift hs t1763 34427895808 0x12280074e500080015aa0057d700050015da0057fa001c00158100583a000900163f00585e0012002b0f00323f0015002c36003192000a0029b6003290000f0025da0031f4001800257f003202000d002645003204001a0029500032a9000700261600321e000500265f003248000200296300333300160026570032ea000d0029490033b6000d00450d0016ab00180040170012d80017003fdf00130d000f003fff0017b80009003bcd0013d100130040150017f60013003ffa0017f4001b003bdc0013bb0013004031001826001400453000235e000500406c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1764 : Good s t1764 := shift hs t1764 34427895808 0x1e7200587b00100015aa0057d7000a0015da0057fa001800158100583a001700163f00585e000a001c9200349f0007002b0f00323f0012002e720031ac001d002c960031a80003002c360031920012002bc70031cd0009002d270031ba00120029890031a6001800298e0031a5000d00299c0031db00190029d10031f900020029b6003290001e0025da0031f4000f00257f003202001600264500320400100029500032a9000300261600321e000d00265f003248001800296300333300080026570032ea000d0029490033b6001d00450d0016ab000600402d00127c000300403e0012fc00060040170012d80012003fdf00130d0017004543001a5b00090040530015e2001b004540001a890002003bcd0013d100020040150017f6000b003ffa0017f40001003bdc0013bb0003004031001826000b00453000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1765 : Good s t1765 := shift hs t1765 34427896832 0x15da0074e500030025da0057d7000e00261600583a001900265f00585e00130044cb0031a5001a003b76003202001a003b850032040015003ffa003333001a003bdc0032ea00010040310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1766 : Good s t1766 := shift hs t1766 34427895808 0x12280074e50002001a260057e4001c0015aa0057d700040015da0057fa001b00158100583a001600163f00585e000d001c9200349f0015002b0f00323f000a002e720031ac000a002c3600319200150029890031a6001800299c0031db00050029d10031f900020029b600329000130025da0031f4000900257f003202001800264500320400110029500032a9001400261600321e000200265f003248000c00296300333300060026570032ea000b0029490033b6000b00450d0016ab00070044cb0016fc0018004543001a5b001b0040530015e20013004540001a890014003b7600139a0018003b850013970011003fff0017b8000e003bcd0013d1000b0040150017f6000b003ffa0017f4001c003bdc0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1767 : Good s t1767 := Bundle.recover ready fiveMask_ok wiredM13R21S1 5 (by decide) t1767 p160 (by decide +kernel) (by decide +kernel)
lemma q1768 : Good s t1768 := Bundle.recover ready fiveMask_ok wiredM13R21S1 10 (by decide) t1768 p163 (by decide +kernel) (by decide +kernel)
lemma q1769 : Good s t1769 := Bundle.recover ready fiveMask_ok wiredM13R21S1 15 (by decide) t1769 p165 (by decide +kernel) (by decide +kernel)
def cells30 : List ℕ := [rawCell1920, rawCell1921, rawCell1922, rawCell1923, rawCell1924, rawCell1925, rawCell1926, rawCell1927, rawCell1928, rawCell1929, rawCell1930, rawCell1931, rawCell1932, rawCell1933, rawCell1934, rawCell1935, rawCell1936, rawCell1937, rawCell1938, rawCell1939, rawCell1940, rawCell1941, rawCell1942, rawCell1943, rawCell1944, rawCell1945, rawCell1946, rawCell1947, rawCell1948, rawCell1949, rawCell1950, rawCell1951, rawCell1952, rawCell1953, rawCell1954, rawCell1955, rawCell1956, rawCell1957, rawCell1958, rawCell1959, rawCell1960, rawCell1961, rawCell1962, rawCell1963, rawCell1964, rawCell1965, rawCell1966, rawCell1967, rawCell1968, rawCell1969, rawCell1970, rawCell1971, rawCell1972, rawCell1973, rawCell1974, rawCell1975, rawCell1976, rawCell1977, rawCell1978, rawCell1979, rawCell1980, rawCell1981, rawCell1982, rawCell1983]
def group30 : Short.Bucket s stream stride := ⟨cells30,by decide +kernel,directPush (x:=rawCell1920) (by decide +kernel) q1706 (directPush (x:=rawCell1921) (by decide +kernel) q1707 (directPush (x:=rawCell1922) (by decide +kernel) q1708 (directPush (x:=rawCell1923) (by decide +kernel) q1709 (directPush (x:=rawCell1924) (by decide +kernel) q1710 (directPush (x:=rawCell1925) (by decide +kernel) q1711 (directPush (x:=rawCell1926) (by decide +kernel) q1712 (directPush (x:=rawCell1927) (by decide +kernel) q1713 (directPush (x:=rawCell1928) (by decide +kernel) q1714 (directPush (x:=rawCell1929) (by decide +kernel) q1715 (directPush (x:=rawCell1930) (by decide +kernel) q1716 (directPush (x:=rawCell1931) (by decide +kernel) q1717 (directPush (x:=rawCell1932) (by decide +kernel) q1718 (directPush (x:=rawCell1933) (by decide +kernel) q1719 (directPush (x:=rawCell1934) (by decide +kernel) q1720 (directPush (x:=rawCell1935) (by decide +kernel) q1721 (directPush (x:=rawCell1936) (by decide +kernel) q1722 (directPush (x:=rawCell1937) (by decide +kernel) q1723 (directPush (x:=rawCell1938) (by decide +kernel) q1724 (directPush (x:=rawCell1939) (by decide +kernel) q1725 (directPush (x:=rawCell1940) (by decide +kernel) q1726 (directPush (x:=rawCell1941) (by decide +kernel) q1727 (directPush (x:=rawCell1942) (by decide +kernel) q1728 (directPush (x:=rawCell1943) (by decide +kernel) q1729 (directPush (x:=rawCell1944) (by decide +kernel) q1730 (directPush (x:=rawCell1945) (by decide +kernel) q1731 (directPush (x:=rawCell1946) (by decide +kernel) q1732 (directPush (x:=rawCell1947) (by decide +kernel) q1733 (directPush (x:=rawCell1948) (by decide +kernel) q1734 (directPush (x:=rawCell1949) (by decide +kernel) q1735 (directPush (x:=rawCell1950) (by decide +kernel) q1736 (directPush (x:=rawCell1951) (by decide +kernel) q1737 (directPush (x:=rawCell1952) (by decide +kernel) q1738 (directPush (x:=rawCell1953) (by decide +kernel) q1739 (directPush (x:=rawCell1954) (by decide +kernel) q1740 (directPush (x:=rawCell1955) (by decide +kernel) q1741 (directPush (x:=rawCell1956) (by decide +kernel) q1742 (directPush (x:=rawCell1957) (by decide +kernel) q1743 (directPush (x:=rawCell1958) (by decide +kernel) q1744 (directPush (x:=rawCell1959) (by decide +kernel) q1745 (directPush (x:=rawCell1960) (by decide +kernel) q1746 (directPush (x:=rawCell1961) (by decide +kernel) q1747 (directPush (x:=rawCell1962) (by decide +kernel) q1748 (directPush (x:=rawCell1963) (by decide +kernel) q1749 (directPush (x:=rawCell1964) (by decide +kernel) q1750 (directPush (x:=rawCell1965) (by decide +kernel) q1751 (directPush (x:=rawCell1966) (by decide +kernel) q1752 (directPush (x:=rawCell1967) (by decide +kernel) q1753 (directPush (x:=rawCell1968) (by decide +kernel) q1754 (directPush (x:=rawCell1969) (by decide +kernel) q1755 (directPush (x:=rawCell1970) (by decide +kernel) q1756 (directPush (x:=rawCell1971) (by decide +kernel) q1757 (directPush (x:=rawCell1972) (by decide +kernel) q1758 (directPush (x:=rawCell1973) (by decide +kernel) q1759 (directPush (x:=rawCell1974) (by decide +kernel) q1760 (directPush (x:=rawCell1975) (by decide +kernel) q1761 (directPush (x:=rawCell1976) (by decide +kernel) q1762 (directPush (x:=rawCell1977) (by decide +kernel) q1763 (directPush (x:=rawCell1978) (by decide +kernel) q1764 (directPush (x:=rawCell1979) (by decide +kernel) q1765 (directPush (x:=rawCell1980) (by decide +kernel) q1766 (directPush (x:=rawCell1981) (by decide +kernel) q1767 (directPush (x:=rawCell1982) (by decide +kernel) q1768 (directPush (x:=rawCell1983) (by decide +kernel) q1769 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1770 : Good s t1770 := shift hs t1770 34427928576 0x15aa0074e500030029b60057d7000e00257f00583a001900264500585e0013003ff20031a5001a004023003202001a0040050032040015003fff003333001a003bcd0032ea00010040150033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1771 : Good s t1771 := Bundle.recover ready fiveMask_ok wiredM13R21S1 20 (by decide) t1771 p167 (by decide +kernel) (by decide +kernel)
lemma q1772 : Good s t1772 := Bundle.recover ready fiveMask_ok wiredM13R21S1 25 (by decide) t1772 p168 (by decide +kernel) (by decide +kernel)
lemma q1773 : Good s t1773 := Bundle.recover ready fiveMask_ok wiredM13R21S1 30 (by decide) t1773 p169 (by decide +kernel) (by decide +kernel)
lemma q1774 : Good s t1774 := Bundle.recover ready fiveMask_ok wiredM13R21S1 35 (by decide) t1774 p172 (by decide +kernel) (by decide +kernel)
lemma q1775 : Good s t1775 := Bundle.recover ready fiveMask_ok wiredM13R21S1 40 (by decide) t1775 p174 (by decide +kernel) (by decide +kernel)
lemma q1776 : Good s t1776 := Bundle.recover ready fiveMask_ok wiredM13R21S1 45 (by decide) t1776 p176 (by decide +kernel) (by decide +kernel)
lemma q1777 : Good s t1777 := shift hs t1777 34428944384 0x1a260074e500030029890057d7000e00299c00583a00190029d100585e00130044e60031a5001a00402d003202001a00403e0032040015004543003333001a0040530032ea00010045400033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1778 : Good s t1778 := Bundle.recover ready fiveMask_ok wiredM13R21S1 50 (by decide) t1778 p178 (by decide +kernel) (by decide +kernel)
lemma q1779 : Good s t1779 := Bundle.recover ready fiveMask_ok wiredM13R21S1 55 (by decide) t1779 p179 (by decide +kernel) (by decide +kernel)
lemma q1780 : Good s t1780 := Bundle.recover ready fiveMask_ok wiredM13R21S2 0 (by decide) t1780 p180 (by decide +kernel) (by decide +kernel)
lemma q1781 : Good s t1781 := Bundle.recover ready fiveMask_ok wiredM13R21S2 5 (by decide) t1781 p181 (by decide +kernel) (by decide +kernel)
lemma q1782 : Good s t1782 := Bundle.recover ready fiveMask_ok wiredM13R21S2 10 (by decide) t1782 p182 (by decide +kernel) (by decide +kernel)
lemma q1783 : Good s t1783 := Bundle.recover ready fiveMask_ok wiredM13R21S2 15 (by decide) t1783 p183 (by decide +kernel) (by decide +kernel)
lemma q1784 : Good s t1784 := Bundle.recover ready fiveMask_ok wiredM13R21S2 20 (by decide) t1784 p184 (by decide +kernel) (by decide +kernel)
lemma q1785 : Good s t1785 := Bundle.recover ready fiveMask_ok wiredM13R21S2 25 (by decide) t1785 p187 (by decide +kernel) (by decide +kernel)
lemma q1786 : Good s t1786 := Bundle.recover ready fiveMask_ok wiredM13R21S2 30 (by decide) t1786 p188 (by decide +kernel) (by decide +kernel)
lemma q1787 : Good s t1787 := Bundle.recover ready fiveMask_ok wiredM13R21S2 35 (by decide) t1787 p204 (by decide +kernel) (by decide +kernel)
lemma q1788 : Good s t1788 := Bundle.recover ready fiveMask_ok wiredM13R21S2 40 (by decide) t1788 p205 (by decide +kernel) (by decide +kernel)
lemma q1789 : Good s t1789 := Bundle.recover ready fiveMask_ok wiredM13R21S2 45 (by decide) t1789 p207 (by decide +kernel) (by decide +kernel)
lemma q1790 : Good s t1790 := Bundle.recover ready fiveMask_ok wiredM13R21S2 50 (by decide) t1790 p206 (by decide +kernel) (by decide +kernel)
lemma p214 : Good s v214 := Short.verify (d:=stride) hs stream_ok v214 [(0x24000000000000000000000000000000000000000000000000000000000000000000,group26), (0xe00233000130036006000000000015c001400499000000480000000000000,group28), (0x1259e48bcd5e0b170000000000000000000000000000000000000000000000000000000000000000,group29), (0x2d1b6b75e92424ae865c2abc4f421d5d655241147cdd156a042cde60afbbdb63721c967fb5ca6a9d,group30)] (Packet.join (Packet.add 8 q1770 (Packet.add 25 q1771 (Packet.add 8 q1772 (Packet.add 5 q1773 (Packet.add 30 q1774 (Packet.add 23 q1775 (Packet.add 23 q1776 (Packet.add 13 q1777 (Packet.add 20 q1778 (Packet.add 30 q1779 (Packet.add 3 q1780 (Packet.add 27 q1781 (Packet.add 5 q1782 (Packet.add 22 q1783 (Packet.add 14 q1784 (Packet.add 16 q1785 (partial_zero s))))))))))))))))) (Packet.add 26 q1786 (Packet.add 22 q1787 (Packet.add 28 q1788 (Packet.add 6 q1789 (Packet.add 12 q1790 (partial_zero s))))))) (by decide +kernel)
lemma q1791 : Good s t1791 := Bundle.recover ready fiveMask_ok wiredM13R9S0 10 (by decide) t1791 p109 (by decide +kernel) (by decide +kernel)
lemma q1792 : Good s t1792 := Bundle.recover ready fiveMask_ok wiredM13R21S2 55 (by decide) t1792 p51 (by decide +kernel) (by decide +kernel)
lemma q1793 : Good s t1793 := shift hs t1793 1099511660547 0x158a0074e5000300285f0057d7000e0024f400583a001900288b00585e00130039100031a5001a003daa003202001a00421a0032040015003dd2003333001a003ddb0032ea00010042160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1794 : Good s t1794 := shift hs t1794 1099511660609 0x11c30074e500030024ce0057d7000e00253f00583a00190024fa00585e00130035f90031a5001a003dc5003202001a003db20032040015003dc4003333001a003de10032ea0001003dd20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1795 : Good s t1795 := shift hs t1795 1099511660640 0x15b20074e500030028c70057d7000e00286600583a001900253f00585e00130038eb0031a5001a00422a003202001a003dc5003204001500421c003333001a003dc40032ea0001003de10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1796 : Good s t1796 := shift hs t1796 1099511660608 0xefc0074e5000800153b0057d700050011520057fa001c0015b200583a00090011c300585e001200201500323f0015001e18003192000a002821003290000f00245e0031f400180028c7003202000d0024ce003204001a00248c0032a9000700247600321e00050020a50032480002002866003333001600253f0032ea000d0024fa0033b6000d003cb40016ab00180038eb0012d800170035f900130d000f00422a0017b80009003dc50013d10013003db20017f60013003d5e0017f4001b0039730013bb001300396c001826001400421c00235e0005003dc4001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1797 : Good s t1797 := shift hs t1797 1099511660608 0x107700587b001000153b0057d7000a0011520057fa00180015b200583a00170011c300585e000a00251300349f000700201500323f0012001e0f0031ac001d0023020031a80003001e1800319200120022ed0031cd0009001ee70031ba001200237e0031a60018001edd0031a5000d0024230031db0019001fe10031f90002002821003290001e00245e0031f4000f0028c700320200160024ce003204001000248c0032a9000300247600321e000d0020a50032480018002866003333000800253f0032ea000d0024fa0033b6001d003cb40016ab0006003ceb00127c00030039290012fc00060038eb0012d800120035f900130d0017003d10001a5b00090039220015e2001b003950001a890002003dc50013d10002003db20017f6000b003d5e0017f400010039730013bb000300396c001826000b00421c00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1798 : Good s t1798 := shift hs t1798 1099511661570 0x11410074e500030024c00057d7000e00205100583a001900249000585e00130038fb0031a5001a003984003202001a003d48003204001500396c003333001a0039960032ea0001003d590033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1799 : Good s t1799 := shift hs t1799 1099511661601 0xe750074e500030020b20057d7000e0020a500583a001900205100585e00130036010031a5001a00399c003202001a0039840032040015003973003333001a00396c0032ea00010039960033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1800 : Good s t1800 := shift hs t1800 1099511661632 0x11520074e5000300245e0057d7000e00247600583a00190020a500585e00130038fd0031a5001a003d20003202001a00399c0032040015003d5e003333001a0039730032ea000100396c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1801 : Good s t1801 := shift hs t1801 1099511661600 0xc6f0074e500080011330057d7000500114d0057fa001c00115200583a0009000e7500585e0012001b1c00323f0015001e7c003192000a0024fb003290000f00247f0031f4001800245e003202000d0020b2003204001a0024dc0032a9000700248c00321e0005002055003248000200247600333300160020a50032ea000d0020510033b6000d0038ee0016ab00180038fd0012d8001700360100130d000f003d200017b8000900399c0013d100130039840017f60013003d5b0017f4001b0039b20013bb00130039970018260014003d5e00235e0005003973001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1802 : Good s t1802 := shift hs t1802 1099511661600 0xd4c00587b00100011330057d7000a00114d0057fa001800115200583a0017000e7500585e000a00205c00349f0007001b1c00323f00120019330031ac001d001e9a0031a80003001e7c0031920012001e180031cd00090019da0031ba001200202c0031a60018001f660031a5000d001edd0031db0019001b2c0031f900020024fb003290001e00247f0031f4000f00245e00320200160020b200320400100024dc0032a9000300248c00321e000d002055003248001800247600333300080020a50032ea000d0020510033b6001d0038ee0016ab00060038e800127c00030036070012fc00060038fd0012d8001200360100130d00170038eb001a5b00090035f90015e2001b003606001a89000200399c0013d100020039840017f6000b003d5b0017f400010039b20013bb0003003997001826000b003d5e00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1803 : Good s t1803 := shift hs t1803 1099511662593 0x11be0074e5000300251a0057d7000e00205500583a00190024e900585e001300391c0031a5001a0039b0003202001a003daf00320400150039b2003333001a0039970032ea0001003d600033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1804 : Good s t1804 := shift hs t1804 1099511662624 0x114d0074e5000300247f0057d7000e00248c00583a001900205500585e00130039030031a5001a003d38003202001a0039b00032040015003d5b003333001a0039b20032ea00010039970033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1805 : Good s t1805 := shift hs t1805 1099511662592 0xe5f0074e5000800155e0057d7000500158c0057fa001c00114d00583a00090011be00585e0012001b9400323f0015002303003192000a002908003290000f0028990031f4001800247f003202000d00251a003204001a0028950032a900070024dc00321e0005002519003248000200248c00333300160020550032ea000d0024e90033b6000d003c940016ab00180039030012d8001700391c00130d000f003d380017b800090039b00013d10013003daf0017f60013003d8e0017f4001b0039a20013bb0013003da80018260014003d5b00235e00050039b2001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1806 : Good s t1806 := shift hs t1806 1099511662592 0x103000587b001000155e0057d7000a00158c0057fa001800114d00583a00170011be00585e000a00209e00349f0007001b9400323f0012001df30031ac001d0023340031a800030023030031920012001e7c0031cd0009001f0a0031ba00120024290031a600180023f20031a5000d001f660031db0019001fe70031f90002002908003290001e0028990031f4000f00247f003202001600251a00320400100028950032a900030024dc00321e000d002519003248001800248c00333300080020550032ea000d0024e90033b6001d003c940016ab00060038d300127c00030039560012fc00060039030012d8001200391c00130d00170038fd001a5b00090036010015e2001b0038fb001a8900020039b00013d10002003daf0017f6000b003d8e0017f400010039a20013bb0003003da8001826000b003d5b00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1807 : Good s t1807 := shift hs t1807 1099511663616 0x158c0074e500030028990057d7000e0024dc00583a001900251900585e0013003cd50031a5001a003d7e003202001a003d700032040015003d8e003333001a0039a20032ea0001003da80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1808 : Good s t1808 := shift hs t1808 1099511662592 0xe5f0074e500020010ae0057e4001c00155e0057d7000400158c0057fa001b00114d00583a00160011be00585e000d00209e00349f0015001b9400323f000a001df30031ac000a00230300319200150024290031a60018001f660031db0005001fe70031f9000200290800329000130028990031f4000900247f003202001800251a00320400110028950032a900140024dc00321e0002002519003248000c00248c00333300060020550032ea000b0024e90033b6000b003c940016ab0007003cd50016fc00180038fd001a5b001b0036010015e200130038fb001a890014003d7e00139a0018003d700013970011003d380017b8000e0039b00013d1000b003daf0017f6000b003d8e0017f4001c0039a20013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1809 : Good s t1809 := Bundle.recover ready fiveMask_ok wiredM13R6S0 15 (by decide) t1809 q661 (by decide +kernel) (by decide +kernel)
lemma q1810 : Good s t1810 := shift hs t1810 1099511693314 0x15780074e500030028a30057d7000e00249100583a001900285f00585e00130038ff0031a5001a003dfa003202001a0042210032040015003db2003333001a003daa0032ea000100421a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
