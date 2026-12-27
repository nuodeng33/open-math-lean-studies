module
public import FirstSliceBulk019M00013
meta import FirstSliceSwitch019D
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell2026 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d0251a3b20e46c43285e84c039ad3dbb5a8016aaf98d69ee5a0bd8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1811 : ℕ := Short.expand stream stride rawCell2026
def rawCell2027 : ℕ := by
  run_tac
    let w := short (thin 10 0x29be51bdfa0e8654328d884cbbdad0b7c1a7b76aa2cd069f31a0bdcb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1812 : ℕ := Short.expand stream stride rawCell2027
def rawCell2028 : ℕ := by
  run_tac
    let w := short (thin 28 0x3c095001e51599e5e537ca97409654aa55640ca541820f499430f7e8351d90d20ea073fc40a0a080a1950b23620d42f41ae50d60bbdab80734f16f812f6ed4e005a9b93b5b3a36a6716d5059a02be6341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1813 : ℕ := Short.expand stream stride rawCell2028
def rawCell2029 : ℕ := by
  run_tac
    let w := short (thin 40 0x61396001e52999e5c537cb77409548b481e954a942a15d2d3407206548a8104c921523f543152a534c710cd1e14283043c93283defd0b23b21041d4067f88341410c432a0846c41a85e875ca1a336a34335268c5ded48039abb793493306b6690d09edda1400b4b727682746d0ce2da58b3401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1814 : ℕ := Short.expand stream stride rawCell2029
def rawCell2030 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a4a51a5020e0504328bc84cd75ad1cdb5a7836aa746d68e2da0ba7b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1815 : ℕ := Short.expand stream stride rawCell2030
def rawCell2031 : ℕ := by
  run_tac
    let w := short (thin 10 0x199e51a4ca0e3fc4320a084cb69ad3ab35a39b6aae4ed68e8da09c5b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1816 : ℕ := Short.expand stream stride rawCell2031
def rawCell2032 : ℕ := by
  run_tac
    let w := short (thin 28 0x3da9514ef296a4a5e333ca9692964caa554b49053f620f8a64309328352810d41ba0741d40a970808ff10b02820d45e41ad10d60b69ab9aeb4f756692736d4de0da9b9fb5b3b76a6f6cd51c9da29d1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1817 : ℕ := Short.expand stream stride rawCell2032
def rawCell2033 : ℕ := by
  run_tac
    let w := short (thin 40 0x5699614ef2aaa4a5c333cb76929540b081d954a944015d2f44065a484a40ca4c8595239e43078e836a54acd601427ec43d14c83d2650b25021083740683a8352e10c1fe20805041a8bc875a21a3185b4333968c5b4d48d75ab977b4900e6b660cd08e6da13c1b4b73f68276ed0ded9a5b93b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1818 : ℕ := Short.expand stream stride rawCell2033
def rawCell2034 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a4a51c5320e41d43297084db25ad3d5b5a7bc6aae7ed68edda0bdb341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1819 : ℕ := Short.expand stream stride rawCell2034
def rawCell2035 : ℕ := by
  run_tac
    let w := short (thin 35 0x7b528974a5e53bca4a92976ccf2d9a4a5682c215655295100528b490a9cf218a9528b580509fb109c532094994309408460dd0a20ea024b84187f881814105a2f20b68868ed92d60bbdad8073533066a8f56d61ef1a8bab34e39b696f06d2dcfdae1dbb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1820 : ℕ := Short.expand stream stride rawCell2035
def rawCell2036 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 771)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1821 : ℕ := Short.expand stream stride rawCell2036
def rawCell2037 : ℕ := by
  run_tac
    let w := short (thin 10 0xa4a1c2220e47643308284cce5ad3ef35a14682af6ed6a005a08aec01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1822 : ℕ := Short.expand stream stride rawCell2037
def rawCell2038 : ℕ := by
  run_tac
    let w := short (thin 10 0x3ca1c1820e7bf4328ec84cc2dad0aa41a7de6aa2df069edda0c00b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1823 : ℕ := Short.expand stream stride rawCell2038
def rawCell2039 : ℕ := by
  run_tac
    let w := short (thin 28 0x73e95086c5169de5e0079490292a4056854bd10506beaf7ec4310608361110d45320749940a940809efd0b23b20d84141a1a5060c2dab99cb4f154812fbcd4c51a09bab35b39b6a6f06d505be02bdbb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1824 : ℕ := Short.expand stream stride rawCell2039
def rawCell2040 : ℕ := by
  run_tac
    let w := short (thin 40 0x91196086c52a9de5c00795702929499081c0ad0915ba1d6e84065e8848b4d0499c2127a043073c834fd50ca302020d7d7cfd883e0c10b4222108a64069328352810c3dfa0847641b08287434a03384b4373068c616d48ce5abb6a3493526b6dccd09f79a10a340b756682736d0de0da58b7c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1825 : ℕ := Short.expand stream stride rawCell2040
def rawCell2041 : ℕ := by
  run_tac
    let w := short (thin 10 0x29de51bf620e49943294084db61ad3e035a7926aaeacd68e6da0bc1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1826 : ℕ := Short.expand stream stride rawCell2041
def rawCell2042 : ℕ := by
  run_tac
    let w := short (thin 35 0xe7d28a79a5e21b144a7797601e5580a4a6a6421502b41456e828bd10abd02183f540a8c080835f59bf62098304310888462990a24ca024a0418f7e8191d905c20a0b0d280edb0d61b51ad9a93536e66a8f80d61e49a88aa40e7de69628d02dd59ae1cdb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1827 : ℕ := Short.expand stream stride rawCell2042
def rawCell2043 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 778)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1828 : ℕ := Short.expand stream stride rawCell2043
def rawCell2044 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1829 : ℕ := Short.expand stream stride rawCell2044
def rawCell2045 : ℕ := by
  run_tac
    let w := short (thin 10 0x10d8a186beae83043308884dbadad0bd41a17282a2a9069f79a08a3401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1830 : ℕ := Short.expand stream stride rawCell2045
def rawCell2046 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 781)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1831 : ℕ := Short.expand stream stride rawCell2046
def rawCell2047 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 782)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1832 : ℕ := Short.expand stream stride rawCell2047
def rawCell2048 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 783)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1833 : ℕ := Short.expand stream stride rawCell2048
def rawCell2049 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 784)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1834 : ℕ := Short.expand stream stride rawCell2049
def rawCell2050 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 805)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1835 : ℕ := Short.expand stream stride rawCell2050
def rawCell2051 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 339)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1836 : ℕ := Short.expand stream stride rawCell2051
def rawCell2052 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 302)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1837 : ℕ := Short.expand stream stride rawCell2052
def rawCell2053 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 304)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1838 : ℕ := Short.expand stream stride rawCell2053
def rawCell2054 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 600)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1839 : ℕ := Short.expand stream stride rawCell2054
def rawCell2055 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 598)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1840 : ℕ := Short.expand stream stride rawCell2055
def rawCell2056 : ℕ := by
  run_tac
    let w := short (thin 40 0x57f960c392a9a225c556cb77259548f081e850a915821d81b2870985487ed04c609523964307fa835ec50ca33a023a443d34a53ce490b4fe9503a040672283696cac3e520841841a8a88765d5a335034332468cd18d48c9dab889c097746b6f5ad08dc9a1192b4b6a9682688d0ccd5a5898c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1841 : ℕ := Short.expand stream stride rawCell2056
def rawCell2057 : ℕ := by
  run_tac
    let w := short (thin 10 0x1a2251cd294e3914334b654dad5ad182b5a0076aad52d68d11a099ab41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1842 : ℕ := Short.expand stream stride rawCell2057
def rawCell2058 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 695)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1843 : ℕ := Short.expand stream stride rawCell2058
def rawCell2059 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 611)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1844 : ℕ := Short.expand stream stride rawCell2059
def rawCell2060 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 321)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1845 : ℕ := Short.expand stream stride rawCell2060
def rawCell2061 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 336)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1846 : ℕ := Short.expand stream stride rawCell2061
def rawCell2062 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath24 (← fetch 338)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1847 : ℕ := Short.expand stream stride rawCell2062
def rawCell2063 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3752c16606ec5245769794b6a3d5a71935f538d8d58d20000000000000000000000000000000000,1), (0x1500040,2), (0x600d1020088800054a203016b0346980006c9dab42c1020467ba5ed480003800000000000000000,3), (0xcdd53e9a60c01a05ab1100980001400600000000001e006e00683a0000190032002000002a00e00f,4), (0xf7516504be26ecd7c83284ba4deea7f023c6564a64446f46508b70e81801980033e1e1a5015078d4,5), (0x37440796000700078000bbc00000a2b0318b589808dbbc08d0426606f34ebdc9272af4c9a94e6bd4,6), (0xc93005d00bd044aaafd7788008201c02540978169d08f0c599,7), (0x120a8000000170640d0536a35c00000000000000000,9), (0x3800000000000000000000000000000000000000000000000000000000000000000000,10), (0xc010e5c6711df3b052a0e82c0002c0058760000000000,11), (0xbd2ebe81c59f2129f66acced023d046e554962582db595e40c9000600000000000000004c00c8000,13), (0x9f890b010990c58eb4a992b93b2e370c1c69ea4f39604eb53b8363eef9d0c85e110d69db70e0943d,14), (0x7c5fa51f50c0219718a1035ddbc241106fd8a775ec7a571d3000840a80000080003c000016000000,15), (0x48000100003c00000a0001200001ac45130010e4f3115ba0f4979a2c95cd393da053c49a02f30d7,16), (0x33a76c1ca59f47b54dd5add1e3684510ddd99ae2c584b556ef7696bf00000d000003c00000000180,17), (0x5b004c023101580eaba0e1edaaac18bc6da72ed8870d9dd2a9da119a35efac615707b175c310a257,18), (0x2d01ec2419e5800c035801c0fc801105f4a1280088005065800500fa030e046603a74804e78028e0,19), (0x7aa06f41b07aa070180d81dddf05bf4edc103c8078f6906621bb483edad0329a3fb9de8520,20), (0xac819051c0102900481b581dadc5e0bd01a06b400581b01a802038004c1c2b27cb1c600000178300,21), (0xa68005f3600054005fa5002a08024d005202d00303780,22), (0xca0cf08c32c5321417436f4b15920a181c5e41770540000000000000000000000000000000000000,27), (0x1403000039e004c0020009630a860400008009800007280002fd7f882a0cbb,28), (0xb74b7543867e29b6845178f42515591d18570ca88ae1bb441d40181c822400,29), (0x866937e0eb777300cde15498e4cdc66e33e2ee11912115f1317c0000000000000000000000000000,31), (0x99a4bc3180c4388fc8,32)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v215 : ℕ := Short.expand stream stride rawCell2063
def rawCell2064 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1848 : ℕ := Short.expand stream stride rawCell2064
def rawCell2065 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 256)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1849 : ℕ := Short.expand stream stride rawCell2065
def rawCell2066 : ℕ := by
  run_tac
    let w := short (thin 10 0x1dc651a17a0e49843292484c035ad3dcb5a7b16aafd0d69f65a0bf1341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1850 : ℕ := Short.expand stream stride rawCell2066
def rawCell2067 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3e021d1c0ab539f3a729bba0b7288e2f42f602b090ed28000000000000000000000000000000000,1), (0x5003c0,2), (0x780030340b240306ee80401958148d0000899c71880ce4b2fa83c1be40007800000000000000000,3), (0x63b28c899c8060608f100d000016004000000000004005620481a0000150022004000001a060c0b,4), (0x259fa32012c15e60f9f9c677d4017b3b1302b39ef3698212641ea3cc500b6000c42d290865502357,5), (0x6ba006e080020006800043400003c4682274bcf9019dcd0d03418913f913191162a1f9a96848967e,6), (0x3db73a4af5369a3e652a55c00f680706300f180a7a2ad893d4,7), (0xb83a070000000110341d057862f800000000000000000,9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,10), (0x903b0d4ea69f6a5f42a0a00c000040069ac0000000000,11), (0x99ea561c7bc6c9a0a915a3a298db6e780685c457b747e1281aa50150000000000000000540040000,13), (0xfb98a81f4d9156f71c7bde5d60dc258fde0286561e7548888da498d7855b7290ca2e320f2265929,14), (0x651cd902112c79ddd6bd10b5d4a67ce3ee3b3b312c232f49c7c01a08800606c00060000018000000,15), (0x200003c0005800003c0d012000005759cfdd2a95c4401c4825f7b0848511a3b4e42fd463a25e9f5,16), (0xf58475c473e30664d863ccf7a230752537bac7af002dbd4a27749f36800089000000c000000003c0,17), (0xa44084029902200d0a00a2d7c7c413657ac74e899e6d05ea0451a6b5d01cda8702f9b5429ad3dad9,18), (0x7b415778def1013782d700c17e000c067dc830007000d069a002018c02e004a001a0ef0136503560,19), (0x39c0c0c0405920e00a0702afc51321cddacc5e261fb4d8269237ceb5407dd22891f1d03560,20), (0xa001606d20782750340e0814ce902061c1907600d240b06220e006061012b65cbc9dc000011c0240,21), (0xaec0023ac004f600558704480f018300aa06280202400,22), (0xeb445a86a6447b56b261cd19075b58081ecf69d201c0000000000000000000000000000000000000,27), (0xd07800060e001c0058015bf8fd3800000000b800000a20003b42aacb88589,28), (0x19532e291c16a0220efe61f063a759c7c103698023d37b630e0408a0d27f0000,29), (0x13ee1369b92919a6c526951e920bd20e9b5baad67381234cc1080000000000000000000000000000,31), (0x209bdac9319749d0561805ce,32)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v216 : ℕ := Short.expand stream stride rawCell2067
def rawCell2068 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1851 : ℕ := Short.expand stream stride rawCell2068
def rawCell2069 : ℕ := by
  run_tac
    let w := short (thin 10 0x20a1a1720e50143304684dc31ad1ceb5a7606aafd6d69e8da08dcc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1852 : ℕ := Short.expand stream stride rawCell2069
def rawCell2070 : ℕ := by
  run_tac
    let w := short (thin 10 0x1bea51821a0e4b64329ca84cd9dad1bd35a3736aafd8d69fcda0bf5b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1853 : ℕ := Short.expand stream stride rawCell2070
def rawCell2071 : ℕ := by
  run_tac
    let w := short (thin 10 0x94a1a0a20e81343296c84dba9ad3b2b5a37a6aa2b7069fb1a0bf9b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1854 : ℕ := Short.expand stream stride rawCell2071
def rawCell2072 : ℕ := by
  run_tac
    let w := short (thin 28 0x44c950d0d294018ae0129496fa96556e554b15051fe20f42a43082883410d0d42ba077fb40a98080a04d0b25b20d4e541a60ad61ba9ab9b3b4f7656926f4d4cdcda98d141b7a86a6f4ed5056e02bf6341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1855 : ℕ := Short.expand stream stride rawCell2072
def rawCell2073 : ℕ := by
  run_tac
    let w := short (thin 40 0x582960d0d2a8018ac0129576fa9548e081eadca941995d88128658a848aed04cb59529462b06d0834e8d0cd381423fc43c85483d0510b021a10857406ff68353010c409a084b641a9ca874c15a317934300068cdd4d48d9dabb95b493606b66b8d08de9a11b9b4b1a2802f50d0de9da58adc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1856 : ℕ := Short.expand stream stride rawCell2073
def rawCell2074 : ℕ := by
  run_tac
    let w := short (thin 10 0x68a1a43a0e4c143305c84dc59ad1cf35a7676aaf4ed69e91a089d401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1857 : ℕ := Short.expand stream stride rawCell2074
def rawCell2075 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c1651d5f14e4c043298284cd45ad1dcb5a39e6aaf50d69e9da0bd2341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1858 : ℕ := Short.expand stream stride rawCell2075
def rawCell2076 : ℕ := by
  run_tac
    let w := short (thin 10 0x18a1a1520e7fb43298084dbf5ad3b135a3b96aa345069ea1a0bd3b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1859 : ℕ := Short.expand stream stride rawCell2076
def rawCell2077 : ℕ := by
  run_tac
    let w := short (thin 28 0x41e950d03294058ae003149705964044854ca10520ea0f47a430854836af8ad417a0785740a9f4809fed0b26020d4c141a5f2d61bf5ab9a8b4f762692772d4ce79a98c6c1b7d26a700cd5068a02bd4341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1860 : ℕ := Short.expand stream stride rawCell2077
def rawCell2078 : ℕ := by
  run_tac
    let w := short (thin 40 0x59b960d032a8058ac00315770595490481c0890942795d8e5286650848b1504cc01529cf2b0808834da10cd5194241d43c8f483d0a90b55f15082f4070ae8353e90c3fda084c041a982874be5a318234300868cdfad48d45abb753493676b667cd08ee5a11cf34b18d802fa4d0e019a58d1401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1861 : ℕ := Short.expand stream stride rawCell2078
def rawCell2079 : ℕ := by
  run_tac
    let w := short (thin 10 0x13ca1a5ba0e4fa43306a84dcbdad1d4b5a7af6aafa4d6a019a08acc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1862 : ℕ := Short.expand stream stride rawCell2079
def rawCell2080 : ℕ := by
  run_tac
    let w := short (thin 10 0x58a1a3d20e8574329f484db95ad3cab5a3a96aa31b069f49a0c03341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1863 : ℕ := Short.expand stream stride rawCell2080
def rawCell2081 : ℕ := by
  run_tac
    let w := short (thin 28 0x70a95158129517cae00b14904f2a4102855c210541ba0f8334308f48352dd0d08bea782f40b11880a15d0b27d20d83541ad8ad61b95abb97b4f795692752d4debda98e341b7fd6a62a705063602be9341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1864 : ℕ := Short.expand stream stride rawCell2081
def rawCell2082 : ℕ := by
  run_tac
    let w := short (thin 40 0x9379615812a917cac00b15704f294a8281c2050912ca1d2a1406e10848ca10499a212390430f748350110ca14a0283743d06683d1e90b25ba10117d4705e8362310c42ba084fa41b06a875b15a318534332368cdcad49cbdabb7eb493516b6e2cd08ea5a13d7b4b1c6802ffad0c54e058c6c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1865 : ℕ := Short.expand stream stride rawCell2082
def rawCell2083 : ℕ := by
  run_tac
    let w := short (thin 10 0x117ca1c19a0e82f43311884c3ca0d3af35a77a6aa38d069ff5a08a9c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1866 : ℕ := Short.expand stream stride rawCell2083
def rawCell2084 : ℕ := by
  run_tac
    let w := short (thin 35 0xe1528a95a5e5604a445f2b602c55813ca6aa0a150814144b2829c210a9c821840440a85280a0dd09c19a0947a43096e84445f5a417a0288c4190ae8193e905c1aa0b6c568e1e5061bf5ad9a8b537166a8ebcd61de9a8bcab4e3a9696f5ed2c71a0e3feb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1867 : ℕ := Short.expand stream stride rawCell2084
def rawCell2085 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 760)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1868 : ℕ := Short.expand stream stride rawCell2085
def rawCell2086 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 779)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1869 : ℕ := Short.expand stream stride rawCell2086
def rawCell2087 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 797)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1870 : ℕ := Short.expand stream stride rawCell2087
def rawCell2088 : ℕ := by
  run_tac
    let w := short (thin 10 0x1808a1a5c94e53a2b2bba54e640ad4f995aa012aa6cc86a9e4a09eea01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1871 : ℕ := Short.expand stream stride rawCell2088
def rawCell2089 : ℕ := by
  run_tac
    let w := short (thin 10 0x11b0a1caf94e9ba2b339c54d1335d13ceba29bd6a8f7ae8b3750a556a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1872 : ℕ := Short.expand stream stride rawCell2089
def rawCell2090 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x14c44e3209e1af6ba71721731b625ef1a81eb0dde4694d2a8d4b0b2c1272e53d000000000000000,1), (0x11001a0,2), (0x681280000a08170274c0040bb008190000b892b1b5707aedb68d158600002800000000000000000,3), (0xbaa901e348102006ebae07240000e004800000000014006c40b80200000c001a00280000280b3801,4), (0x916c9bdedb3e9e029ebde8f471903d9a8a708718df2115aa4911c3daa40b1001d053198d69207788,5), (0xa3ac0e39400680030000a5800003548005e09c1cde69e505d893d6056f0d38ed13d037a645d156cb,6), (0xd1e67e2d4b28fda2aa040d8002d011059408980232c62539a7,7), (0x7826098000000030401d052d69e000000000000000000,9), (0xf000000000000000000000000000000000000000000000000000000000000000000000,10), (0x8828af389d638ca73b20901e0001e0069c30000000000,11), (0xc2356aedf972fa966d0fb2e4cbcf5b91a6a153ab99ae2a9016c780b0000000000000000700090000,13), (0x1b8fd81d7b1c4144ea6cbeb4941f4540580193a9e30502ade66530f5b0bb6b6f2ba2427614295cf,14), (0xf6fd37240c949b4428f77b8d34d79720f5b257a2d6c0c841c7a2ac02801e03800004000030000000,15), (0x34000040005c00002c0c812000002efb59c1aa0651ccc1cc7cf3927ab5659b1de56ce2357d3b178,16), (0xdf53278559b6e27e0b89377d8245e9940ad2807e8bc29029443ce1670000c4800003a000000000e0,17), (0x808c83a50664018960c33d76b81311aacd5b9564171be968b5539ace6bf1b35750548903d097bb,18), (0xf0005e08412c0171812e03c17e80150001cab800b000c0564000409e804f00320a71250633800780,19), (0x372b104cc0c8809035e078280c81cc2b3196c183174279b3cfd214c694a5d135472a40174548ec40,20), (0x6c05078608024a04c14081fd4d1a05dc0b028e0c3c1201e6028340cd4142eaa49b68000802981f2,21), (0x9e000a4580049c00316904e20e815d041406700605b80,22), (0xeb445a86a6447b56b261cd19075b58081ecf69d201c0000000000000000000000000000000000000,27), (0x8df46e49fdcbc000000f05800047a007400d8011a740b2800001400e800000a20002742aacb88589,28), (0x40d22562a495973b268264eec05fd5ca64210793768f217b99e4c31483e3eb94,29), (0x8686d124d48f672c26ecde42dbec526c1a45898b7271a9e27d980000000000000000000000000000,31), (0x30019b8998e0d15cf6edcea8acf75bc08eac93196a4d056180af2,32)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v217 : ℕ := Short.expand stream stride rawCell2090
def rawCell2091 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1873 : ℕ := Short.expand stream stride rawCell2091
def rawCell2092 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 254)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1874 : ℕ := Short.expand stream stride rawCell2092
def rawCell2093 : ℕ := by
  run_tac
    let w := short (thin 10 0x1c4a5180020e4344328fa84ccd5ad1abb5a3656aaf38d69e2da0bd9341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1875 : ℕ := Short.expand stream stride rawCell2093
def rawCell2094 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x440f580400a80803fbc07413a00c98800078fd88129a093dc322e29e80005400000000000000000,3), (0x4c9ede1342400e0cce7c058400016003400000000038002cc0682a00001e001c001c00001c0acc1e,4), (0x2d710f31acec40a68ac2c3ac160c0dbc93c0ab3706b2bcddb5ee3c2c0413a800b3f53b8115806848,5), (0x1e6407bd0004c00c0000c340000110b0362b2cc9c565b7d2e8b526ba5e7d49b61308285e10e247dc,6), (0xf066244792109b53268507800d1c1a03dc0cec095bf6930d5e,7), (0x10020000000000a06003001b900000000000000000000,9), (0xc800000000000000000000000000000000000000000000000000000000000000000000,10), (0x26c0bb1e714c59e3800000000000044000000000000,11), (0x95d59a2626e5795859974426f7414147b6ff190ff253a8e011ac80a0000000000000000000000000,13), (0x3a09b283531c964e30245b6e1898944c82f965440d2ecd408ff0c9e235378bf59266269b7daf3d39,14), (0x139b17ae0a06f836142e3f1a59ef7d5ac3431b0f52b5313e5da4820000120580007000001a000000,15), (0x780006c0000c0000000e80600000ac81d015294c13986cd367bc431efcb6a91be25e883ae211db4,16), (0x446462a40a84ed5afb6b2c9d86af88f66a1889c8ae826e69ae8f3495800001c00001e00000000300,17), (0xedc00d00050024004a0004ccf03c00002768ea2068c6177a9df368fb41edad1d8113dd03babd6720,18), (0x1a80ae96a9f540d0030705006100160460742000c800d0736003012180e3007c00ad6502f7006860,19), (0x5400010e0a8140e80049acfde328f16ce259295e2368c8ba3412d29b1dce495b033a0,20), (0x681900120d001502000c000ae19203e81305a800401e00120d000004c1619d26e84e00000090000,21), (0xae0005c240001200006a02e805816b05ce0e081a07700,22), (0xa000000000000000000000000000000000000000000000000000000000000000000,26), (0xe7539f466a2dfb501056038670688706ae014413e52eabea9906e802170106000903800000000000,28), (0x24b1d913bab454301e1088ed6f5a7043b315a7d24f93e84735f59b3f2b69a38c29a3145343b48058,29), (0x5274d6efd2404b4d88b9553a8e843bb2cab40609f1f83a542851fcc15b77be86f4390df76b94d53b,30), (0xb03b8665b50f1aab9ba9d3dfd54270,31), (0x1e9b48200000000000000000000000000100a0e8000003a80000000000,32)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v218 : ℕ := Short.expand stream stride rawCell2094
def rawCell2095 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1876 : ℕ := Short.expand stream stride rawCell2095
def rawCell2096 : ℕ := by
  run_tac
    let w := short (thin 10 0x5b0a1a4920e95543328284ccf5ad3ecb5a7e26aa6df068bfa0098e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1877 : ℕ := Short.expand stream stride rawCell2096
def rawCell2097 : ℕ := by
  run_tac
    let w := short (thin 10 0x6bca1a6ea0e95f4332d284cd81ad3e5b5a7e86aa64f0690f2009b7c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1878 : ℕ := Short.expand stream stride rawCell2097
def rawCell2098 : ℕ := by
  run_tac
    let w := short (thin 10 0x172ca1c0220e1add732be84dcadad0ac41a7cb6ab077068c9e00a1e401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1879 : ℕ := Short.expand stream stride rawCell2098
def rawCell2099 : ℕ := by
  run_tac
    let w := short (thin 28 0x8df950036514094ae2e59491af2a4b54854aed05432a0f4144310088353750d3fda0781340a96c8086b75b4afa0d96941ae08d61cadab9b034f158812f96d4dfa1a98adc1b7ec6a6fe6d520ee02993c01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1880 : ℕ := Short.expand stream stride rawCell2099
def rawCell2100 : ℕ := by
  run_tac
    let w := short (thin 40 0x9ab960036528094ac2e59571af2952c281d6a90913c21d28b406576849bcd04994a123c1430746835f6d0ca31a0286543c82883e0110b26ea107fb4070268352d90c0d6ea895f41b2d2875c11a338bb4332968ce56d48d81ab8a3c097a96b6f38d09f2da13f434b15b802fd8d0dfcda5c1dc01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1881 : ℕ := Short.expand stream stride rawCell2100
def rawCell2101 : ℕ := by
  run_tac
    let w := short (thin 10 0x1cce51d5d14e4e5432a0284ccf9ad1b9b5a39d6aafe6d69fada0bd1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1882 : ℕ := Short.expand stream stride rawCell2101
def rawCell2102 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x21cd85b40388bebcce29e41ab6b5b2a9479968e241260520ed4188d9437c4140eeaf6ef00000000,1), (0x600320,2), (0x441018280b4c0a0256002011c83901800090e801504d6a4e6a14d49d00000400000000000000000,3), (0xf6ec83d7d8982802f640070c00032003c000000000080011a03826000015003a001c00000c0aa418,4), (0xac5099ab1a689f993f8dbb963049181ec1021e39053092a6414da7c3a401c000e8a207ea8f105815,5), (0x380a0887200040099c009b40000188c81e0f5baf396e2b3f9e24815a2274611af89b28cab77d5866,6), (0x1e920c0aa5871da816a6905bb9a000d4275a31f6ab1537418e51000ed816017a034005a7135209d6,7), (0xe040d87b8ace293c78374b27cb3173738aa3b1fe7a3c562d35066aa334a704731756028bf7b21ba2,8), (0x872a0e1400f02b71e42c02bc901003002400050000015,9), (0x9000000000000000000000000000000000000000000000000000000000000000000000,10), (0x2824e506a5c580b78020581200012003ba20000000000,11), (0x706fc318a4984768fa782cb5da88beb107c6979aaaf3ad18047e81700000000000000004c00a8000,13), (0x9578298376b72a6ae11ca922da10578dd1633029302366a57db316d1109ded45062fcf8841864985,14), (0xc8eb6b39d103dcb8c949f4748824231329de1e44d9f01a93756d7402801e06c00074000006000000,15), (0x622105c5104c892035c481c56ab8c1c39b7ec21125bc5603d9165ba891ef5377f216010536d3b6c,16), (0x20330011fe117771e860ac42a5160049cf688a9b027285740c6e8808808d0180c9006701fd0a0162,17), (0xba000700010032004de0058f2a8c0038083628dd0b551b30e6a70af9cd325b1535f899c0e4b6be6b,18), (0xf28024a3995c80b0015405c0b70006009dc39000c801b04ac0060037818c01480186c1063a903280,19), (0x1600034007400048e0681e05801c5853644a7e08eea0ad7d1c539476222b9d59e9f5617d7b96a0,20), (0x6400001c0d001601c002001410b809a41d0518000403000a0c8000018005ccd74b8200000018003,21), (0x4b00021fc0003c00022700940a020c07900e101b01880,22), (0x70000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x340e0086503a0df00000000000000000000000000000000000000002e0000c0068000000000000,24), (0xa769084967000000000000000001000000ccf40000133,25), (0x1c000000000000000000000000000000000000000000000000000000000000000000,26), (0x7ae096a1b1131ed58f88714649d6c640363bda740640000000000000000000000000000000000000,27), (0xeaa1537977d552ae6e5207361054a1026a0074011471b7ab28003207bbc905580382454caba6206a,28), (0x29fcd395b16779b0703b55967f52936523af614d98640ae6bcbeb7cac3025308d89c96f41471d331,29), (0xe4e38c6ac7525d9d49c8e65aa6a53a619c652693b049bc8d2ae06cf93355ac76b50958b346898e7a,30), (0x17ae10a696d05ea14c63f1b7ed1c04856acd183cb841628520001be7a3034931caddb38ad6de5214,31), (0x27a7a83a9d240653204209cb6fad053041827a17000c1400b683cc2539b2348211ae,32)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v219 : ℕ := Short.expand stream stride rawCell2102
def rawCell2103 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2102)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1883 : ℕ := Short.expand stream stride rawCell2103
def rawCell2104 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1c0000000000000000000000000000000000000000000000,25), (0x8800000000000000000000000000000000000000000000000000000000000000000000,32)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v220 : ℕ := Short.expand stream stride rawCell2104
def rawCell2105 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1884 : ℕ := Short.expand stream stride rawCell2105
def rawCell2106 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 252)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1885 : ℕ := Short.expand stream stride rawCell2106
def rawCell2107 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6004a01c05580301a030681a2039118000adce7704c3bc5b7c4ef3d780003400000000000000000,3), (0xa569994341881608bb2e04ee0002e00340000000001e007760303a0000150006006000001a087817,4), (0x2962b099ef1adb653fa926642739da115025955eaa05065899000007940fc8008ca8de81b5b06712,5), (0x2a3405696002000800002e800002b698083509a973399415d92e76e45bbc5d13bd0853f6a5a36e54,6), (0xea092b9df282b34ae699d2f17d5c004fa0aaa4a609e8f2eee302400abc11016a00e4116b4a85e1e4,7), (0x64002ce63c2a618ddc82ef59bd6b7b4983c5bdc74ce778ef7ec6d4f6f8f67032d05cd2b29daa1b74,8), (0x5622005000a03b6c0802001740000d0020003a600001a,9), (0x5800000000000000000000000000000000000000000000000000000000000000000000,10), (0x1c6dc53c5bd8a3c720000000000004c000000000000,11), (0xd5e5460dcb1230b7b4423bd45ee8f554632598150a91ca7410164180000000000000000000000000,13), (0xd5288e025b6d2278cab3977b96d8fc8a470109cb4a29941b12512fc9beb9c779bf669c74c60cdec6,14), (0x43cdb1792db765cf0a6d4bf0bd952d4ae96abba7d0de3a9a4b664a0880050740004c000008000000,15), (0x642d02b6202749b02b6a01c1dfb15d65189302a8cdc70442171004685ae2767c81c585dc33117a1,16), (0x60238d819c4d3bb7dc207c7cfca8aea91ea8ba0880ec669ab8741a6c82c49ac1450194517dd98164,17), (0x35800a001d002c00272005520acc00001978bc51cd551e4fc759155c9317304c59948328e2288560,18), (0x2980e8be09e6805381460580d2800f009db0c0003001104b600701d782d202880a572b01ee801dc0,19), (0x26005c000684018040d800a45cd35756858cc0145e63f58f714b1df1b071dcc56eebd47a0,20), (0x440800260e800204000880017a440ab405040600301e003406000005c0eab84142f800000070000,21), (0x6f000c002000300000c604d40580a805ac03e40d01a40,22), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xf0140f01e0281603880000000000000000000000000000000000000002e000320078000000000000,24), (0x6f2243bdf5000000000000000002c00000580c0000301,25), (0xc78872487a59456e4c4f0280004b60000000801271e687b000070007800000000001600000000000,28), (0x260506d3165b4cf0004bab81815e90ef51596c7bed2121ddacaaaf207788303b,29), (0x400000000000000000000000000000,31), (0x554004c0000000002aa03fa00000000000000000000000000a00a018000000470000000000,32)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v221 : ℕ := Short.expand stream stride rawCell2107
def rawCell2108 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2107)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1886 : ℕ := Short.expand stream stride rawCell2108
def rawCell2109 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 145)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1887 : ℕ := Short.expand stream stride rawCell2109
def rawCell2110 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2109)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1888 : ℕ := Short.expand stream stride rawCell2110
def rawCell2111 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2110)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1889 : ℕ := Short.expand stream stride rawCell2111
def rawCell2112 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 147)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1890 : ℕ := Short.expand stream stride rawCell2112
def rawCell2113 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2112)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1891 : ℕ := Short.expand stream stride rawCell2113
def rawCell2114 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2113)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1892 : ℕ := Short.expand stream stride rawCell2114
def rawCell2115 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 149)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1893 : ℕ := Short.expand stream stride rawCell2115
def rawCell2116 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 2115)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1894 : ℕ := Short.expand stream stride rawCell2116
def rawCell2117 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath15 (← fetch 2116)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1895 : ℕ := Short.expand stream stride rawCell2117
def rawCell2118 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x600020001d0000000000000000000000000000000000000000000000000000000000000000000000,32), (0x26003c00,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v222 : ℕ := Short.expand stream stride rawCell2118
def rawCell2119 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 740)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1896 : ℕ := Short.expand stream stride rawCell2119
def rawCell2120 : ℕ := by
  run_tac
    let w := short (thin 10 0x1ad8a1c14a0e9414324f7acdc99ad3f135a15282a5fd068c7200cd0401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1897 : ℕ := Short.expand stream stride rawCell2120
def rawCell2121 : ℕ := by
  run_tac
    let w := short (thin 10 0x628a1a4c20e9694332aa84cd71ad3f435a7d96aa879068dbe0097f401)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1898 : ℕ := Short.expand stream stride rawCell2121
def rawCell2122 : ℕ := by
  run_tac
    let w := short (thin 10 0x135251ba14ae4749729eb2cdcfe5d09e15a1572aa39656a2b2508dc141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1899 : ℕ := Short.expand stream stride rawCell2122
def rawCell2123 : ℕ := by
  run_tac
    let w := short (thin 10 0x1d0a51b0514e13c2b22ae54dbf50d030eba064d6a09dae9e750082cea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1900 : ℕ := Short.expand stream stride rawCell2123
def rawCell2124 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1326)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1901 : ℕ := Short.expand stream stride rawCell2124
def rawCell2125 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1328)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1902 : ℕ := Short.expand stream stride rawCell2125
def rawCell2126 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath18 (← fetch 1352)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1903 : ℕ := Short.expand stream stride rawCell2126
def rawCell2127 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x77c63ec0cc54c3461cce16ef659651b5e93b8a1e33ea31d6aa5b6eb45ad1197cf8990baa000000,1), (0x1300300,2), (0x340330360a2c18039c9008168020930000e367951cf2a07c340d475040001000000000000000000,3), (0x8339a83f5258000ba03a05fc0003200580000000000e006260102c0000080032000400003400140c,4), (0xa8bc584c1edd69ef0e281bc44f14de799b7b12024e6784d3006fa791c41c98001e3e5e3d1d202dd3,5), (0x603602ba0007000736c0c7000001f250381867af8ee2e248be2538843e6428d39ba9f94d26fab2de,6), (0x4dcabb16f764439ccef0f7b7e8dc004db585864f109d8b368a08c009c80805b005000d888d184826,7), (0xcc800abc5663c10c8a1a33e332e60a9bd98af29467ad902f86228e2aa125c3b72e23def3e8484bb4,8), (0x1e8e0e00005828256e2f055a6638190004001ba000016,9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,10), (0x102ec6c60780151236e0b0300000a0058bb0000000000,11), (0x6efab13347610948717ed0c558abd70b6850770ae592eabc199cc1200000000000000006400c0000,13), (0x98030813c0f0452d3c7d4f3ec5f4a9bc243104083f5c6f0f7721c5260b584e1972c18e911341e45,14), (0xd22b8488920f368daa46d260f6e935d18a5e25d6704e497712258201000e0440002c00002a000000,15), (0x1d570681901817d017d900b04199b7d169c2293d98c7a2ba147a5e7569e5db989d383b25f3c3bc1,16), (0x20f483f0172ce33b691621ade02fcb6e0322138cb9e75a946e7a447e82c1b381728004bf65d081d9,17), (0xe94004800b002c001460021ad734007b75e38c80c02e35ce5811bbdc97036056e3c576cf9f460cac,18), (0x81800e5709de012c80e902007f00060074922400b001301c4004400d020e06e80959a10498e07a80,19), (0x53e10002c004c00050c0b8380b0008c8d4b357523e5ddd653af69141ea7050a771a5c987b736ea80,20), (0x381b00160d8003008001000194180894080346004408002e0c000005c06bd53559c600000010002,21), (0x31400d43a0002000026b06100b83540406035c1703760,22), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x483403832ee80c008800000000000000000000000000000000000000030000040060000000000000,24), (0x90ce108ebd000000000000000001e00000ac48000010a,25), (0xb31278d23b2fad165d14272ea09b0fa02b75e0330400000000000000000000000000000000000000,27), (0x7ee7521a1a4f633eb2b90680001f6000c00e800f304dc064000440000000023c00019c3b8c3f52f9,28), (0x65d6438176225118b8d935c8e74d063b8e85616b07b6461b0d596630d50bbdce,29), (0xdbafd1675ea49e620fda709c0285b14228a309615eb1b1f35b300000000000000000000000000000,31), (0x7812004ea594ee006ef901de0824f31e1ac06ddc7aa7919ec0f78e068e48e9c39c507451690,32), (0x4c75d8304b000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v223 : ℕ := Short.expand stream stride rawCell2127
def rawCell2128 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2127)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1904 : ℕ := Short.expand stream stride rawCell2128
def rawCell2129 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x100000000000780000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v224 : ℕ := Short.expand stream stride rawCell2129
def rawCell2130 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1905 : ℕ := Short.expand stream stride rawCell2130
def rawCell2131 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 249)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1906 : ℕ := Short.expand stream stride rawCell2131
def rawCell2132 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x4ec435a00c70d4b2cf71d0dc38a962be33a99513e2515810ddc5a166486c2e1e000000000000000,1), (0x80,2), (0x12101e02d4100063401401e810b7800030a1dbd835e212097a139c00002000000000000000000,3), (0x56a2cca47e783c01e5f401b80003c003400000000014001420780000000a00020038000006045800,4), (0x9467b1c252b9758adba957b61714da8e93ca2608f3c874302635479a301eb8014aab989448006ae8,5), (0x6164092d4002400c80004f400003caa0132996edcac29565fc7423ebba48e2880d85b70542094a69,6), (0xa4fb7c90e51c617ef75e09211b78000eb544b778166126eafde840020417047208480c95c990377c,7), (0x8cc0dea234abfa22f6d409b0c2db40dd1a00e0777be6fb8bd6e75a1f585e029130428c94429d94f9,8), (0x40640f4000683a1d4c8b0353e940160016004e4000003,9), (0xb800000000000000000000000000000000000000000000000000000000000000000000,10), (0xd035c95d24b61d29cee0603000006005a5a0000000000,11), (0x220f632d70a6d51805c028c9d80815eb126cfa52646417600e5240200000000000000006000a0000,13), (0xca29f0187d54fca54db002954562cd11ec3b9f111c1917a995374f90253c04d7f1708debc21d658,14), (0xa856cba422cf3ad730734b52dcf9bd2f51a3e54452178bf64fd7ac0300010400003c00001e000000,15), (0x247021ae05af6e011e082cc8a363bb82fcfb1542cac0c75aad57c7fb538275a2284a65b92d78d0,16), (0xb50c366acb0a339b198b2d8d7c816b210db2bf0c2895d3e1ba0450e103dbbb416a032257210b8240,17), (0x46c18b818603f20b8a2026fb90180d86e78c82c07c416a6b077910f941f966282af362a1cba1e962,18), (0xb6c18a4ed90ac10c02a80741a480060328a9b4003000802e20030182816b014e080cbc04f0d05260,19), (0x1128607b400180b037c010280182509f5297ae4c5ca3c1e864b02e40293a81060312e420994384e0,20), (0x55c1204600203d70201c98065c49609d014038802f41107b202038037818d699ae7a000601ec01d6,21), (0x89000d0a2006180054e50798090195009602681304480,22), (0x58000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x8070184001c06c400000000000000000000000000000000000000006000260048000000000000,24), (0xa937d4179d0000000000000000026000017a580000298,25), (0xf5832d4343263dab1b30e28c83adac802e67b4e904c0000000000000000000000000000000000000,27), (0x3e402b93c6254000001904000018e003400d0007cf702ea8000640028000023000038a91575c40d4,28), (0x316b158e63382b5aec79b3b194b58dc079d067e5cda621fa4f0e7be800000275,29), (0xd612ef2a256eee50c35ec280000001826e57ef97c332000000000000000000000000000000000000,31), (0xf140000a20000000441302a80919e60c04eea116b01e5a94c0c8280854598ca1d6c2b045c0c,32), (0xc1c006b39b800000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v225 : ℕ := Short.expand stream stride rawCell2132
def rawCell2133 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2132)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1907 : ℕ := Short.expand stream stride rawCell2133
def rawCell2134 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xa00034000000000000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v226 : ℕ := Short.expand stream stride rawCell2134
def rawCell2135 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1908 : ℕ := Short.expand stream stride rawCell2135
def rawCell2136 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 241)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1909 : ℕ := Short.expand stream stride rawCell2136
def rawCell2137 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x7415101e01c013079540201cf019a100008b3c20320f4bc414264803c0007400000000000000000,3), (0xe03ddf6a7c983204d3d306f00001400300000000003a001f20381000000e0008002c00003407740d,4), (0x73779f68f034acc0e0793451cd8021e7ab8855ad8bd470233bd75a5a8c09300088ac00b18c8075c5,5), (0xb6ca003aa004800e00004340000253e8175a5f6e24b96ec6e06335bd86b0bc94d7e189d1056c34b8,6), (0x81fbd3d500d48ec150f60acf22d400ca5ced6958c3e10928ee02000a7818035c07dc098da87a4696,7), (0x93010cd70f4678019d06a1de38d5066a31e973679f40ac864b8649686e6899ae49570b716c76dcf4,8), (0x98c0003400d02ea9f7c30023400017000800266000012,9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,10), (0x1145fc60c5d61e7000000000000034000000000000,11), (0x6f57e65c61b174e0e49cf043c10d2643c05e452eeb4fcad4099281d0000000000000000000000000,13), (0xa1e44803b5be9aa2d4cf8721200d5d1e1de19fd60828bf17c5cef717c5e411f948bab56f48645253,14), (0x1daab9d5db21506d0010079bbae8fda686b02aa32728b5829762a80a000c02c0002c00001e000000,15), (0x20f202a2102cf62002598343b28948b43c1314683f711da34c655bbb8647b48211273a3f2584f8a,16), (0x75e296b8aa70160d09d8444aa85c14db74465722ebd31c6092189c130247d181ea02475db1e483a3,17), (0x9e80020013000200600000f4d0a000000f8653b4841d9f548be3ccef7aeaf2b4b290fe7c55ed1060,18), (0xd2807eda1a11c00001f40700c6000702991394005001a0292001405702d902b60c243e0664b04b40,19), (0x340068000344050220a0013d02d07dd26652caf26be30e17664a4e2f2e6ce757c34d3c9e0,20), (0x3c0200280f001603c0048016f6a8060c19017800080b003c088000010044ea47c02e00000098000,21), (0x8140084ba00030000006050409834b05fa05d41107a40,22), (0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x783a0b8199d00a06f80000000000000000000000000000000000000002000030003c000000000000,24), (0xc564427001000000000000000000000000e73c000039d,25), (0xc000000000000000000000000000000000000000000000000000000000000000000,26), (0x6ba56577b311d1317a2d0761b07b5b055200a00c9be2654b1e06b002989a02800182400000000000,28), (0x58c8a1ad597219006629bebb01a06b32033a1acf7f6a1722535c363bcc6f6de40da630c63b737226,29), (0x6473ce50a3b68d8a54de6615656b5471cc7b69b12edf0c4f5666ca2aba894e612b5edc2aa7e8ce34,30), (0x4014417b93d3f8c48551cca4a637ad,31), (0xcf8000640000000013b304f400000000000000000000000000d02a0e80000018c0000000000,32), (0x2e8009080007e6dea00000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v227 : ℕ := Short.expand stream stride rawCell2137
def rawCell2138 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2137)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1910 : ℕ := Short.expand stream stride rawCell2138
def rawCell2139 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x600001c000000000000000000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v228 : ℕ := Short.expand stream stride rawCell2139
def rawCell2140 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath3 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1911 : ℕ := Short.expand stream stride rawCell2140
def rawCell2141 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x35ee6a200a848d05cec34c0aef888b209c84abe7c8170259c23ca8e17a765a60bcdc9f080000000,1), (0x1b00200,2), (0x9283601f40d0132f0700068383280006334a4dc32cd83b15041ae80002400000000000000000,3), (0xf51c9372c79036088d1e025800006002000000000014000a00802400001c002a003800000603bc12,4), (0xcdf89f0517f6a25d5623aa25e023148de3508e52320712287c3df658081b00011e352e9824a03437,5), (0xcbc01db8005400ea0003d800003cfa01c95364613b227029619aeb9bd3e01aadcbbd50f841e1673,6), (0xf2c78988776bab72403813dc4e98009f7bdcc3c079b79cbdba21c003f01500a0082015707bb84da4,7), (0x3c80e95b7321af5ab8af30828cfb5b06199546528a5a7e5f3aca76e182e711e8912ed74c280c2ced,8), (0xabe40a9c00e000e36682030f668817002c007a4000015,9), (0x3800000000000000000000000000000000000000000000000000000000000000000000,10), (0x583c72321d5b10ce8c602806000360031660000000000,11), (0xa605b8d55666b4ea92a6e208576af834f020226a91ef25f40b2641c00000000000000005c0038000,13), (0x5d45db007087619a3c08517843c9ea595fea08582ea9ee61b46ba762ec3456e91d06b922c1ab25e7,14), (0xcd9f5af471bb587196329db930c8ac0b8beb6f88d57bef3ae79f220980000240007000001a000000,15), (0x56b105c070462ba0021802b1a8fc333a5715f01e9e5e44cbb0b525ea6ca1996810936b82bd88e05,16), (0x59305d8d862013da1f736129e6c854be3c8b258fb46a00c986f5ed3a02e252402882c9bf29688156,17), (0x60400280020032006a400575722c00883d0ce4f135c803ee891757d6fb6e0960489083f05532818c,18), (0xbc0161465c4c0179002d000098800203e9ec6800b000a04ce003c07a803803a0067257042cc024a0,19), (0x2e000000014000684000200a0000cdc0876d254bc94ce36f24cfe6d8440b3544e373c1cb10d1e0,20), (0x481b002c06801706c006001307680ba4070256003c1700120280000541e9215e61ce0000003000e,21), (0xc0c00939800006000183040209834e020a04400b06de0,22), (0x50000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x381204812068060764000000000000000000000000000000000000000280002e0018000000000000,24), (0x1aa8de366d000000000000000000a0000016c8000031c,25), (0x28000000000000000000000000000000000000000000000000000000000000000000,26), (0xb31278d23b2fad165d14272ea09b0fa02b75e0330400000000000000000000000000000000000000,27), (0x6dc611d5b72b7b82f8a00759c025dc05bc07981c0669218247002409d064043c0501dc3b8c3f52f9,28), (0x82877542ebd192c0202d1df73c3ca4d56a89966524d61361f06ac9800a1dc463eb08038e0f29a5ea,29), (0x49575abf6a092927a2874cae1b908fd368d09045df26c958814f371469fef2d9d0e435ddec72d8af,30), (0xe522ba80d81862716ed8518103803d969bce5e645806838e0882e389eb624ea9f62e55f7b7489c2,31), (0x60c0006801ad2b30707506b60d03745127d07b63201ef948001322090e48e9f4ac507456627,32), (0x11000607001200000a497d303800000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v229 : ℕ := Short.expand stream stride rawCell2141
def rawCell2142 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2141)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1912 : ℕ := Short.expand stream stride rawCell2142
def rawCell2143 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2400b0000000000000000000000000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v230 : ℕ := Short.expand stream stride rawCell2143
def rawCell2144 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1913 : ℕ := Short.expand stream stride rawCell2144
def rawCell2145 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 238)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1914 : ℕ := Short.expand stream stride rawCell2145
def rawCell2146 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x640818380408150065d054033811ba8000f653364004bbd222c6633f00002800000000000000000,3), (0x55c8e4b0b0a0320bdcd400d40000e004c0000000002e000840d0320000140020003000003c0a3c0b,4), (0xd8b0d5a7d2a3db07ab0c44ede5038623664dd02de1d886a733a214bdb81d300167a66008b7400c97,5), (0x3ab0033480044003800010800002cc3830394f173a32d9e4fb78146860f7b863e0e165d187b62903,6), (0xbca1994233564eb54f230427c514006bb8da501b7b6e164a87070005cc0f047803d413e063d73849,7), (0x90814d32c945dd48be2fc6d5698c2733f0878874e199e72977cb60c5fa4713fdcaf32db6cca0bd1c,8), (0xca5400580048378c2103000910000000160016600000e,9), (0x1000000000000000000000000000000000000000000000000000000000000000000000,10), (0x2de290f441400000000000000000048000000000000,11), (0x9abbe5a001a25cb037db5012347039656768a35805c25264162a0020000000000000000000000000,13), (0xb760db026aabfbcf53254f1c7a77813c9a01ca0a8f504167b633e522f6818ccae15c82b2ec783c00,14), (0x8a6f30c765ced40e3c72aa09552f1c1e5dc90f39c4e392bb065a0800800500c00054000002000000,15), (0x417401268022bb581d2600364f8c01ef261add4897809e2254decfaf51b0ea509d42b9120e6a38e,16), (0x185b45990fde861c67bc1b67a7bad91a71c15695224a88ac4f04f4ac01a6bb00b5825ed3c96081a1,17), (0x2780050002000c004a200194a708000001e146e17c26ce32f888698a8f58938697184bc055341f00,18), (0xe801722c255901e301e201c125001d0372b10000a801701ba003406b83af06e601d22d026f002820,19), (0x2e002c0001b0010060b001e90a617c4059d2769b9b269345d3c436ada2b5fa67facff2640,20), (0x180800340a001306c006001c42b80b3c1a0790007818000c0b000004c16d55eb4cb600000018000,21), (0xf4800f5720002c00033506e6058087019e01b41703ae0,22), (0xa0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xb822090135503806580000000000000000000000000000000000000003200012005c000000000000,24), (0xf5e50c07c900000000000000000260000138200000346,25), (0x2a000000000000000000000000000000000000000000000000000000000000000000,26), (0xbf200d2a200c0fe2c11c0133105ef1052002701d30a456becc06ec0d55dd05000d03400000000000,28), (0xbe9c4d5c8a97179050be0829344d289fb75e202e053376afba7eec8141a7956af4226fea36992877,29), (0x5b5452a05a7f6b646eac5d88f277a8926a97f7cd144d9b53af5c447dc91082b2178de51128c6d1a8,30), (0x6808e3b0b4e98ab84c8d504245fb1e,31), (0x78c000180000000029be04de00000000000000000000000000282a090000000f90000000000,32), (0xba000e00039500000180005cafd700000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v231 : ℕ := Short.expand stream stride rawCell2146
def rawCell2147 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2146)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1915 : ℕ := Short.expand stream stride rawCell2147
def rawCell2148 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x680009000000000000000000000000000000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v232 : ℕ := Short.expand stream stride rawCell2148
def rawCell2149 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath0 (← fetch 722)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1916 : ℕ := Short.expand stream stride rawCell2149
def rawCell2150 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3ba56b4206727221e06659e5110000daea957c0d360050dc1720a1bef8a55e6f221fd625a000000,1), (0x1700260,2), (0x4400702c055819004b302006c826700000dbab77f446cb604a75847c80001c00000000000000000,3), (0x919438242e082408389c06560002e003000000000016002780b01600001c0012003400002a0c6400,4), (0xf070d0a41481d0f53477991a00375c45c62b2f3da3ca7525bd9dced5240928009139f8e5c4c054a1,5), (0xa85e0e92600500006740b9c00002ea5805e7cbcd022a7de6b7f5c4e0b6508efc89623716fd8ec889,6), (0x514c237781d13133015922ac775c0003f67023c3aeca066a49584005600d051c08080bada95096ef,7), (0xa781d3a58a6d6627977558e4918ccfa170a130f0cb1080d15d9f67c651d142eec1dfa6a0500458f2,8), (0x96fc0a8000a8237a94c4012384201900080018a00001d,9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,10), (0xe032422ee4ae8b4a07809816000260004a00000000000,11), (0x2a7dccef054229993eed0d3b5aa86a528ae87050651aa8041ac6c0b00000000000000003800c0000,13), (0x170f0302f85d73e58f85dc6cfaeedd7d2fd1d92d0148d33d90091537d387f5b12d131e9d8ac591f0,14), (0x34cb6098086dbd36bb9bbfa8c6621e16a7d5c726bf97bc11e0444206801a02800000000036000000,15), (0x10de0035a070c118033c839a2060ead3193170b07681121b4888e3489469bce5da15958196db82f,16), (0x4c538e46e239d5cd108b7e1ccaa905e4063b8f10b4c4360f184cfb5101c23a80c301d243a27880cd,17), (0xe5400080030026003060030f4b700098a8c6b85e1a587af838f3e7988262c3dea031f7de8c6c6af6,18), (0x1040f7dd50a0c0c4016503817f000903a6faf0003801505ac00141308347065e059e4201cf301520,19), (0xeb52a001a0038000226020080b0012d70d21365dd20768f55d89cfa3a16a569debc141552e2366e0,20), (0x2c0c00200000070400080015070e088c0c016a00080d002e010000024075eab8b412000000b800c,21), (0xec800c864000200000c502460201e4062a03bc0407100,22), (0xe8000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x1001000cb8060b7800000000000000000000000000000000000000030000260004000000000000,24), (0x20abbb37a9000000000000000002e00001abb4000032d,25), (0x36000000000000000000000000000000000000000000000000000000000000000000,26), (0xf5832d4343263dab1b30e28c83adac802e67b4e904c0000000000000000000000000000000000000,27), (0x1d531e058b8a4916d8660454d0140d04f201140de19c57d9eb06de0cee5804300e81ea91575c40d4,28), (0x1f64ee8dc4096ea079cf49bbc8f51193145d0da161adaa03d4d0c8d1a01308c7d95f7491d549d14f,29), (0xbf882170fd3636fe476bbbdc67631c0c3703619e3b6aa7a306bb4e988799c9153368c23b90bf23dc,30), (0x806572635c3f8652cf58a2eed9cbaff300df23929fa6537390201d24ac48c5457cd1de24e6ebb2cc,31), (0x2780002f1c570db0213b020a0db24d1b44a00a2226af9ad0007f8606d4598c9126c2b04242b,32), (0x400301d00320001760001e580005d34c7038f0000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v233 : ℕ := Short.expand stream stride rawCell2150
def rawCell2151 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2150)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1917 : ℕ := Short.expand stream stride rawCell2151
def rawCell2152 : ℕ := by
  run_tac
    let w := short (thin 10 0x90251a63cae4e1972a432ccb250d4b615a9c82aa67686a82ca097c201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1918 : ℕ := Short.expand stream stride rawCell2152
def rawCell2153 : ℕ := by
  run_tac
    let w := short (thin 10 0x148651ce414ea0b2b25f084cd85ad02335a3716aa77ed68ee9a0bb1b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1919 : ℕ := Short.expand stream stride rawCell2153
def rawCell2154 : ℕ := by
  run_tac
    let w := short (thin 10 0x138651cb614e33b43341654cda9ad1c135a0466aaeded68efda09dd341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1920 : ℕ := Short.expand stream stride rawCell2154
def rawCell2155 : ℕ := by
  run_tac
    let w := short (thin 28 0x24095098f29539a5e270ca952196494c8558c1051c2a0fa322b12d8536720ad19220796f28b388508ced0b50594d2f841adecd60da9ab9b0b4f38269208cd4cdc5a99b835b0406a66b2d51dbda29dfb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1921 : ℕ := Short.expand stream stride rawCell2155
def rawCell2156 : ℕ := by
  run_tac
    let w := short (thin 10 0x139a51d1914e96f2b338854dd39ad017b5a0316aa6e0d68101a09acb41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1922 : ℕ := Short.expand stream stride rawCell2156
def rawCell2157 : ℕ := by
  run_tac
    let w := short (thin 35 0x48128a17a5e263ca44e69769c32d9486568479554a64152248298c10a968a1831f40a6f0808e1509d1914996c2b1390544c910a4b79429c429867681a82ca597c20b6f668ee9cd61d99ad9e3b537706a805ed600c5a89c134e0466966e2d2cdc1ae020341)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1923 : ℕ := Short.expand stream stride rawCell2157
def rawCell2158 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x13ed2b6030019000000000000000000000000000000000000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v234 : ℕ := Short.expand stream stride rawCell2158
def rawCell2159 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 703)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1924 : ℕ := Short.expand stream stride rawCell2159
def rawCell2160 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 236)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1925 : ℕ := Short.expand stream stride rawCell2160
def rawCell2161 : ℕ := by
  run_tac
    let w := short (thin 10 0x129251bc6cae83797225054dd090d1be21a70342af8a869e510080eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1926 : ℕ := Short.expand stream stride rawCell2161
def rawCell2162 : ℕ := by
  run_tac
    let w := short (thin 10 0x11e251be24ae18c2b306f2cdc510d3bba1a37c42a0c5ae9f1500bca201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1927 : ℕ := Short.expand stream stride rawCell2162
def rawCell2163 : ℕ := by
  run_tac
    let w := short (thin 28 0x48d950791294faa5e23c4a94a49649c32d48a8a504b14f73f970f892b5e365d03d94777694af45288630ab41bcad12829b524861c510bba120f7774126f884dc0d09bb121b398426e8285018b52be2a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1928 : ℕ := Short.expand stream stride rawCell2163
def rawCell2164 : ℕ := by
  run_tac
    let w := short (thin 40 0x8859607912a8faa5c23c4b74a495447f29d3865936695d2442864545489a4a49371520c72b01bc534558ac8aa9420962bce7f2bdf125b3c6cb007b286eed2b5e8a5c0c614883795a250576a49033a3a0370e40ce28849d090b82e6a979e436023a88df101381a0b76240273080dd05058316a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1929 : ℕ := Short.expand stream stride rawCell2164
def rawCell2165 : ℕ := by
  run_tac
    let w := short (thin 10 0xfaa51b9fcae776972f452cc0cf5d177a1a2f242aec4868e6100ba0a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1930 : ℕ := Short.expand stream stride rawCell2165
def rawCell2166 : ℕ := by
  run_tac
    let w := short (thin 35 0x91b289d7a5e1e44a43ea9768f12d92925691fcb54e1954d9a5288a8aa86395815628a2aa508258a9b9fca97c4970f1b2c41ecaa3bb4a27a295831851a0de5589414ba9240e067ae01735dbcf213011d685de860bc908bbba0e37c416e0682dd890e1cc201)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1931 : ℕ := Short.expand stream stride rawCell2166
def rawCell2167 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x6c0ca00a001818056b905c14e0009b0000679c5ea28005fb498ebed500004000000000000000000,3), (0x119a80f175b8200e34f4059400032000800000000034006ec0a80a00000d002c0024000028022402,4), (0xd8911c8b6da92c31ca99c4aaae6d470ad14c3fbe32cd31650211c3d06415a0011b855927ab1057b5,5), (0x82fc06e5e00240000000a1000001c43017698317cc084efa63983afa12f18c233c6abd0e16562fa1,6), (0xcbd1087b0c0ab1b667a1189e14400ccb16c57155d28d3d7cd05c001f00902d00660117b68746c1e,7), (0x70009f611c2b90fd707351f82e15dc5f13c36a036c1641bd918ef48434512f5a3260219eb7eece36,8), (0xc82e001400c8149c5784002d700003001e0002e000007,9), (0xc800000000000000000000000000000000000000000000000000000000000000000000,10), (0x2fe4cf1bde8eb8f1800000000000070000000000000,11), (0xf359a48625431ca825bbec14c34d27da5186f5b6f45156f81a828080000000000000000000000000,13), (0x82a6e700e968da7edcfe14139e20f31026f79f397d9e8c58d8c4e2cf3e9606eab109a4e091370139,14), (0x816bd76685302437d7bb8d12f4c0614465798fd58d939e07374ab80f000d04c0001c000018000000,15), (0x39a605d6606b678022b8804e617cab128af24c03f818ceaf135d736f6cf63eab4cddcea8f3a7a06,16), (0x2c0b1c8efaa6274e17ae1175def0cedc3847b3328c77d5bd7e8a41e9031c46816303935c15c80175,17), (0xe60008000300180003c0037658b400002777a73eec9f48cb856b0160b6941996f9f7923b67794820,18), (0x5301e9be678b0022830704002e8001068d6040007000300bc00780be82c6039a03a7ac0108000040,19), (0x1000480006040382c0880050a67c6ea8a71e6bbd4e379023f4b60d6130e52166ce6cc0d60,20), (0x480f001c06801204c002000da6d801281b06a000040000100a80000141cb76c9e67200000088000,21), (0x71400668a000240001d405520583db06e80af41a07460,22), (0x28000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x800a0100d9281e066c0000000000000000000000000000000000000003800008004c000000000000,24), (0xa928e4df13000000000000000001e00000af640000384,25), (0x2a000000000000000000000000000000000000000000000000000000000000000000,26), (0xa040c8eb96f543c9ee810673101df103e005f00c996b9b92cc00ac0c55dd02c00d03000000000000,28), (0xbe9c4d5c8a97179047ba87792b7b9963fb245071e2c877e2af0d15e557acefb1b44c0bc9ab536bc8,29), (0x5b5452a05a7f6b646eac5d88f277a8926a97f7cd144d9b53af5c447dc91082b2178de51128c6d1a8,30), (0xe808e3b0b4e98ab84c8d504245fb1e,31), (0x9d000078000000001cd6024a00000000000000000000000000b0280b0000001630000000000,32), (0x7474d4da2e80000000005c0004ee0000c0001d200019800000eed2500000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v235 : ℕ := Short.expand stream stride rawCell2167
def rawCell2168 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1932 : ℕ := Short.expand stream stride rawCell2168
def rawCell2169 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xd0000000000048000000000000000000000000000000000000000000000000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v236 : ℕ := Short.expand stream stride rawCell2169
def rawCell2170 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 701)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1933 : ℕ := Short.expand stream stride rawCell2170
def rawCell2171 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 233)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1934 : ℕ := Short.expand stream stride rawCell2171
def rawCell2172 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x81820060b64100280106c08883660000078b056a2ba9774a2153bcb00002800000000000000000,3), (0x907344559a80060ef9e605e400002006800000000022000f602000000003003600040000080be009,4), (0x60cda11d3bf647ef5c040aaa64307abf465b3d5c05acf31b5b748f1b0003200195ccec2193d00aa9,5), (0x5b7207e9e002400a80009440000292b02cac86aec401828380a5e6485c0f8ec13096b12090cc9778,6), (0xe87bd785fd7a4d604e32dc62f95c00bdb0815f3c929e5ea54b00c00cf017007808b005e2ee349919,7), (0xde8114003e255304748f374be0e5dc452da702d2a86e2992b7e11790972716acb77386e2a4b05fb3,8), (0xd76a0044005834932999001cc000190018001b8000003,9), (0x5000000000000000000000000000000000000000000000000000000000000000000000,10), (0x4f5681703e4fd2ac00000000000054000000000000,11), (0xb5d13bf0e885b747b4eaa01911a0c676b1875687e406320129901b0000000000000000000000000,13), (0x6b6f1600ab04fc01a59add340db015254975a7538ced3211719eddbd02e7cbcdbc08d99cd3c28a9c,14), (0x137701db5ddc01127253124815e9dcbc5e879513af1d5cdb23393a05800203400070000004000000,15), (0x164c02c42030b7283dc3838fdc445f486c19d2d6e98c72aa4ef35b01d481321330c61a5220a3a89,16), (0x313867e34fd05a65acf3a73d30d10088d6e7bd5244d3d7a9b1c1a86302442ec0a4008146ea6c0000,17), (0xcc000f0009001a00552007689f3800003207bbab09d382ddef809a8cabc73a532018db84a0d431a0,18), (0x9f815756c843c0d1008801007d801e06b83628000001d05a2005802b03420402083c4a0487d07380,19), (0xa00540006720800c0880163316ac1d50c057a687a7144bc22eb3bfbc09ae12c77c803160,20), (0x40b003408001303c00c80034d240c740d017a001017001a0100000380d6822749a2000000f0000,21), (0x6d80005aa0001c00015305020d018506bc011819070a0,22), (0x78000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x602e0301bbd82407800000000000000000000000000000000000000000e000320060000000000000,24), (0x856738b05b000000000000000003200001262800002e3,25), (0x20000000000000000000000000000000000000000000000000000000000000000000,26), (0x7bdb3b3a7cf6a07e1ab04eca008ea00700a2c06ab066e4852048408c2bc01400402000000000000,28), (0x9a2a644ccfdac3601b2323db797b247ede86dcf021aca3492ddc9f162b3dd2b7d156c924a326d036,29), (0x91f7bb0683f20266612088c73738cdf61d3f1c41a93617b870a87aced98c3ed13d0f719bd22788c,30), (0xb80d5d4afee26e1c34c47c6260b8ae,31), (0x54800014000000001f71063c00000000000000000000000000c00c0580000037b0000000000,32), (0x3e000f7465b2e4c00000000000740004a60002400005100006e8000ec20e000000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v237 : ℕ := Short.expand stream stride rawCell2172
def rawCell2173 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2172)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1935 : ℕ := Short.expand stream stride rawCell2173
def rawCell2174 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x40003a00000000000000000000000000000000000000000000000000000000000000000000000,33)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v238 : ℕ := Short.expand stream stride rawCell2174
def rawCell2175 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 694)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1936 : ℕ := Short.expand stream stride rawCell2175
def rawCell2176 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 227)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1937 : ℕ := Short.expand stream stride rawCell2176
def rawCell2177 : ℕ := by
  run_tac
    let w := short (thin 10 0x116501985eae509d72a21acd1f85d3c141a7b282a5642ea2da0092b8a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1938 : ℕ := Short.expand stream stride rawCell2177
def rawCell2178 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x3c0830040270070006c02403682a678000a15c1833d74b4e048482ae00006800000000000000000,3), (0x2f292de1ea080804daae049c00030006c0000000003a005420901e0000120038001400002e039403,4), (0x4647715e2b91f9a0b1083f3729d04946df246ab8c732641ed7a214b80813580016f22c4aee502d73,5), (0x55aa01a80000400e00004c800000b658204e8b249450cdd4486db86ca3c1aa3346414ff440d72f3c,6), (0xd56391d93c7db9877a60af6ed3dc00c6d5ad39c74d16d6b8d500c0086c1e0184049c16895e5deeea,7), (0xe901e44bd7319f623961cac07a8a4c36013785506bd5a169e27dc94372727198d3759417b12711e8,8), (0xc4620070003034276c7e0022e000170012001ee000012,9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,10), (0x3a256b4651ea2a58a00000000000060000000000000,11), (0xd7712f544d1ac955d9754afa43ed179d4e60c77048e28b0813b080d0000000000000000000000000,13), (0x82da818203819ebb5ef445e5a4f56b85734452ae76e65c3206446e6a726fcd9002bad208352d8997,14), (0x2b3a4cc6dc0c1e40f8da5977d1f4234ebd62dc55f14d03f291f09602801200c00020000018000000,15), (0x6d62066f8034f6a810880136282433afcae79cdc51814ac8d1afd186a4562657ee32e44b95822ee,16), (0x29f6f52d30b5462c2b4a0ec07a09b6c1b07664a28f21199e2b17680a8237b701c0022b6e0deb0087,17), (0x14001001b002e00546003b6847800001ee61b05a58d471f8e0b1b006b43cb9afae66bd8cdbbee60,18), (0x6941acc21537000d01fb01813180160446ca08007001c06d600001e401ab04dc0a134f0137d01520,19), (0x2c00180004d20601e0c0015610374a0ce7b03ed8d39f296feeb93c4ec309e7a4ce92879e0,20), (0x640f000a03801300c00b00132ef80730120218006404001209000001419641e3446c00000008000,21), (0x7a00075ee0003a00000f05dc0e81ec049c0d881903b80,22), (0x38000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x680605026c90200678000000000000000000000000000000000000000180000e0028000000000000,24), (0x122f19e84f00000000000000000320000113d400002b4,25), (0x12000000000000000000000000000000000000000000000000000000000000000000,26), (0xd011d7752a44cc0484890731905f9900ba0b30099e95b568ae018a0124c805800a02600000000000,28), (0xd0cfa05f6ab25802ab53b58729bc7de06d2ea202539ed8106cd3daa520649106c2943f6eb9c2808,29), (0x92acb5faf412125f412e915e27a11eae93a1208abe4f82b502966e3857ddedb1b14c4bbbdae5355e,30), (0x781e61b96d41d72ec5eab6f6f91384,31), (0xc4c0004c000000003e2a042e00000000000000000000000000702e0b8000000580000000000,32), (0x7800a30000c0b91b1e7900000000000100002940001600011900017c800006e6c800000000000000,33), (0x110,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v239 : ℕ := Short.expand stream stride rawCell2178
def rawCell2179 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2178)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1939 : ℕ := Short.expand stream stride rawCell2179
def rawCell2180 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5800000000000000000000000000000000000000000000000000000000000000000000000000000,33), (0x48000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v240 : ℕ := Short.expand stream stride rawCell2180
def rawCell2181 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1940 : ℕ := Short.expand stream stride rawCell2181
def rawCell2182 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5e1bd55802eead4e2937fa370702da2eb6ac67478f9ca8000000000000000000000000000000000,1), (0x120,2), (0x44061012099819026150280080256d00002935827119bbe12d6b154d00000000000000000000000,3), (0xcf99a6660f881402b862046400026001c000000000280036c0b038000013000e003000003a01841c,4), (0x3ad4a4559006bdda220bb6d8da5afeba60489d4f1b7329ddfccab86bb815200154d679d72fb07334,5), (0xcd740f12c00740098000184000024a701f79ecc9a7992b4a84211845ac6b13f2cf748536d61f4319,6), (0xaa541224eeae699a8e03c218a16000bf5cf14d1a4949835adcb3000d580704b208341bd1712059d3,7), (0xa4008b0abb8f0c3cbb4eb96cde50d62447c7aeab2a593b4e74f413131e0eb0a74521482d35128cd,8), (0xc3d6056800c8015a533003ac6b8c1c002c004c4000007,9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,10), (0xf841b2d7181ec2040e03200012007b010000000000,11), (0x38900995654e134e6deda43a436ce5ddf43a032714faad9406704110000000000000000700018000,13), (0x891dcd805647536513132de4f0265384b4d3681edaa094c32ca5d099946f5c29dab55837aa0e1044,14), (0x970e44d72968c61ca96c9540a61f3c15e3d42eddd85363a11719560900010480004000000a000000,15), (0x71660213806881280d9b8326c5f38dc07d3d7ce4e7d829801987c6669cb28dcfa61cb719e1b51c5,16), (0xce2ab1d221c7aa984858c9692bc71cd99642c4e75c4f2757c446290200fe3b80f6832e7ace1a00a8,17), (0x4200348195072600476044817a9c195ec689fb723271db6512c99522039b948c0747b6acd987cd1e,18), (0xbe81b9c88ec180de82590080eb801301c0f7c000a000e0052004819f03b0003c0928d606a4702120,19), (0x10a0ed81a073a0481405013493fa034a5b92ce404a16063080f94a5d60acd8ed6da80a8080,20), (0x29c00014401038b0340b30187d3b002cc1206e808b00000d60f00e0cf81b914dc7d7200001a50240,21), (0x838009ca40056c00499a05f00480c401e607880404f00,22), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xd8100502b170240d0000000000000000000000000000000000000000010000060030000000000000,24), (0x533de61cce000000000000000001200000803c0000167,25), (0x10000000000000000000000000000000000000000000000000000000000000000000,26), (0x9c19e118458a66282aa6d6d43b20343038ac86cf02c0000000000000000000000000000000000000,27), (0xf01cc4b10272b40464f70396500725071804d406be00f3102900020c234e02d202039bf750449957,28), (0xc934326477ed60b010942287b705eded8d4af57934b61ab3080447c1d7419016dad10477a426f00e,29), (0x80afbd9a249b90137109804731b9c6ef91e9b8e28968b0bdd38162de74cc65d789aa7b88de913c46,30), (0xb9b426849764a58b22f9376a054ee085410df0d160249c71133807a6a76f7537065862be30381e47,31), (0x9f4000540000000076c204b20000000000000000000000000011d000931597bd30988619891,32), (0x18019880000d65a6144f00000000000180001de0000a0003d50000a40000dded4880000000000000,33), (0x38006920,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v241 : ℕ := Short.expand stream stride rawCell2182
def rawCell2183 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2182)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1941 : ℕ := Short.expand stream stride rawCell2183
def rawCell2184 : ℕ := by
  run_tac
    let w := short (thin 10 0x131e519c2a0e96c2b339054cd69ad1db35a3836aa704d68119a09b8b41)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1942 : ℕ := Short.expand stream stride rawCell2184
def rawCell2185 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x165001500000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v242 : ℕ := Short.expand stream stride rawCell2185
def rawCell2186 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 710)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1943 : ℕ := Short.expand stream stride rawCell2186
def rawCell2187 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 693)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1944 : ℕ := Short.expand stream stride rawCell2187
def rawCell2188 : ℕ := by
  run_tac
    let w := short (thin 10 0xf225184b14e7c4972f1b2cdb890d3a1a1a71f42aeee868df100b81a01)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1945 : ℕ := Short.expand stream stride rawCell2188
def rawCell2189 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x196af24409c95c7c75863fab9da9c1cdd7ca4395bb55d8000000000000000000000000000000000,1), (0x400340,2), (0x3819b000060c1107b3c03413d813dc0000d82b91ac10279cc4b3d5e8c0005c00000000000000000,3), (0x90f1a43752a81000ccd805440003c006000000000022007a40183a00001d0026003400001c056014,4), (0x60843170623178b868eb504b238501935be4d42a7423a5cef5cab868700fa8002d8afd68f4c03237,5), (0x6c2a053da001c00400000d000001ef002c61f31e1d940e14763780791104e444ae42cd4bc0922a7c,6), (0x32641b85cf089dd83292c43d318c0009eec9a41c36d783b95278800214190778093804cba0dc69b9,7), (0xd3c0d21192f595332f1ea732bbebd53434d1e58a8671699eec0997c5b6aa34aa621d9dd94d7688b9,8), (0xdf620e5c003817e16d860547696c160000005fc000002,9), (0x4800000000000000000000000000000000000000000000000000000000000000000000,10), (0x201fa169c181ae643460b0320002c004db30000000000,11), (0x37527d0b6b2129c2f298b3680a82bd28d0f49a4b98da6f0406ac01d00000000000000000c00a8000,13), (0x1d8e200845a50e2079581b5ef438aa0f611f68570aa8b67c8610ddd81ae85a2752c154814c2f039,14), (0x8a925869311136219e35ef31c9b9b4dd6a4a41b4aa0750d423ec280b801a0540000400000c000000,15), (0x1d0a00015072b668258181a2aea46c3da5a46c07043e440ec1628cb1ad1d013eb782819b55de627,16), (0xdbc329215aa8d5d94366d4426688c24d4d60360fc3d324e458ec5cdc03d16c00068367d4754c007c,17), (0xd5005f03c604cc0619c001cfd994080034b7ec5b8faccd671ee58a57c3cd52c4b97609e790a11415,18), (0x3b81a1958e6bc17e0301030015001a00b724ec006001903a4005c088011905820d9a580359806aa0,19), (0x7300de41203220e82a0e024523c1ddd2f9c5ab5c7af30f3b04938fc8dc664db01280233b00,20), (0x6a40b06580d005207402e00d1159e0d5c1603500f280b05200381c07b01a10e5e2e2a00001150360,21), (0x6680050e000116006d2a04ea0b8260017c0d240e00e00,22), (0x30000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xb8260881ac082e01e000000000000000000000000000000000000000034000180000000000000000,24), (0xddbaa8614e000000000000000002a000006a08000036f,25), (0xe01c0003b200380078018de5abd2400064003800000c00003c00000000000,28), (0x4704eb1f2d209093fc3f2cee696f078afc92f53ebd917d8b5e1132a05cb9a400,29), (0xe99cc0d753494228a3835953af51e9d7ac5094fb899d261212f00000000000000000000000000000,31), (0xa980002800000000100803000000000000000000000000000060e60d8000003350000000351,32), (0x1aa8000648b83d72f00000000000100001d20001400023b00002e00002f65d280000000000000,33), (0x191f0000480003089,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v243 : ℕ := Short.expand stream stride rawCell2189
def rawCell2190 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2189)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1946 : ℕ := Short.expand stream stride rawCell2190
def rawCell2191 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x5000001600000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v244 : ℕ := Short.expand stream stride rawCell2191
def rawCell2192 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 707)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1947 : ℕ := Short.expand stream stride rawCell2192
def rawCell2193 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 692)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1948 : ℕ := Short.expand stream stride rawCell2193
def rawCell2194 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x1b93e10803fb17461f3396bd4e45ee41620dcfb499d930000000000000000000000000000000000,1), (0x1100100,2), (0x1c07a0040c84080396403c17a82a1080008971286abd481cdc3af6b800001000000000000000000,3), (0xbe7b3a1600200a04ea6400aa00034006800000000020000ca0b01000000000060010000004014814,4), (0xe0a405cdc2be7adacab76d192cc2851bd0ba4f6d5f139947090000093012b001aa2627f44eb03485,5), (0xb16e07490007800a000011c000021e982e5cd162c3aa0d4fce08ad5db8ee853559e9e9f4b552d551,6), (0x9620453a151624400c479153cccc00f20a88ae12ba6f64c88184800b2c0f05c405240da15ca2326c,7), (0x34c0edddfd1345c2080667ab028a9c5396b53a6b0c1bd0905000a7058b2b0bd05da22b28e56b6851,8), (0x33ce036000a832ab9dcb01f000d006000600260000012,9), (0xb000000000000000000000000000000000000000000000000000000000000000000000,10), (0xb83dd6ced16ade043c40e80600036000d9e0000000000,11), (0x1f21c6a60f6a6abe90f0076fba126486c64d40216ec73ce01aeac1e0000000000000000280048000,13), (0xb856a28072402d5347890f2cfc35172e02d8d78e38c0406fd15f8e1c27d565b762b32f5ec1cc1b57,14), (0xdcd1e6deed2c8568b82b275556c3253ab9823153a6a2146b1cf7260280140180001c000012000000,15), (0x7727071be01a5698204e80f73ea149446b9fb7d2820088f22db5c132a01e6b434e687748e3dd72f,16), (0xf3659c707d543c9e68f03d6b115c42cdc06340c4af20ebf5ef876f3d827c8bc01c8105aec2588360,17), (0x2e00c580a703f40010208371de0c0bb5e6554defcbcb486c57cf93960365069a76032680789be799,18), (0xad407c5368b580f5021c0400ed001b00f5265800000140188004c1dd81b205100ba28e00ea8052a0,19), (0x33805400b0574078040982abbbb7c6bc5e9a23e254d8501951a428c52e073c069b846aa900,20), (0x8281c042c0f031501810a813dc73c08001502860df40806a60b81404bc1cc95ae30ca00001858380,21), (0xd44009d5a002f40055cb00f604008c0376015013024a0,22), (0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x501e0b0274c0080aa0000000000000000000000000000000000000000120003a0024000000000000,24), (0x809aaedbaf00000000000000000180000042780000378,25), (0x59a93c2b1d93d7836c8a13b6580d975035bab2190200000000000000000000000000000000000000,27), (0x1300400013a0064003800deef71a9c0002400d8000001e00038e99c717ab7c,28), (0x81565d83f2dd404dd25a8224ab4b8e75b97487f0fd5f5e6d9d7da244c5cf000,29), (0xbcbc0b9a5446e5b59394ad9a687237a451259e31d5dc5c05ebc80000000000000000000000000000,31), (0x5f40007800000000600c04020000000000000000000000000057520d4524f4ea962a2a2a898,32), (0x1008000dd0664ba0100000000000340005c80003c00001b000081800062cea900000000000000,33), (0x9b00360180000640001f77,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v245 : ℕ := Short.expand stream stride rawCell2194
def rawCell2195 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1949 : ℕ := Short.expand stream stride rawCell2195
def rawCell2196 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x50000a8000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v246 : ℕ := Short.expand stream stride rawCell2196
def rawCell2197 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath6 (← fetch 718)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1950 : ℕ := Short.expand stream stride rawCell2197
def rawCell2198 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2ea80a280a1562e50dd2612e0b1e1f0804a8d254a7af7cc0b893d0143c7a2d70000000000000000,1), (0x1000160,2), (0x6018102400a812018cb018080813ad80008927eadf68b23bb581f1ef40002000000000000000000,3), (0x56e0d4339e003c0af10d001c0001a005400000000032004520682200001e0034006000002201a014,4), (0x60122eb0ddc7bc05e40bcb1d4d6346165eec5f0e6e600b4a579052d21c0b68006f7945ca68800567,5), (0x7e640afba005400680009940000235a0383d5b9cc16ab02d83ce63b53c098e53335ce51f276ec99e,6), (0x6dcce091732304ef6e2dd6f82af800e522a2512b4992e88d7a9e4009e01b051808c80c9fadccae4c,7), (0x8481c2e246c66e832706235e9ed2e270930145c083aced28f59ac60a05aa20d8e6a055c6441e6a91,8), (0x730e086400300e13683b0359789018001e001b4000004,9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,10), (0x80d282683d049b70500881a00018002ea60000000000,11), (0x7e47da220a491c6a2b2e80bdcb0faf896a021ebce00fe5a8032a0140000000000000000000068000,13), (0xcb767a806025d4c157b2d54078ebd10835429b085170fa9345dba583dc66cd09b960254d556a8540,14), (0x3e72dc84e2880d8e5b9718e9f1359ee5e24aac54142770025ec260d000c04c00024000000000000,15), (0x1e3b0212a012f938208601716b8b15149d6e761abd273ba89a59d1e6bd57982c13e5edce2c81674,16), (0x9f535613334d5318323b0d2dcc123366f93f297a6eed5dcd80db867080a68a40a180f26ab22701a1,17), (0x5d003d038d053a0aa16054af540c0c0c0777f8fdc47b10bf4d2ba9ebfadb3ca99e4043eb724ccb26,18), (0x4b400727d0a1416b0332000009001b04d44d80007000501b600180d180c805a8025f6a04efd07600,19), (0x5854d024406d40802980100a0903c1b4fce8d6af2b7316ab6e49b97178d5d831bd3374a133b6f1a0,20), (0xebc17019806839c05806081eb623c0a4800012e04ec1e03ca0d80a07941e665ba395a002001a0181,21), (0xb4400816800688001662072c04831a04ea0f180205d40,22), (0xb0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0x401c0780ac60000dcc00000000000000000000000000000000000000026000220010000000000000,24), (0xf5cb0933a7000000000000000002800001452c0000184,25), (0x3871d2308a1c8e40d16cade866c04960334989be0580000000000000000000000000000000000000,27), (0x9912cca1e48e400000090600006d200740048000a88cea6c0001000a800007a4000017eee089328f,28), (0xb9b2534b42324ed4ad719f03a273dc3cd6561e0888254e44ee72bd4b6e7032f,29), (0x34c645a03ca5d38c446b7ab816bd0ed5159863084d96626a47300000000000000000000000000000,31), (0xc700005b40000000400e010a008c18803195a55206fa55b1a0d2b407222b2f4f91310c36526,32), (0xed00004d417e22f200000000000200005760001c00025a00017880003b3aca00000000000000,33), (0x16001014003c4b0000070000347a,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v247 : ℕ := Short.expand stream stride rawCell2198
def rawCell2199 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2198)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1951 : ℕ := Short.expand stream stride rawCell2199
def rawCell2200 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x2001b0000000000000000000000000,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v248 : ℕ := Short.expand stream stride rawCell2200
def rawCell2201 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath9 (← fetch 705)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1952 : ℕ := Short.expand stream stride rawCell2201
def rawCell2202 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath12 (← fetch 691)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1953 : ℕ := Short.expand stream stride rawCell2202
def rawCell2203 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x499dd1700512a52bd53362d6829d8f5b3255f819d32c98000000000000000000000000000000000,1), (0x13000e0,2), (0x7018601a0c10100100206c0f501c2d80009722bf5038da0dc33a6b6740001800000000000000000,3), (0xb19e20aa8d201008d33c037c00002003000000000008002ce07806000008003800140000080bb019,4), (0x4b31e9a78da6ac68dab4bcddac1eaf2349e11376723b94f8c8dc7a48f406280174d6110043b00766,5), (0x59e000920007000780005e40000203e832bf768f8584c2d4d0e48b084845c4439df9be16dd9ba879,6), (0xf364c7776ed92f5ba0953118d94400e2591e221910637440f98dc008bc1c002a005c1d4344c389ea,7), (0xa90113d73825ad688deb61156a4040a75d0ec168d030034007b5aaf6d84676a25581c838a081d848,8), (0x98ec04f400c0388c6ee5031bdb541b0010007aa00001d,9), (0x9000000000000000000000000000000000000000000000000000000000000000000000,10), (0x9007e843cc9ad1b4fa404018000260006f90000000000,11), (0xae4769f0a638d6826c6c125d432d6a9a4772193e6bb8c540184cc0300000000000000002400c0000,13), (0x8b3806026a584167750e98dea956ac5f7a88da8a7474bc8c49bbc57ec824102a113bd6e2fcbe9f90,14), (0xc30e104f2cc5381beb5b7a8e6242b8f682191db89c6a3f1026b6300c001a02000058000028000000,15), (0xd2702a2e0764c2838b5824eaf52c34bd29f859ac8814ac6f54bc6e6ccd46943a9af065812f1f63,16), (0x116b56ad27796f6c9460e2b0ca7495741912778bf35ac063167741bd809d0840e001508ad223017e,17), (0x9803002dd02a8003160e10abd1c14bc698e5ae30d81c9f25c99e35379f1918d89db8b06ab21cf3c,18), (0xd7814b70e3d240f080bc068104000a07b70504003000301a4000018081eb071a01267d0276506a40,19), (0x2d20abc0c06d20c8200f03a9b49d4bb9c738900b919e84444628b8c5e2829b9443c0989bc0,20), (0x3f01604bc0e823a0301248388af7402d816023005080904620b022076c194f77b96b8000011f0040,21), (0xb4400c58e0078a0071ab03780e808e048c01b41c06ec0,22), (0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000,23), (0xb8320d836d10120b600000000000000000000000000000000000000003c000020008000000000000,24), (0xf10bca77b700000000000000000360000036a00000231,25), (0x851f695e4eece12a70778eb9b62939b809c4258b0180000000000000000000000000000000000000,27), (0x130700003f80014007000c6c0b40c0000700030000072600027ab35459df95,28), (0x28d1ba64422a6672aed1865b625dbce02576b5bcd32134e03acf44c6c27f0800,29), (0xc98db3ad219a54283af7b1f0e54f8da4e404c0d3bc190465a1780000000000000000000000000000,31), (0x76800020000000001c0b03fc000000000000000000000000004e1e0a17c33d97b4dcb7ddd06,32), (0x17b80006f491688260000000000078000010000080000da00009d80002b975100000000000000,33), (0x6c800080004a000029b900000340002ae6,34)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v249 : ℕ := Short.expand stream stride rawCell2203
def rawCell2204 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := proposeShift gatePath21 (← fetch 2203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t1954 : ℕ := Short.expand stream stride rawCell2204
def wireM14R9S0 : ℕ × ℕ := by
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
    let x ← collect [771, 778, 781, 782, 783, 784, 722, 718, 710, 707, 705]
    let y ← collect [2036, 2043, 2046, 2047, 2048, 2049, 2064, 2181, 2186, 2192, 2201]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R9S0 : Bundle.Follows s 32768 wireM14R9S0.1 wireM14R9S0.2 :=
  Bundle.follow readyGate9 (by decide +kernel) (by decide +kernel)

def wireM14R6S0 : ℕ × ℕ := by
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
    let x ← collect [783, 805, 740, 760, 779, 797, 722, 718]
    let y ← collect [2044, 2050, 2068, 2085, 2086, 2087, 2130, 2197]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R6S0 : Bundle.Follows s 1024 wireM14R6S0.1 wireM14R6S0.2 :=
  Bundle.follow readyGate6 (by decide +kernel) (by decide +kernel)

def wireM14R24S0 : ℕ × ℕ := by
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
    let x ← collect [339, 302, 304, 600, 598, 695, 611, 321, 336, 338]
    let y ← collect [2051, 2052, 2053, 2054, 2055, 2058, 2059, 2060, 2061, 2062]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R24S0 : Bundle.Follows s 1099511627776 wireM14R24S0.1 wireM14R24S0.2 :=
  Bundle.follow readyGate24 (by decide +kernel) (by decide +kernel)

def wireM14R21S0 : ℕ × ℕ := by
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
    let x ← collect [256, 254, 2102, 252, 2107, 145, 147, 149, 2127, 249, 2132, 241]
    let y ← collect [2065, 2092, 2103, 2106, 2108, 2109, 2112, 2115, 2128, 2131, 2133, 2136]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R21S0 : Bundle.Follows s 34359738368 wireM14R21S0.1 wireM14R21S0.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM14R21S1 : ℕ × ℕ := by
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
    let x ← collect [2137, 2141, 238, 2146, 2150, 236, 2167, 233, 2172, 227, 2178, 2182]
    let y ← collect [2138, 2142, 2145, 2147, 2151, 2160, 2168, 2171, 2173, 2176, 2179, 2183]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R21S1 : Bundle.Follows s 34359738368 wireM14R21S1.1 wireM14R21S1.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM14R21S2 : ℕ × ℕ := by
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
    let x ← collect [2189, 2194, 2198, 2203]
    let y ← collect [2190, 2195, 2199, 2204]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R21S2 : Bundle.Follows s 34359738368 wireM14R21S2.1 wireM14R21S2.2 :=
  Bundle.follow readyGate21 (by decide +kernel) (by decide +kernel)

def wireM14R12S0 : ℕ × ℕ := by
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
    let x ← collect [718, 710, 707, 705, 703, 701, 694, 693, 692, 691]
    let y ← collect [2091, 2105, 2135, 2144, 2159, 2170, 2175, 2187, 2193, 2202]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R12S0 : Bundle.Follows s 1048576 wireM14R12S0.1 wireM14R12S0.2 :=
  Bundle.follow readyGate12 (by decide +kernel) (by decide +kernel)

def wireM14R3S0 : ℕ × ℕ := by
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
    let x ← collect [740, 722]
    let y ← collect [2095, 2140]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R3S0 : Bundle.Follows s 32 wireM14R3S0.1 wireM14R3S0.2 :=
  Bundle.follow readyGate3 (by decide +kernel) (by decide +kernel)

def wireM14R18S0 : ℕ × ℕ := by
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
    let x ← collect [2109, 2112, 2115, 1326, 1328, 1352]
    let y ← collect [2110, 2113, 2116, 2124, 2125, 2126]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R18S0 : Bundle.Follows s 1073741824 wireM14R18S0.1 wireM14R18S0.2 :=
  Bundle.follow readyGate18 (by decide +kernel) (by decide +kernel)

def wireM14R15S0 : ℕ × ℕ := by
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
    let x ← collect [2110, 2113, 2116]
    let y ← collect [2111, 2114, 2117]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R15S0 : Bundle.Follows s 33554432 wireM14R15S0.1 wireM14R15S0.2 :=
  Bundle.follow readyGate15 (by decide +kernel) (by decide +kernel)

def wireM14R0S0 : ℕ × ℕ := by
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
    let x ← collect [740, 722]
    let y ← collect [2119, 2149]
    let n := Lean.mkConst ``Nat
    let e := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0,0]) n n
      (Lean.mkRawNatLit x) (Lean.mkRawNatLit y)
    Lean.Elab.Tactic.closeMainGoal `wire e

theorem wiredM14R0S0 : Bundle.Follows s 1 wireM14R0S0.1 wireM14R0S0.2 :=
  Bundle.follow readyGate0 (by decide +kernel) (by decide +kernel)

lemma q1811 : Good s t1811 := shift hs t1811 1099511693345 0x120c0074e500030024d80057d7000e0024ce00583a001900249100585e00130036070031a5001a003db0003202001a003dfa0032040015003dc5003333001a003db20032ea0001003daa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1812 : Good s t1812 := shift hs t1812 1099511693376 0x153b0074e500030028210057d7000e0028c700583a00190024ce00585e00130038e80031a5001a004233003202001a003db0003204001500422a003333001a003dc50032ea0001003db20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1813 : Good s t1813 := shift hs t1813 1099511693344 0xe8c0074e500080015a60057d700050011330057fa001c00153b00583a000900120c00585e0012001fec00323f0015001e9a003192000a002892003290000f0024fb0031f40018002821003202000d0024d8003204001a00247f0032a9000700245e00321e00050020b200324800020028c700333300160024ce0032ea000d0024910033b6000d003d210016ab00180038e80012d8001700360700130d000f0042330017b80009003db00013d10013003dfa0017f60013003d200017f4001b00399c0013bb0013003984001826001400422a00235e0005003dc5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1814 : Good s t1814 := shift hs t1814 1099511693344 0x10df00587b00100015a60057d7000a0011330057fa001800153b00583a001700120c00585e000a0024bc00349f0007001fec00323f0012001deb0031ac001d0023350031a80003001e9a00319200120023020031cd0009001ebb0031ba00120024570031a6001800202c0031a5000d00237e0031db0019001fd30031f90002002892003290001e0024fb0031f4000f00282100320200160024d8003204001000247f0032a9000300245e00321e000d0020b200324800180028c700333300080024ce0032ea000d0024910033b6001d003d210016ab0006003ccd00127c000300394b0012fc00060038e80012d8001200360700130d0017003ceb001a5b00090039290015e2001b003941001a890002003db00013d10002003dfa0017f6000b003d200017f4000100399c0013bb0003003984001826000b00422a00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1815 : Good s t1815 := shift hs t1815 1099511694337 0x115e0074e500030025020057d7000e0020b200583a00190024c000585e00130039560031a5001a003994003202001a003d7c003204001500399c003333001a0039840032ea0001003d480033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1816 : Good s t1816 := shift hs t1816 1099511694368 0x11330074e500030024fb0057d7000e00245e00583a00190020b200585e00130038d30031a5001a003d4f003202001a0039940032040015003d20003333001a00399c0032ea00010039840033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1817 : Good s t1817 := shift hs t1817 1099511694336 0xea60074e500080015430057d7000500155e0057fa001c00113300583a000900115e00585e0012001bec00323f0015002334003192000a00284e003290000f0029080031f400180024fb003202000d002502003204001a0028990032a9000700247f00321e000500251a003248000200245e00333300160020b20032ea000d0024c00033b6000d003c810016ab00180038d30012d8001700395600130d000f003d4f0017b800090039940013d10013003d7c0017f60013003d380017f4001b0039b00013bb0013003daf0018260014003d2000235e000500399c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1818 : Good s t1818 := shift hs t1818 1099511694336 0x103500587b00100015430057d7000a00155e0057fa001800113300583a001700115e00585e000a0020ba00349f0007001bec00323f0012001e170031ac001d0023560031a800030023340031920012001e9a0031cd0009001ea20031ba00120024000031a600180024290031a5000d00202c0031db00190020570031f9000200284e003290001e0029080031f4000f0024fb003202001600250200320400100028990032a9000300247f00321e000d00251a003248001800245e00333300080020b20032ea000d0024c00033b6001d003c810016ab000600390400127c00030039320012fc00060038d30012d8001200395600130d00170038e8001a5b00090036070015e2001b0038ff001a8900020039940013d10002003d7c0017f6000b003d380017f400010039b00013bb0003003daf001826000b003d2000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1819 : Good s t1819 := shift hs t1819 1099511695360 0x155e0074e500030029080057d7000e00247f00583a001900251a00585e0013003cc20031a5001a003da4003202001a003db50032040015003d38003333001a0039b00032ea0001003daf0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1820 : Good s t1820 := shift hs t1820 1099511694336 0xea60074e5000200109e0057e4001c0015430057d7000400155e0057fa001b00113300583a001600115e00585e000d0020ba00349f0015001bec00323f000a001e170031ac000a00233400319200150024000031a6001800202c0031db00050020570031f9000200284e00329000130029080031f400090024fb003202001800250200320400110028990032a9001400247f00321e000200251a003248000c00245e00333300060020b20032ea000b0024c00033b6000b003c810016ab0007003cc20016fc00180038e8001a5b001b0036070015e200130038ff001a890014003da400139a0018003db50013970011003d4f0017b8000e0039940013d1000b003d7c0017f6000b003d380017f4001c0039b00013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1821 : Good s t1821 := Bundle.recover ready fiveMask_ok wiredM14R9S0 0 (by decide) t1821 q661 (by decide +kernel) (by decide +kernel)
lemma q1822 : Good s t1822 := shift hs t1822 1099511726081 0x15c00074e500030028a60057d7000e0024d800583a00190028a300585e00130039320031a5001a003dd7003202001a00420a0032040015003db0003333001a003dfa0032ea00010042210033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1823 : Good s t1823 := shift hs t1823 1099511726112 0x15a60074e500030028920057d7000e00282100583a00190024d800585e00130039040031a5001a004218003202001a003dd70032040015004233003333001a003db00032ea0001003dfa0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1824 : Good s t1824 := shift hs t1824 1099511726080 0x120a0074e500080019cd0057d700050015430057fa001c0015a600583a00090015c000585e001200208d00323f0015002356003192000a002c05003290000f00284e0031f40018002892003202000d0028a6003204001a0029080032a900070024fb00321e0005002502003248000200282100333300160024d80032ea000d0028a30033b6000d0041960016ab00180039040012d8001700393200130d000f0042180017b80009003dd70013d1001300420a0017f60013003d4f0017f4001b0039940013bb0013003d7c001826001400423300235e0005003db0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1825 : Good s t1825 := shift hs t1825 1099511726080 0x13dd00587b00100019cd0057d7000a0015430057fa00180015a600583a00170015c000585e000a00252a00349f000700208d00323f00120023190031ac001d00274a0031a8000300235600319200120023350031cd000900239a0031ba00120028020031a600180024000031a5000d0024570031db00190024c20031f90002002c05003290001e00284e0031f4000f00289200320200160028a600320400100029080032a900030024fb00321e000d002502003248001800282100333300080024d80032ea000d0028a30033b6001d0041960016ab0006003d0200127c0003003d290012fc00060039040012d8001200393200130d0017003ccd001a5b000900394b0015e2001b003cdf001a890002003dd70013d1000200420a0017f6000b003d4f0017f400010039940013bb0003003d7c001826000b00423300235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1826 : Good s t1826 := shift hs t1826 1099511727104 0x15430074e5000300284e0057d7000e0024fb00583a001900250200585e0013003cd10031a5001a003db9003202001a003d8b0032040015003d4f003333001a0039940032ea0001003d7c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1827 : Good s t1827 := shift hs t1827 1099511726080 0x120a0074e500020014b20057e4001c0019cd0057d700040015430057fa001b0015a600583a00160015c000585e000d00252a00349f001500208d00323f000a0023190031ac000a00235600319200150028020031a600180024570031db00050024c20031f90002002c05003290001300284e0031f4000900289200320200180028a600320400110029080032a900140024fb00321e0002002502003248000c00282100333300060024d80032ea000b0028a30033b6000b0041960016ab0007003cd10016fc0018003ccd001a5b001b00394b0015e20013003cdf001a890014003db900139a0018003d8b00139700110042180017b8000e003dd70013d1000b00420a0017f6000b003d4f0017f4001c0039940013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1828 : Good s t1828 := Bundle.recover ready fiveMask_ok wiredM14R9S0 5 (by decide) t1828 q668 (by decide +kernel) (by decide +kernel)
lemma q1829 : Good s t1829 := Bundle.recover ready fiveMask_ok wiredM14R6S0 0 (by decide) t1829 q673 (by decide +kernel) (by decide +kernel)
lemma q1830 : Good s t1830 := shift hs t1830 1099511758848 0x19cd0074e50003002c050057d7000e00289200583a00190028a600585e0013003ce40031a5001a00423e003202001a0042360032040015004218003333001a003dd70032ea000100420a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1831 : Good s t1831 := Bundle.recover ready fiveMask_ok wiredM14R9S0 10 (by decide) t1831 q671 (by decide +kernel) (by decide +kernel)
lemma q1832 : Good s t1832 := Bundle.recover ready fiveMask_ok wiredM14R9S0 15 (by decide) t1832 q672 (by decide +kernel) (by decide +kernel)
def cells31 : List ℕ := [rawCell1984, rawCell1985, rawCell1986, rawCell1987, rawCell1988, rawCell1989, rawCell1990, rawCell1991, rawCell1992, rawCell1993, rawCell1994, rawCell1995, rawCell1996, rawCell1997, rawCell1998, rawCell1999, rawCell2000, rawCell2001, rawCell2002, rawCell2003, rawCell2004, rawCell2005, rawCell2006, rawCell2007, rawCell2008, rawCell2009, rawCell2010, rawCell2011, rawCell2012, rawCell2013, rawCell2014, rawCell2015, rawCell2016, rawCell2017, rawCell2018, rawCell2019, rawCell2020, rawCell2021, rawCell2022, rawCell2023, rawCell2024, rawCell2025, rawCell2026, rawCell2027, rawCell2028, rawCell2029, rawCell2030, rawCell2031, rawCell2032, rawCell2033, rawCell2034, rawCell2035, rawCell2036, rawCell2037, rawCell2038, rawCell2039, rawCell2040, rawCell2041, rawCell2042, rawCell2043, rawCell2044, rawCell2045, rawCell2046, rawCell2047]
def group31 : Short.Bucket s stream stride := ⟨cells31,by decide +kernel,directPush (x:=rawCell1984) (by decide +kernel) q1770 (directPush (x:=rawCell1985) (by decide +kernel) q1771 (directPush (x:=rawCell1986) (by decide +kernel) q1772 (directPush (x:=rawCell1987) (by decide +kernel) q1773 (directPush (x:=rawCell1988) (by decide +kernel) q1774 (directPush (x:=rawCell1989) (by decide +kernel) q1775 (directPush (x:=rawCell1990) (by decide +kernel) q1776 (directPush (x:=rawCell1991) (by decide +kernel) q1777 (directPush (x:=rawCell1992) (by decide +kernel) q1778 (directPush (x:=rawCell1993) (by decide +kernel) q1779 (directPush (x:=rawCell1994) (by decide +kernel) q1780 (directPush (x:=rawCell1995) (by decide +kernel) q1781 (directPush (x:=rawCell1996) (by decide +kernel) q1782 (directPush (x:=rawCell1997) (by decide +kernel) q1783 (directPush (x:=rawCell1998) (by decide +kernel) q1784 (directPush (x:=rawCell1999) (by decide +kernel) q1785 (directPush (x:=rawCell2000) (by decide +kernel) q1786 (directPush (x:=rawCell2001) (by decide +kernel) q1787 (directPush (x:=rawCell2002) (by decide +kernel) q1788 (directPush (x:=rawCell2003) (by decide +kernel) q1789 (directPush (x:=rawCell2004) (by decide +kernel) q1790 (directPush (x:=rawCell2005) (by decide +kernel) p214 (directPush (x:=rawCell2006) (by decide +kernel) q1791 (directPush (x:=rawCell2007) (by decide +kernel) q1792 (directPush (x:=rawCell2008) (by decide +kernel) q1793 (directPush (x:=rawCell2009) (by decide +kernel) q1794 (directPush (x:=rawCell2010) (by decide +kernel) q1795 (directPush (x:=rawCell2011) (by decide +kernel) q1796 (directPush (x:=rawCell2012) (by decide +kernel) q1797 (directPush (x:=rawCell2013) (by decide +kernel) q1798 (directPush (x:=rawCell2014) (by decide +kernel) q1799 (directPush (x:=rawCell2015) (by decide +kernel) q1800 (directPush (x:=rawCell2016) (by decide +kernel) q1801 (directPush (x:=rawCell2017) (by decide +kernel) q1802 (directPush (x:=rawCell2018) (by decide +kernel) q1803 (directPush (x:=rawCell2019) (by decide +kernel) q1804 (directPush (x:=rawCell2020) (by decide +kernel) q1805 (directPush (x:=rawCell2021) (by decide +kernel) q1806 (directPush (x:=rawCell2022) (by decide +kernel) q1807 (directPush (x:=rawCell2023) (by decide +kernel) q1808 (directPush (x:=rawCell2024) (by decide +kernel) q1809 (directPush (x:=rawCell2025) (by decide +kernel) q1810 (directPush (x:=rawCell2026) (by decide +kernel) q1811 (directPush (x:=rawCell2027) (by decide +kernel) q1812 (directPush (x:=rawCell2028) (by decide +kernel) q1813 (directPush (x:=rawCell2029) (by decide +kernel) q1814 (directPush (x:=rawCell2030) (by decide +kernel) q1815 (directPush (x:=rawCell2031) (by decide +kernel) q1816 (directPush (x:=rawCell2032) (by decide +kernel) q1817 (directPush (x:=rawCell2033) (by decide +kernel) q1818 (directPush (x:=rawCell2034) (by decide +kernel) q1819 (directPush (x:=rawCell2035) (by decide +kernel) q1820 (directPush (x:=rawCell2036) (by decide +kernel) q1821 (directPush (x:=rawCell2037) (by decide +kernel) q1822 (directPush (x:=rawCell2038) (by decide +kernel) q1823 (directPush (x:=rawCell2039) (by decide +kernel) q1824 (directPush (x:=rawCell2040) (by decide +kernel) q1825 (directPush (x:=rawCell2041) (by decide +kernel) q1826 (directPush (x:=rawCell2042) (by decide +kernel) q1827 (directPush (x:=rawCell2043) (by decide +kernel) q1828 (directPush (x:=rawCell2044) (by decide +kernel) q1829 (directPush (x:=rawCell2045) (by decide +kernel) q1830 (directPush (x:=rawCell2046) (by decide +kernel) q1831 (directPush (x:=rawCell2047) (by decide +kernel) q1832 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1833 : Good s t1833 := Bundle.recover ready fiveMask_ok wiredM14R9S0 20 (by decide) t1833 q673 (by decide +kernel) (by decide +kernel)
lemma q1834 : Good s t1834 := Bundle.recover ready fiveMask_ok wiredM14R9S0 25 (by decide) t1834 q674 (by decide +kernel) (by decide +kernel)
lemma q1835 : Good s t1835 := Bundle.recover ready fiveMask_ok wiredM14R6S0 5 (by decide) t1835 q695 (by decide +kernel) (by decide +kernel)
lemma q1836 : Good s t1836 := Bundle.recover ready fiveMask_ok wiredM14R24S0 0 (by decide) t1836 q267 (by decide +kernel) (by decide +kernel)
lemma q1837 : Good s t1837 := Bundle.recover ready fiveMask_ok wiredM14R24S0 5 (by decide) t1837 q234 (by decide +kernel) (by decide +kernel)
lemma q1838 : Good s t1838 := Bundle.recover ready fiveMask_ok wiredM14R24S0 10 (by decide) t1838 q236 (by decide +kernel) (by decide +kernel)
lemma q1839 : Good s t1839 := Bundle.recover ready fiveMask_ok wiredM14R24S0 15 (by decide) t1839 q506 (by decide +kernel) (by decide +kernel)
lemma q1840 : Good s t1840 := Bundle.recover ready fiveMask_ok wiredM14R24S0 20 (by decide) t1840 q505 (by decide +kernel) (by decide +kernel)
lemma q1841 : Good s t1841 := shift hs t1841 1099513724960 0x104b00587b00100010e80057d7000a0011540057fa001800157900583a00170011f100585e000a0024da00349f0007001fab00323f00120023120031ac001d001db20031a80003001de3003192001200225d0031cd0009001e580031ba00120023f80031a6001800245f0031a5000d0028130031db00190024c90031f90002002406003290001e001f3c0031f4000f0023f40032020016001f9400320400100024020032a900030023f300321e000d001ff2003248001800282c003333000800247a0032ea000d0024b60033b6001d003f6e0016ab0006003c9900127c000300391d0012fc0006003c850012d8001200392000130d00170041d7001a5b0009003d6d0015e2001b003da6001a89000200396b0013d1000200391e0017f6000b003ca20017f4000100393d0013bb000300392e001826000b0041f500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1842 : Good s t1842 := shift hs t1842 1099513725984 0x11540074e50003001f3c0057d7000e0023f300583a0019001ff200585e0013003cae0031a5001a0038fe003202001a0036000032040015003ca2003333001a00393d0032ea000100392e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1843 : Good s t1843 := Bundle.recover ready fiveMask_ok wiredM14R24S0 25 (by decide) t1843 q595 (by decide +kernel) (by decide +kernel)
lemma q1844 : Good s t1844 := Bundle.recover ready fiveMask_ok wiredM14R24S0 30 (by decide) t1844 q512 (by decide +kernel) (by decide +kernel)
lemma q1845 : Good s t1845 := Bundle.recover ready fiveMask_ok wiredM14R24S0 35 (by decide) t1845 p68 (by decide +kernel) (by decide +kernel)
lemma q1846 : Good s t1846 := Bundle.recover ready fiveMask_ok wiredM14R24S0 40 (by decide) t1846 p70 (by decide +kernel) (by decide +kernel)
lemma q1847 : Good s t1847 := Bundle.recover ready fiveMask_ok wiredM14R24S0 45 (by decide) t1847 p71 (by decide +kernel) (by decide +kernel)
lemma p215 : Good s v215 := Short.verify (d:=stride) hs stream_ok v215 [(0x3752c16606ec5245769794b6a3d5a71935f538d8d58d20000000000000000000000000000000000,packedGroup1), (0x1500040,packedGroup2), (0x600d1020088800054a203016b0346980006c9dab42c1020467ba5ed480003800000000000000000,packedGroup3), (0xcdd53e9a60c01a05ab1100980001400600000000001e006e00683a0000190032002000002a00e00f,group4), (0xf7516504be26ecd7c83284ba4deea7f023c6564a64446f46508b70e81801980033e1e1a5015078d4,group5), (0x37440796000700078000bbc00000a2b0318b589808dbbc08d0426606f34ebdc9272af4c9a94e6bd4,group6), (0xc93005d00bd044aaafd7788008201c02540978169d08f0c599,group7), (0x120a8000000170640d0536a35c00000000000000000,group9), (0x3800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xc010e5c6711df3b052a0e82c0002c0058760000000000,group11), (0xbd2ebe81c59f2129f66acced023d046e554962582db595e40c9000600000000000000004c00c8000,group13), (0x9f890b010990c58eb4a992b93b2e370c1c69ea4f39604eb53b8363eef9d0c85e110d69db70e0943d,group14), (0x7c5fa51f50c0219718a1035ddbc241106fd8a775ec7a571d3000840a80000080003c000016000000,group15), (0x48000100003c00000a0001200001ac45130010e4f3115ba0f4979a2c95cd393da053c49a02f30d7,group16), (0x33a76c1ca59f47b54dd5add1e3684510ddd99ae2c584b556ef7696bf00000d000003c00000000180,group17), (0x5b004c023101580eaba0e1edaaac18bc6da72ed8870d9dd2a9da119a35efac615707b175c310a257,group18), (0x2d01ec2419e5800c035801c0fc801105f4a1280088005065800500fa030e046603a74804e78028e0,group19), (0x7aa06f41b07aa070180d81dddf05bf4edc103c8078f6906621bb483edad0329a3fb9de8520,group20), (0xac819051c0102900481b581dadc5e0bd01a06b400581b01a802038004c1c2b27cb1c600000178300,group21), (0xa68005f3600054005fa5002a08024d005202d00303780,group22), (0xca0cf08c32c5321417436f4b15920a181c5e41770540000000000000000000000000000000000000,group27), (0x1403000039e004c0020009630a860400008009800007280002fd7f882a0cbb,group28), (0xb74b7543867e29b6845178f42515591d18570ca88ae1bb441d40181c822400,group29), (0x866937e0eb777300cde15498e4cdc66e33e2ee11912115f1317c0000000000000000000000000000,group31)] (Packet.add 8 q1833 (Packet.add 30 q1834 (Packet.add 3 q1835 (Packet.add 17 q1836 (Packet.add 3 q1837 (Packet.add 2 q1838 (Packet.add 3 q1839 (Packet.add 16 q1840 (Packet.add 17 q1841 (Packet.add 1 q1842 (Packet.add 15 q1843 (Packet.add 9 q1844 (Packet.add 26 q1845 (Packet.add 12 q1846 (Packet.add 2 q1847 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q1848 : Good s t1848 := Bundle.recover ready fiveMask_ok wiredM14R9S0 30 (by decide) t1848 p107 (by decide +kernel) (by decide +kernel)
lemma q1849 : Good s t1849 := Bundle.recover ready fiveMask_ok wiredM14R21S0 0 (by decide) t1849 p50 (by decide +kernel) (by decide +kernel)
lemma q1850 : Good s t1850 := shift hs t1850 1099511660578 0x123d0074e500030024910057d7000e0024fa00583a00190024f400585e00130036060031a5001a003db2003202001a003daa0032040015003de1003333001a003dd20032ea0001003ddb0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p216 : Good s v216 := Short.verify (d:=stride) hs stream_ok v216 [(0x3e021d1c0ab539f3a729bba0b7288e2f42f602b090ed28000000000000000000000000000000000,packedGroup1), (0x5003c0,packedGroup2), (0x780030340b240306ee80401958148d0000899c71880ce4b2fa83c1be40007800000000000000000,packedGroup3), (0x63b28c899c8060608f100d000016004000000000004005620481a0000150022004000001a060c0b,group4), (0x259fa32012c15e60f9f9c677d4017b3b1302b39ef3698212641ea3cc500b6000c42d290865502357,group5), (0x6ba006e080020006800043400003c4682274bcf9019dcd0d03418913f913191162a1f9a96848967e,group6), (0x3db73a4af5369a3e652a55c00f680706300f180a7a2ad893d4,group7), (0xb83a070000000110341d057862f800000000000000000,group9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x903b0d4ea69f6a5f42a0a00c000040069ac0000000000,group11), (0x99ea561c7bc6c9a0a915a3a298db6e780685c457b747e1281aa50150000000000000000540040000,group13), (0xfb98a81f4d9156f71c7bde5d60dc258fde0286561e7548888da498d7855b7290ca2e320f2265929,group14), (0x651cd902112c79ddd6bd10b5d4a67ce3ee3b3b312c232f49c7c01a08800606c00060000018000000,group15), (0x200003c0005800003c0d012000005759cfdd2a95c4401c4825f7b0848511a3b4e42fd463a25e9f5,group16), (0xf58475c473e30664d863ccf7a230752537bac7af002dbd4a27749f36800089000000c000000003c0,group17), (0xa44084029902200d0a00a2d7c7c413657ac74e899e6d05ea0451a6b5d01cda8702f9b5429ad3dad9,group18), (0x7b415778def1013782d700c17e000c067dc830007000d069a002018c02e004a001a0ef0136503560,group19), (0x39c0c0c0405920e00a0702afc51321cddacc5e261fb4d8269237ceb5407dd22891f1d03560,group20), (0xa001606d20782750340e0814ce902061c1907600d240b06220e006061012b65cbc9dc000011c0240,group21), (0xaec0023ac004f600558704480f018300aa06280202400,group22), (0xeb445a86a6447b56b261cd19075b58081ecf69d201c0000000000000000000000000000000000000,group27), (0xd07800060e001c0058015bf8fd3800000000b800000a20003b42aacb88589,group28), (0x19532e291c16a0220efe61f063a759c7c103698023d37b630e0408a0d27f0000,group29), (0x13ee1369b92919a6c526951e920bd20e9b5baad67381234cc1080000000000000000000000000000,group31)] (Packet.join (Packet.add 27 q1848 (Packet.add 4 q1849 (Packet.add 8 q1850 (Packet.add 14 q1833 (Packet.add 14 q1834 (Packet.add 1 q1835 (Packet.add 16 q1836 (Packet.add 1 q1837 (Packet.add 11 q1838 (Packet.add 1 q1839 (Packet.add 26 q1840 (Packet.add 9 q1841 (Packet.add 26 q1842 (Packet.add 5 q1843 (Packet.add 3 q1844 (Packet.add 19 q1845 (partial_zero s))))))))))))))))) (Packet.add 4 q1846 (Packet.add 11 q1847 (Packet.add 27 p215 (partial_zero s))))) (by decide +kernel)
lemma q1851 : Good s t1851 := Bundle.recover ready fiveMask_ok wiredM14R6S0 10 (by decide) t1851 p109 (by decide +kernel) (by decide +kernel)
lemma q1852 : Good s t1852 := shift hs t1852 1099511628803 0x159f0074e500030024900057d7000e00256300583a001900288500585e0013003d050031a5001a003996003202001a003d590032040015003de4003333001a003d9c0032ea000100427d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1853 : Good s t1853 := shift hs t1853 1099511628865 0x11c60074e500030020a50057d7000e00251800583a001900254700585e00130039600031a5001a003973003202001a00396c0032040015003de5003333001a003dec0032ea0001003de40033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1854 : Good s t1854 := shift hs t1854 1099511628896 0x15bc0074e500030024760057d7000e00287500583a001900251800585e0013003ce30031a5001a003d5e003202001a003973003204001500421f003333001a003de50032ea0001003dec0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1855 : Good s t1855 := shift hs t1855 1099511628864 0xf180074e500080011520057d7000500159d0057fa001c0015bc00583a00090011c600585e001200204e00323f0015002327003192000a00245e003290000f00248c0031f40018002476003202000d0020a5003204001a0028b90032a9000700285d00321e0005002522003248000200287500333300160025180032ea000d0025470033b6000d0038fe0016ab0018003ce30012d8001700396000130d000f003d5e0017b800090039730013d1001300396c0017f600130042660017f4001b003da10013bb0013003da0001826001400421f00235e0005003de5001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1856 : Good s t1856 := shift hs t1856 1099511628864 0x104e00587b00100011520057d7000a00159d0057fa00180015bc00583a00170011c600585e000a0024d200349f000700204e00323f0012001dca0031ac001d001e180031a80003002327003192001200231d0031cd0009001f020031ba0012001edd0031a600180023ca0031a5000d0024050031db00190020070031f9000200245e003290001e00248c0031f4000f00247600320200160020a500320400100028b90032a9000300285d00321e000d002522003248001800287500333300080025180032ea000d0025470033b6001d0038fe0016ab00060038eb00127c00030035f90012fc0006003ce30012d8001200396000130d0017003d24001a5b00090039590015e2001b003955001a8900020039730013d1000200396c0017f6000b0042660017f40001003da10013bb0003003da0001826000b00421f00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1857 : Good s t1857 := shift hs t1857 1099511629826 0x15b10074e500030024e90057d7000e00252300583a001900289000585e0013003d0f0031a5001a003997003202001a003d600032040015003da0003333001a003d9d0032ea00010041fe0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1858 : Good s t1858 := shift hs t1858 1099511629857 0x11d10074e500030020550057d7000e00252200583a001900252300585e001300394a0031a5001a0039b2003202001a0039970032040015003da1003333001a003da00032ea0001003d9d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1859 : Good s t1859 := shift hs t1859 1099511629888 0x159d0074e5000300248c0057d7000e00285d00583a001900252200585e0013003cf60031a5001a003d5b003202001a0039b20032040015004266003333001a003da10032ea0001003da00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1860 : Good s t1860 := shift hs t1860 1099511629856 0xeea0074e5000800114d0057d700050015ad0057fa001c00159d00583a00090011d100585e001200208400323f001500238a003192000a00247f003290000f0024dc0031f4001800248c003202000d002055003204001a0028910032a900070028b900321e000500255c003248000200285d00333300160025220032ea000d0025230033b6000d0038f20016ab0018003cf60012d8001700394a00130d000f003d5b0017b800090039b20013d100130039970017f600130042510017f4001b003dcb0013bb0013003dff001826001400426600235e0005003da1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1861 : Good s t1861 := shift hs t1861 1099511629856 0x106700587b001000114d0057d7000a0015ad0057fa001800159d00583a00170011d100585e000a0024e400349f000700208400323f0012001de60031ac001d001e7c0031a8000300238a00319200120023270031cd0009001f170031ba0012001f660031a600180024660031a5000d0023ca0031db001900203a0031f9000200247f003290001e0024dc0031f4000f00248c003202001600205500320400100028910032a900030028b900321e000d00255c003248001800285d00333300080025220032ea000d0025230033b6001d0038f20016ab00060038fd00127c00030036010012fc0006003cf60012d8001200394a00130d0017003ce3001a5b00090039600015e2001b003937001a8900020039b20013d100020039970017f6000b0042510017f40001003dcb0013bb0003003dff001826000b00426600235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1862 : Good s t1862 := shift hs t1862 1099511630849 0x15e60074e500030025190057d7000e00255c00583a001900289700585e0013003d280031a5001a0039a2003202001a003da80032040015003dcb003333001a003dff0032ea000100421d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1863 : Good s t1863 := shift hs t1863 1099511630880 0x15ad0074e500030024dc0057d7000e0028b900583a001900255c00585e0013003cde0031a5001a003d8e003202001a0039a20032040015004251003333001a003dcb0032ea0001003dff0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1864 : Good s t1864 := shift hs t1864 1099511630848 0x11d60074e5000800158c0057d700050019f60057fa001c0015ad00583a00090015e600585e00120020e300323f001500276a003192000a002899003290000f0028950031f400180024dc003202000d002519003204001a002c450032a9000700289100321e00050028ee00324800020028b9003333001600255c0032ea000d0028970033b6000d003cbe0016ab0018003cde0012d80017003d2800130d000f003d8e0017b800090039a20013d10013003da80017f6001300428a0017f4001b003df60013bb0013004217001826001400425100235e0005003dcb001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1865 : Good s t1865 := shift hs t1865 1099511630848 0x140300587b001000158c0057d7000a0019f60057fa00180015ad00583a00170015e600585e000a0025a300349f00070020e300323f00120022bb0031ac001d0023030031a8000300276a003192001200238a0031cd00090023960031ba00120023f20031a6001800281c0031a5000d0024660031db001900248b0031f90002002899003290001e0028950031f4000f0024dc00320200160025190032040010002c450032a9000300289100321e000d0028ee00324800180028b9003333000800255c0032ea000d0028970033b6001d003cbe0016ab000600390300127c000300391c0012fc0006003cde0012d80012003d2800130d0017003cf6001a5b000900394a0015e2001b003d0f001a8900020039a20013d10002003da80017f6000b00428a0017f40001003df60013bb0003004217001826000b00425100235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1866 : Good s t1866 := shift hs t1866 1099511631872 0x19f60074e500030028950057d7000e00289100583a00190028ee00585e00130041b60031a5001a003d57003202001a003d73003204001500428a003333001a003df60032ea00010042170033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1867 : Good s t1867 := shift hs t1867 1099511630848 0x11d60074e500020015220057e4001c00158c0057d700040019f60057fa001b0015ad00583a00160015e600585e000d0025a300349f00150020e300323f000a0022bb0031ac000a00276a00319200150023f20031a600180024660031db000500248b0031f9000200289900329000130028950031f400090024dc00320200180025190032040011002c450032a9001400289100321e00020028ee003248000c0028b9003333000600255c0032ea000b0028970033b6000b003cbe0016ab00070041b60016fc0018003cf6001a5b001b00394a0015e20013003d0f001a890014003d5700139a0018003d730013970011003d8e0017b8000e0039a20013d1000b003da80017f6000b00428a0017f4001c003df60013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1868 : Good s t1868 := Bundle.recover ready fiveMask_ok wiredM14R6S0 15 (by decide) t1868 q650 (by decide +kernel) (by decide +kernel)
lemma q1869 : Good s t1869 := Bundle.recover ready fiveMask_ok wiredM14R6S0 20 (by decide) t1869 q669 (by decide +kernel) (by decide +kernel)
lemma q1870 : Good s t1870 := Bundle.recover ready fiveMask_ok wiredM14R6S0 25 (by decide) t1870 q687 (by decide +kernel) (by decide +kernel)
lemma q1871 : Good s t1871 := shift hs t1871 100663296 0x1b990074e50003001a500057d7000e001ad100583a0019001b7400585e0013001f270031a5001a001f8a003202001a001f9800320400150023c8003333001a0020100032ea000100243f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1872 : Good s t1872 := shift hs t1872 101711872 0x1a030074e50003001ef60057d7000e001f5100583a0019001f6500585e0013002f7a0031a5001a002da7003202001a002dc90032040015002fa9003333001a002dfb0032ea0001002fd80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p217 : Good s v217 := Short.verify (d:=stride) hs stream_ok v217 [(0x14c44e3209e1af6ba71721731b625ef1a81eb0dde4694d2a8d4b0b2c1272e53d000000000000000,packedGroup1), (0x11001a0,packedGroup2), (0x681280000a08170274c0040bb008190000b892b1b5707aedb68d158600002800000000000000000,packedGroup3), (0xbaa901e348102006ebae07240000e004800000000014006c40b80200000c001a00280000280b3801,group4), (0x916c9bdedb3e9e029ebde8f471903d9a8a708718df2115aa4911c3daa40b1001d053198d69207788,group5), (0xa3ac0e39400680030000a5800003548005e09c1cde69e505d893d6056f0d38ed13d037a645d156cb,group6), (0xd1e67e2d4b28fda2aa040d8002d011059408980232c62539a7,group7), (0x7826098000000030401d052d69e000000000000000000,group9), (0xf000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x8828af389d638ca73b20901e0001e0069c30000000000,group11), (0xc2356aedf972fa966d0fb2e4cbcf5b91a6a153ab99ae2a9016c780b0000000000000000700090000,group13), (0x1b8fd81d7b1c4144ea6cbeb4941f4540580193a9e30502ade66530f5b0bb6b6f2ba2427614295cf,group14), (0xf6fd37240c949b4428f77b8d34d79720f5b257a2d6c0c841c7a2ac02801e03800004000030000000,group15), (0x34000040005c00002c0c812000002efb59c1aa0651ccc1cc7cf3927ab5659b1de56ce2357d3b178,group16), (0xdf53278559b6e27e0b89377d8245e9940ad2807e8bc29029443ce1670000c4800003a000000000e0,group17), (0x808c83a50664018960c33d76b81311aacd5b9564171be968b5539ace6bf1b35750548903d097bb,group18), (0xf0005e08412c0171812e03c17e80150001cab800b000c0564000409e804f00320a71250633800780,group19), (0x372b104cc0c8809035e078280c81cc2b3196c183174279b3cfd214c694a5d135472a40174548ec40,group20), (0x6c05078608024a04c14081fd4d1a05dc0b028e0c3c1201e6028340cd4142eaa49b68000802981f2,group21), (0x9e000a4580049c00316904e20e815d041406700605b80,group22), (0xeb445a86a6447b56b261cd19075b58081ecf69d201c0000000000000000000000000000000000000,group27), (0x8df46e49fdcbc000000f05800047a007400d8011a740b2800001400e800000a20002742aacb88589,group28), (0x40d22562a495973b268264eec05fd5ca64210793768f217b99e4c31483e3eb94,group29), (0x8686d124d48f672c26ecde42dbec526c1a45898b7271a9e27d980000000000000000000000000000,group31)] (Packet.join (Packet.add 23 q1851 (Packet.add 8 q1848 (Packet.add 7 q1852 (Packet.add 11 q1853 (Packet.add 17 q1854 (Packet.add 10 q1855 (Packet.add 7 q1856 (Packet.add 23 q1857 (Packet.add 29 q1858 (Packet.add 22 q1859 (Packet.add 7 q1860 (Packet.add 23 q1861 (Packet.add 2 q1862 (Packet.add 13 q1863 (Packet.add 16 q1864 (Packet.add 3 q1865 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 19 q1866 (Packet.add 9 q1867 (Packet.add 28 q1868 (Packet.add 15 q1850 (Packet.add 6 q1869 (Packet.add 18 q1833 (Packet.add 23 q1834 (Packet.add 3 q1870 (Packet.add 2 q1835 (Packet.add 16 q1836 (Packet.add 1 q1837 (Packet.add 11 q1838 (Packet.add 1 q1839 (Packet.add 26 q1840 (Packet.add 4 q1841 (Packet.add 21 q1842 (partial_zero s))))))))))))))))) (Packet.add 5 q1843 (Packet.add 3 q1844 (Packet.add 19 q1845 (Packet.add 4 q1846 (Packet.add 11 q1847 (Packet.add 29 p215 (Packet.add 11 p216 (Packet.add 24 q1872 (partial_zero s))))))))))) (by decide +kernel)
lemma q1873 : Good s t1873 := Bundle.recover ready fiveMask_ok wiredM14R12S0 0 (by decide) t1873 p106 (by decide +kernel) (by decide +kernel)
lemma q1874 : Good s t1874 := Bundle.recover ready fiveMask_ok wiredM14R21S0 5 (by decide) t1874 p49 (by decide +kernel) (by decide +kernel)
lemma q1875 : Good s t1875 := shift hs t1875 1099512676386 0x11de0074e500030020620057d7000e00249600583a00190024df00585e001300392e0031a5001a003950003202001a00395e0032040015003d95003333001a003d840032ea0001003dab0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p218 : Good s v218 := Short.verify (d:=stride) hs stream_ok v218 [(0x440f580400a80803fbc07413a00c98800078fd88129a093dc322e29e80005400000000000000000,packedGroup3), (0x4c9ede1342400e0cce7c058400016003400000000038002cc0682a00001e001c001c00001c0acc1e,group4), (0x2d710f31acec40a68ac2c3ac160c0dbc93c0ab3706b2bcddb5ee3c2c0413a800b3f53b8115806848,group5), (0x1e6407bd0004c00c0000c340000110b0362b2cc9c565b7d2e8b526ba5e7d49b61308285e10e247dc,group6), (0xf066244792109b53268507800d1c1a03dc0cec095bf6930d5e,group7), (0x10020000000000a06003001b900000000000000000000,group9), (0xc800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x26c0bb1e714c59e3800000000000044000000000000,group11), (0x95d59a2626e5795859974426f7414147b6ff190ff253a8e011ac80a0000000000000000000000000,group13), (0x3a09b283531c964e30245b6e1898944c82f965440d2ecd408ff0c9e235378bf59266269b7daf3d39,group14), (0x139b17ae0a06f836142e3f1a59ef7d5ac3431b0f52b5313e5da4820000120580007000001a000000,group15), (0x780006c0000c0000000e80600000ac81d015294c13986cd367bc431efcb6a91be25e883ae211db4,group16), (0x446462a40a84ed5afb6b2c9d86af88f66a1889c8ae826e69ae8f3495800001c00001e00000000300,group17), (0xedc00d00050024004a0004ccf03c00002768ea2068c6177a9df368fb41edad1d8113dd03babd6720,group18), (0x1a80ae96a9f540d0030705006100160460742000c800d0736003012180e3007c00ad6502f7006860,group19), (0x5400010e0a8140e80049acfde328f16ce259295e2368c8ba3412d29b1dce495b033a0,group20), (0x681900120d001502000c000ae19203e81305a800401e00120d000004c1619d26e84e00000090000,group21), (0xae0005c240001200006a02e805816b05ce0e081a07700,group22), (0xa000000000000000000000000000000000000000000000000000000000000000000,group26), (0xe7539f466a2dfb501056038670688706ae014413e52eabea9906e802170106000903800000000000,group28), (0x24b1d913bab454301e1088ed6f5a7043b315a7d24f93e84735f59b3f2b69a38c29a3145343b48058,group29), (0x5274d6efd2404b4d88b9553a8e843bb2cab40609f1f83a542851fcc15b77be86f4390df76b94d53b,group30), (0xb03b8665b50f1aab9ba9d3dfd54270,group31)] (Packet.add 22 q1873 (Packet.add 9 q1874 (Packet.add 5 q1849 (Packet.add 15 q1875 (Packet.add 8 q1841 (Packet.add 29 q1842 (Packet.add 29 p215 (Packet.add 2 p216 (Packet.add 1 q1872 (Packet.add 18 p217 (partial_zero s))))))))))) (by decide +kernel)
lemma q1876 : Good s t1876 := Bundle.recover ready fiveMask_ok wiredM14R3S0 0 (by decide) t1876 p109 (by decide +kernel) (by decide +kernel)
lemma q1877 : Good s t1877 := shift hs t1877 1099511627811 0x17030074e500030024f40057d7000e0029b700583a00190029a300585e00130039360031a5001a003dd2003202001a003ddb0032040015004433003333001a0043c20032ea00010043e00033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1878 : Good s t1878 := shift hs t1878 1099511627873 0x17460074e5000300253f0057d7000e0029c100583a00190029cb00585e00130039590031a5001a003dc4003202001a003de100320400150043eb003333001a0045000032ea00010044330033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1879 : Good s t1879 := shift hs t1879 1099511627904 0x1b620074e500030028660057d7000e002cdb00583a00190029c100585e0013003d240031a5001a00421c003202001a003dc400320400150048ff003333001a0043eb0032ea00010045000033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1880 : Good s t1880 := shift hs t1880 1099511627872 0x13ab0074e500080015b20057d700050015bc0057fa001c001b6200583a000900174600585e001200260c00323f001500231d003192000a0028c7003290000f0024760031f40018002866003202000d00253f003204001a00285d0032a9000700287500321e00050025180032480002002cdb00333300160029c10032ea000d0029cb0033b6000d003cfd0016ab0018003d240012d8001700395900130d000f00421c0017b80009003dc40013d10013003de10017f6001300421f0017f4001b003de50013bb0013003dec00182600140048ff00235e00050043eb001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1881 : Good s t1881 := shift hs t1881 1099511627872 0x147700587b00100015b20057d7000a0015bc0057fa0018001b6200583a001700174600585e000a0029c300349f000700260c00323f00120022da0031ac001d0022ed0031a8000300231d00319200120027550031cd000900238b0031ba00120024230031a600180024050031a5000d00283d0031db00190024c50031f900020028c7003290001e0024760031f4000f002866003202001600253f003204001000285d0032a9000300287500321e000d0025180032480018002cdb00333300080029c10032ea000d0029cb0033b6001d003cfd0016ab0006003d1000127c00030039220012fc0006003d240012d8001200395900130d001700420b001a5b0009003da20015e2001b003d95001a890002003dc40013d10002003de10017f6000b00421f0017f40001003de50013bb0003003dec001826000b0048ff00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1882 : Good s t1882 := shift hs t1882 1099511628834 0x11ff0074e500030020510057d7000e00254700583a001900256300585e00130039370031a5001a00396c003202001a0039960032040015003dec003333001a003de40032ea0001003d9c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p219 : Good s v219 := Short.verify (d:=stride) hs stream_ok v219 [(0x21cd85b40388bebcce29e41ab6b5b2a9479968e241260520ed4188d9437c4140eeaf6ef00000000,packedGroup1), (0x600320,packedGroup2), (0x441018280b4c0a0256002011c83901800090e801504d6a4e6a14d49d00000400000000000000000,packedGroup3), (0xf6ec83d7d8982802f640070c00032003c000000000080011a03826000015003a001c00000c0aa418,group4), (0xac5099ab1a689f993f8dbb963049181ec1021e39053092a6414da7c3a401c000e8a207ea8f105815,group5), (0x380a0887200040099c009b40000188c81e0f5baf396e2b3f9e24815a2274611af89b28cab77d5866,group6), (0x1e920c0aa5871da816a6905bb9a000d4275a31f6ab1537418e51000ed816017a034005a7135209d6,group7), (0xe040d87b8ace293c78374b27cb3173738aa3b1fe7a3c562d35066aa334a704731756028bf7b21ba2,group8), (0x872a0e1400f02b71e42c02bc901003002400050000015,group9), (0x9000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x2824e506a5c580b78020581200012003ba20000000000,group11), (0x706fc318a4984768fa782cb5da88beb107c6979aaaf3ad18047e81700000000000000004c00a8000,group13), (0x9578298376b72a6ae11ca922da10578dd1633029302366a57db316d1109ded45062fcf8841864985,group14), (0xc8eb6b39d103dcb8c949f4748824231329de1e44d9f01a93756d7402801e06c00074000006000000,group15), (0x622105c5104c892035c481c56ab8c1c39b7ec21125bc5603d9165ba891ef5377f216010536d3b6c,group16), (0x20330011fe117771e860ac42a5160049cf688a9b027285740c6e8808808d0180c9006701fd0a0162,group17), (0xba000700010032004de0058f2a8c0038083628dd0b551b30e6a70af9cd325b1535f899c0e4b6be6b,group18), (0xf28024a3995c80b0015405c0b70006009dc39000c801b04ac0060037818c01480186c1063a903280,group19), (0x1600034007400048e0681e05801c5853644a7e08eea0ad7d1c539476222b9d59e9f5617d7b96a0,group20), (0x6400001c0d001601c002001410b809a41d0518000403000a0c8000018005ccd74b8200000018003,group21), (0x4b00021fc0003c00022700940a020c07900e101b01880,group22), (0x70000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x340e0086503a0df00000000000000000000000000000000000000002e0000c0068000000000000,group24), (0xa769084967000000000000000001000000ccf40000133,group25), (0x1c000000000000000000000000000000000000000000000000000000000000000000,group26), (0x7ae096a1b1131ed58f88714649d6c640363bda740640000000000000000000000000000000000000,group27), (0xeaa1537977d552ae6e5207361054a1026a0074011471b7ab28003207bbc905580382454caba6206a,group28), (0x29fcd395b16779b0703b55967f52936523af614d98640ae6bcbeb7cac3025308d89c96f41471d331,group29), (0xe4e38c6ac7525d9d49c8e65aa6a53a619c652693b049bc8d2ae06cf93355ac76b50958b346898e7a,group30), (0x17ae10a696d05ea14c63f1b7ed1c04856acd183cb841628520001be7a3034931caddb38ad6de5214,group31)] (Packet.join (Packet.add 19 q1876 (Packet.add 12 q1873 (Packet.add 26 q1877 (Packet.add 1 q1878 (Packet.add 10 q1879 (Packet.add 15 q1880 (Packet.add 26 q1881 (Packet.add 19 q1882 (Packet.add 28 q1853 (Packet.add 2 q1854 (Packet.add 26 q1855 (Packet.add 19 q1856 (Packet.add 3 q1858 (Packet.add 4 q1859 (Packet.add 24 q1860 (Packet.add 20 q1861 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 13 q1863 (Packet.add 29 q1864 (Packet.add 27 q1865 (Packet.add 22 q1866 (Packet.add 28 q1867 (Packet.add 4 q1868 (Packet.add 5 q1850 (Packet.add 8 q1869 (Packet.add 14 q1833 (Packet.add 13 q1834 (Packet.add 18 q1875 (Packet.add 8 q1870 (Packet.add 4 q1835 (Packet.add 4 q1836 (Packet.add 8 q1837 (Packet.add 26 q1838 (partial_zero s))))))))))))))))) (Packet.add 8 q1839 (Packet.add 22 q1840 (Packet.add 25 q1841 (Packet.add 9 q1842 (Packet.add 9 q1843 (Packet.add 24 q1844 (Packet.add 28 q1845 (Packet.add 1 q1846 (Packet.add 26 q1847 (Packet.add 22 p215 (Packet.add 24 p216 (Packet.add 25 q1872 (Packet.add 20 p217 (Packet.add 20 p218 (partial_zero s))))))))))))))))) (by decide +kernel)
lemma q1883 : Good s t1883 := Bundle.recover ready fiveMask_ok wiredM14R21S0 10 (by decide) t1883 p219 (by decide +kernel) (by decide +kernel)
lemma p220 : Good s v220 := Short.verify (d:=stride) hs stream_ok v220 [(0x1c0000000000000000000000000000000000000000000000,group25)] (Packet.add 17 q1883 (partial_zero s)) (by decide +kernel)
lemma q1884 : Good s t1884 := Bundle.recover ready fiveMask_ok wiredM14R12S0 5 (by decide) t1884 p104 (by decide +kernel) (by decide +kernel)
lemma q1885 : Good s t1885 := Bundle.recover ready fiveMask_ok wiredM14R21S0 15 (by decide) t1885 p48 (by decide +kernel) (by decide +kernel)
lemma p221 : Good s v221 := Short.verify (d:=stride) hs stream_ok v221 [(0x6004a01c05580301a030681a2039118000adce7704c3bc5b7c4ef3d780003400000000000000000,packedGroup3), (0xa569994341881608bb2e04ee0002e00340000000001e007760303a0000150006006000001a087817,group4), (0x2962b099ef1adb653fa926642739da115025955eaa05065899000007940fc8008ca8de81b5b06712,group5), (0x2a3405696002000800002e800002b698083509a973399415d92e76e45bbc5d13bd0853f6a5a36e54,group6), (0xea092b9df282b34ae699d2f17d5c004fa0aaa4a609e8f2eee302400abc11016a00e4116b4a85e1e4,group7), (0x64002ce63c2a618ddc82ef59bd6b7b4983c5bdc74ce778ef7ec6d4f6f8f67032d05cd2b29daa1b74,group8), (0x5622005000a03b6c0802001740000d0020003a600001a,group9), (0x5800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x1c6dc53c5bd8a3c720000000000004c000000000000,group11), (0xd5e5460dcb1230b7b4423bd45ee8f554632598150a91ca7410164180000000000000000000000000,group13), (0xd5288e025b6d2278cab3977b96d8fc8a470109cb4a29941b12512fc9beb9c779bf669c74c60cdec6,group14), (0x43cdb1792db765cf0a6d4bf0bd952d4ae96abba7d0de3a9a4b664a0880050740004c000008000000,group15), (0x642d02b6202749b02b6a01c1dfb15d65189302a8cdc70442171004685ae2767c81c585dc33117a1,group16), (0x60238d819c4d3bb7dc207c7cfca8aea91ea8ba0880ec669ab8741a6c82c49ac1450194517dd98164,group17), (0x35800a001d002c00272005520acc00001978bc51cd551e4fc759155c9317304c59948328e2288560,group18), (0x2980e8be09e6805381460580d2800f009db0c0003001104b600701d782d202880a572b01ee801dc0,group19), (0x26005c000684018040d800a45cd35756858cc0145e63f58f714b1df1b071dcc56eebd47a0,group20), (0x440800260e800204000880017a440ab405040600301e003406000005c0eab84142f800000070000,group21), (0x6f000c002000300000c604d40580a805ac03e40d01a40,group22), (0x80000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xf0140f01e0281603880000000000000000000000000000000000000002e000320078000000000000,group24), (0x6f2243bdf5000000000000000002c00000580c0000301,group25), (0xc78872487a59456e4c4f0280004b60000000801271e687b000070007800000000001600000000000,group28), (0x260506d3165b4cf0004bab81815e90ef51596c7bed2121ddacaaaf207788303b,group29), (0x400000000000000000000000000000,group31)] (Packet.add 10 q1884 (Packet.add 21 q1885 (Packet.add 10 q1874 (Packet.add 5 q1849 (Packet.add 21 q1875 (Packet.add 7 q1841 (Packet.add 2 q1842 (Packet.add 3 p215 (Packet.add 20 p216 (Packet.add 29 q1872 (Packet.add 15 p217 (Packet.add 19 p219 (partial_zero s))))))))))))) (by decide +kernel)
lemma q1886 : Good s t1886 := Bundle.recover ready fiveMask_ok wiredM14R21S0 20 (by decide) t1886 p221 (by decide +kernel) (by decide +kernel)
lemma q1887 : Good s t1887 := Bundle.recover ready fiveMask_ok wiredM14R21S0 25 (by decide) t1887 p23 (by decide +kernel) (by decide +kernel)
lemma q1888 : Good s t1888 := Bundle.recover ready fiveMask_ok wiredM14R18S0 0 (by decide) t1888 q1887 (by decide +kernel) (by decide +kernel)
lemma q1889 : Good s t1889 := Bundle.recover ready fiveMask_ok wiredM14R15S0 0 (by decide) t1889 q1888 (by decide +kernel) (by decide +kernel)
def cells32 : List ℕ := [rawCell2048, rawCell2049, rawCell2050, rawCell2051, rawCell2052, rawCell2053, rawCell2054, rawCell2055, rawCell2056, rawCell2057, rawCell2058, rawCell2059, rawCell2060, rawCell2061, rawCell2062, rawCell2063, rawCell2064, rawCell2065, rawCell2066, rawCell2067, rawCell2068, rawCell2069, rawCell2070, rawCell2071, rawCell2072, rawCell2073, rawCell2074, rawCell2075, rawCell2076, rawCell2077, rawCell2078, rawCell2079, rawCell2080, rawCell2081, rawCell2082, rawCell2083, rawCell2084, rawCell2085, rawCell2086, rawCell2087, rawCell2088, rawCell2089, rawCell2090, rawCell2091, rawCell2092, rawCell2093, rawCell2094, rawCell2095, rawCell2096, rawCell2097, rawCell2098, rawCell2099, rawCell2100, rawCell2101, rawCell2102, rawCell2103, rawCell2104, rawCell2105, rawCell2106, rawCell2107, rawCell2108, rawCell2109, rawCell2110, rawCell2111]
def group32 : Short.Bucket s stream stride := ⟨cells32,by decide +kernel,directPush (x:=rawCell2048) (by decide +kernel) q1833 (directPush (x:=rawCell2049) (by decide +kernel) q1834 (directPush (x:=rawCell2050) (by decide +kernel) q1835 (directPush (x:=rawCell2051) (by decide +kernel) q1836 (directPush (x:=rawCell2052) (by decide +kernel) q1837 (directPush (x:=rawCell2053) (by decide +kernel) q1838 (directPush (x:=rawCell2054) (by decide +kernel) q1839 (directPush (x:=rawCell2055) (by decide +kernel) q1840 (directPush (x:=rawCell2056) (by decide +kernel) q1841 (directPush (x:=rawCell2057) (by decide +kernel) q1842 (directPush (x:=rawCell2058) (by decide +kernel) q1843 (directPush (x:=rawCell2059) (by decide +kernel) q1844 (directPush (x:=rawCell2060) (by decide +kernel) q1845 (directPush (x:=rawCell2061) (by decide +kernel) q1846 (directPush (x:=rawCell2062) (by decide +kernel) q1847 (directPush (x:=rawCell2063) (by decide +kernel) p215 (directPush (x:=rawCell2064) (by decide +kernel) q1848 (directPush (x:=rawCell2065) (by decide +kernel) q1849 (directPush (x:=rawCell2066) (by decide +kernel) q1850 (directPush (x:=rawCell2067) (by decide +kernel) p216 (directPush (x:=rawCell2068) (by decide +kernel) q1851 (directPush (x:=rawCell2069) (by decide +kernel) q1852 (directPush (x:=rawCell2070) (by decide +kernel) q1853 (directPush (x:=rawCell2071) (by decide +kernel) q1854 (directPush (x:=rawCell2072) (by decide +kernel) q1855 (directPush (x:=rawCell2073) (by decide +kernel) q1856 (directPush (x:=rawCell2074) (by decide +kernel) q1857 (directPush (x:=rawCell2075) (by decide +kernel) q1858 (directPush (x:=rawCell2076) (by decide +kernel) q1859 (directPush (x:=rawCell2077) (by decide +kernel) q1860 (directPush (x:=rawCell2078) (by decide +kernel) q1861 (directPush (x:=rawCell2079) (by decide +kernel) q1862 (directPush (x:=rawCell2080) (by decide +kernel) q1863 (directPush (x:=rawCell2081) (by decide +kernel) q1864 (directPush (x:=rawCell2082) (by decide +kernel) q1865 (directPush (x:=rawCell2083) (by decide +kernel) q1866 (directPush (x:=rawCell2084) (by decide +kernel) q1867 (directPush (x:=rawCell2085) (by decide +kernel) q1868 (directPush (x:=rawCell2086) (by decide +kernel) q1869 (directPush (x:=rawCell2087) (by decide +kernel) q1870 (directPush (x:=rawCell2088) (by decide +kernel) q1871 (directPush (x:=rawCell2089) (by decide +kernel) q1872 (directPush (x:=rawCell2090) (by decide +kernel) p217 (directPush (x:=rawCell2091) (by decide +kernel) q1873 (directPush (x:=rawCell2092) (by decide +kernel) q1874 (directPush (x:=rawCell2093) (by decide +kernel) q1875 (directPush (x:=rawCell2094) (by decide +kernel) p218 (directPush (x:=rawCell2095) (by decide +kernel) q1876 (directPush (x:=rawCell2096) (by decide +kernel) q1877 (directPush (x:=rawCell2097) (by decide +kernel) q1878 (directPush (x:=rawCell2098) (by decide +kernel) q1879 (directPush (x:=rawCell2099) (by decide +kernel) q1880 (directPush (x:=rawCell2100) (by decide +kernel) q1881 (directPush (x:=rawCell2101) (by decide +kernel) q1882 (directPush (x:=rawCell2102) (by decide +kernel) p219 (directPush (x:=rawCell2103) (by decide +kernel) q1883 (directPush (x:=rawCell2104) (by decide +kernel) p220 (directPush (x:=rawCell2105) (by decide +kernel) q1884 (directPush (x:=rawCell2106) (by decide +kernel) q1885 (directPush (x:=rawCell2107) (by decide +kernel) p221 (directPush (x:=rawCell2108) (by decide +kernel) q1886 (directPush (x:=rawCell2109) (by decide +kernel) q1887 (directPush (x:=rawCell2110) (by decide +kernel) q1888 (directPush (x:=rawCell2111) (by decide +kernel) q1889 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1890 : Good s t1890 := Bundle.recover ready fiveMask_ok wiredM14R21S0 30 (by decide) t1890 p24 (by decide +kernel) (by decide +kernel)
lemma q1891 : Good s t1891 := Bundle.recover ready fiveMask_ok wiredM14R18S0 5 (by decide) t1891 q1890 (by decide +kernel) (by decide +kernel)
lemma q1892 : Good s t1892 := Bundle.recover ready fiveMask_ok wiredM14R15S0 5 (by decide) t1892 q1891 (by decide +kernel) (by decide +kernel)
lemma q1893 : Good s t1893 := Bundle.recover ready fiveMask_ok wiredM14R21S0 35 (by decide) t1893 p25 (by decide +kernel) (by decide +kernel)
lemma q1894 : Good s t1894 := Bundle.recover ready fiveMask_ok wiredM14R18S0 10 (by decide) t1894 q1893 (by decide +kernel) (by decide +kernel)
lemma q1895 : Good s t1895 := Bundle.recover ready fiveMask_ok wiredM14R15S0 10 (by decide) t1895 q1894 (by decide +kernel) (by decide +kernel)
lemma p222 : Good s v222 := Short.verify (d:=stride) hs stream_ok v222 [(0x600020001d0000000000000000000000000000000000000000000000000000000000000000000000,group32)] (Packet.add 15 q1892 (Packet.add 19 q1895 (partial_zero s))) (by decide +kernel)
lemma q1896 : Good s t1896 := Bundle.recover ready fiveMask_ok wiredM14R0S0 0 (by decide) t1896 p109 (by decide +kernel) (by decide +kernel)
lemma q1897 : Good s t1897 := shift hs t1897 1099511627780 0x1c4d0074e5000300288b0057d7000e0029a300583a0019002da900585e0013003d1f0031a5001a003ddb003202001a00421600320400150043c2003333001a0043e00032ea0001004a640033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1898 : Good s t1898 := shift hs t1898 1099511627842 0x17210074e500030024fa0057d7000e0029cb00583a00190029b700585e00130039550031a5001a003de1003202001a003dd20032040015004500003333001a0044330032ea00010043c20033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1899 : Good s t1899 := shift hs t1899 1107329024 0xfa00074e5000300120e0057d7000e000f4000583a0019000fc100585e001300120b0031a5001a0016d3003202001a0016ee0032040015001762003333001a0013780032ea000100174f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1900 : Good s t1900 := shift hs t1900 1107361792 0x120e0074e50003001ba10057d7000e0016d300583a00190016ee00585e001300275f0031a5001a002b8f003202001a002b920032040015002b7c003333001a0027ff0032ea0001002b870033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1901 : Good s t1901 := Bundle.recover ready fiveMask_ok wiredM14R18S0 15 (by decide) t1901 q1173 (by decide +kernel) (by decide +kernel)
lemma q1902 : Good s t1902 := Bundle.recover ready fiveMask_ok wiredM14R18S0 20 (by decide) t1902 q1175 (by decide +kernel) (by decide +kernel)
lemma q1903 : Good s t1903 := Bundle.recover ready fiveMask_ok wiredM14R18S0 25 (by decide) t1903 q1192 (by decide +kernel) (by decide +kernel)
lemma p223 : Good s v223 := Short.verify (d:=stride) hs stream_ok v223 [(0x77c63ec0cc54c3461cce16ef659651b5e93b8a1e33ea31d6aa5b6eb45ad1197cf8990baa000000,packedGroup1), (0x1300300,packedGroup2), (0x340330360a2c18039c9008168020930000e367951cf2a07c340d475040001000000000000000000,packedGroup3), (0x8339a83f5258000ba03a05fc0003200580000000000e006260102c0000080032000400003400140c,group4), (0xa8bc584c1edd69ef0e281bc44f14de799b7b12024e6784d3006fa791c41c98001e3e5e3d1d202dd3,group5), (0x603602ba0007000736c0c7000001f250381867af8ee2e248be2538843e6428d39ba9f94d26fab2de,group6), (0x4dcabb16f764439ccef0f7b7e8dc004db585864f109d8b368a08c009c80805b005000d888d184826,group7), (0xcc800abc5663c10c8a1a33e332e60a9bd98af29467ad902f86228e2aa125c3b72e23def3e8484bb4,group8), (0x1e8e0e00005828256e2f055a6638190004001ba000016,group9), (0x7000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x102ec6c60780151236e0b0300000a0058bb0000000000,group11), (0x6efab13347610948717ed0c558abd70b6850770ae592eabc199cc1200000000000000006400c0000,group13), (0x98030813c0f0452d3c7d4f3ec5f4a9bc243104083f5c6f0f7721c5260b584e1972c18e911341e45,group14), (0xd22b8488920f368daa46d260f6e935d18a5e25d6704e497712258201000e0440002c00002a000000,group15), (0x1d570681901817d017d900b04199b7d169c2293d98c7a2ba147a5e7569e5db989d383b25f3c3bc1,group16), (0x20f483f0172ce33b691621ade02fcb6e0322138cb9e75a946e7a447e82c1b381728004bf65d081d9,group17), (0xe94004800b002c001460021ad734007b75e38c80c02e35ce5811bbdc97036056e3c576cf9f460cac,group18), (0x81800e5709de012c80e902007f00060074922400b001301c4004400d020e06e80959a10498e07a80,group19), (0x53e10002c004c00050c0b8380b0008c8d4b357523e5ddd653af69141ea7050a771a5c987b736ea80,group20), (0x381b00160d8003008001000194180894080346004408002e0c000005c06bd53559c600000010002,group21), (0x31400d43a0002000026b06100b83540406035c1703760,group22), (0x10000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x483403832ee80c008800000000000000000000000000000000000000030000040060000000000000,group24), (0x90ce108ebd000000000000000001e00000ac48000010a,group25), (0xb31278d23b2fad165d14272ea09b0fa02b75e0330400000000000000000000000000000000000000,group27), (0x7ee7521a1a4f633eb2b90680001f6000c00e800f304dc064000440000000023c00019c3b8c3f52f9,group28), (0x65d6438176225118b8d935c8e74d063b8e85616b07b6461b0d596630d50bbdce,group29), (0xdbafd1675ea49e620fda709c0285b14228a309615eb1b1f35b300000000000000000000000000000,group31), (0x7812004ea594ee006ef901de0824f31e1ac06ddc7aa7919ec0f78e068e48e9c39c507451690,group32)] (Packet.add 22 q1896 (Packet.add 4 q1897 (Packet.add 24 q1898 (Packet.add 27 q1900 (Packet.add 21 q1901 (Packet.add 3 q1902 (Packet.add 19 q1903 (partial_zero s)))))))) (by decide +kernel)
lemma q1904 : Good s t1904 := Bundle.recover ready fiveMask_ok wiredM14R21S0 40 (by decide) t1904 p223 (by decide +kernel) (by decide +kernel)
lemma p224 : Good s v224 := Short.verify (d:=stride) hs stream_ok v224 [] (Packet.add 1 q1904 (Packet.add 30 p222 (partial_zero s))) (by decide +kernel)
lemma q1905 : Good s t1905 := Bundle.recover ready fiveMask_ok wiredM14R6S0 30 (by decide) t1905 p107 (by decide +kernel) (by decide +kernel)
lemma q1906 : Good s t1906 := Bundle.recover ready fiveMask_ok wiredM14R21S0 45 (by decide) t1906 p47 (by decide +kernel) (by decide +kernel)
lemma p225 : Good s v225 := Short.verify (d:=stride) hs stream_ok v225 [(0x4ec435a00c70d4b2cf71d0dc38a962be33a99513e2515810ddc5a166486c2e1e000000000000000,packedGroup1), (0x80,packedGroup2), (0x12101e02d4100063401401e810b7800030a1dbd835e212097a139c00002000000000000000000,packedGroup3), (0x56a2cca47e783c01e5f401b80003c003400000000014001420780000000a00020038000006045800,group4), (0x9467b1c252b9758adba957b61714da8e93ca2608f3c874302635479a301eb8014aab989448006ae8,group5), (0x6164092d4002400c80004f400003caa0132996edcac29565fc7423ebba48e2880d85b70542094a69,group6), (0xa4fb7c90e51c617ef75e09211b78000eb544b778166126eafde840020417047208480c95c990377c,group7), (0x8cc0dea234abfa22f6d409b0c2db40dd1a00e0777be6fb8bd6e75a1f585e029130428c94429d94f9,group8), (0x40640f4000683a1d4c8b0353e940160016004e4000003,group9), (0xb800000000000000000000000000000000000000000000000000000000000000000000,group10), (0xd035c95d24b61d29cee0603000006005a5a0000000000,group11), (0x220f632d70a6d51805c028c9d80815eb126cfa52646417600e5240200000000000000006000a0000,group13), (0xca29f0187d54fca54db002954562cd11ec3b9f111c1917a995374f90253c04d7f1708debc21d658,group14), (0xa856cba422cf3ad730734b52dcf9bd2f51a3e54452178bf64fd7ac0300010400003c00001e000000,group15), (0x247021ae05af6e011e082cc8a363bb82fcfb1542cac0c75aad57c7fb538275a2284a65b92d78d0,group16), (0xb50c366acb0a339b198b2d8d7c816b210db2bf0c2895d3e1ba0450e103dbbb416a032257210b8240,group17), (0x46c18b818603f20b8a2026fb90180d86e78c82c07c416a6b077910f941f966282af362a1cba1e962,group18), (0xb6c18a4ed90ac10c02a80741a480060328a9b4003000802e20030182816b014e080cbc04f0d05260,group19), (0x1128607b400180b037c010280182509f5297ae4c5ca3c1e864b02e40293a81060312e420994384e0,group20), (0x55c1204600203d70201c98065c49609d014038802f41107b202038037818d699ae7a000601ec01d6,group21), (0x89000d0a2006180054e50798090195009602681304480,group22), (0x58000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x8070184001c06c400000000000000000000000000000000000000006000260048000000000000,group24), (0xa937d4179d0000000000000000026000017a580000298,group25), (0xf5832d4343263dab1b30e28c83adac802e67b4e904c0000000000000000000000000000000000000,group27), (0x3e402b93c6254000001904000018e003400d0007cf702ea8000640028000023000038a91575c40d4,group28), (0x316b158e63382b5aec79b3b194b58dc079d067e5cda621fa4f0e7be800000275,group29), (0xd612ef2a256eee50c35ec280000001826e57ef97c332000000000000000000000000000000000000,group31), (0xf140000a20000000441302a80919e60c04eea116b01e5a94c0c8280854598ca1d6c2b045c0c,group32)] (Packet.add 7 q1905 (Packet.add 24 q1906 (Packet.add 16 q1900 (Packet.add 27 q1901 (Packet.add 28 q1902 (Packet.add 12 q1903 (Packet.add 13 p223 (partial_zero s)))))))) (by decide +kernel)
lemma q1907 : Good s t1907 := Bundle.recover ready fiveMask_ok wiredM14R21S0 50 (by decide) t1907 p225 (by decide +kernel) (by decide +kernel)
lemma p226 : Good s v226 := Short.verify (d:=stride) hs stream_ok v226 [] (Packet.add 5 q1907 (Packet.add 26 p224 (partial_zero s))) (by decide +kernel)
lemma q1908 : Good s t1908 := Bundle.recover ready fiveMask_ok wiredM14R12S0 10 (by decide) t1908 p103 (by decide +kernel) (by decide +kernel)
lemma q1909 : Good s t1909 := Bundle.recover ready fiveMask_ok wiredM14R21S0 55 (by decide) t1909 p44 (by decide +kernel) (by decide +kernel)
lemma p227 : Good s v227 := Short.verify (d:=stride) hs stream_ok v227 [(0x7415101e01c013079540201cf019a100008b3c20320f4bc414264803c0007400000000000000000,packedGroup3), (0xe03ddf6a7c983204d3d306f00001400300000000003a001f20381000000e0008002c00003407740d,group4), (0x73779f68f034acc0e0793451cd8021e7ab8855ad8bd470233bd75a5a8c09300088ac00b18c8075c5,group5), (0xb6ca003aa004800e00004340000253e8175a5f6e24b96ec6e06335bd86b0bc94d7e189d1056c34b8,group6), (0x81fbd3d500d48ec150f60acf22d400ca5ced6958c3e10928ee02000a7818035c07dc098da87a4696,group7), (0x93010cd70f4678019d06a1de38d5066a31e973679f40ac864b8649686e6899ae49570b716c76dcf4,group8), (0x98c0003400d02ea9f7c30023400017000800266000012,group9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x1145fc60c5d61e7000000000000034000000000000,group11), (0x6f57e65c61b174e0e49cf043c10d2643c05e452eeb4fcad4099281d0000000000000000000000000,group13), (0xa1e44803b5be9aa2d4cf8721200d5d1e1de19fd60828bf17c5cef717c5e411f948bab56f48645253,group14), (0x1daab9d5db21506d0010079bbae8fda686b02aa32728b5829762a80a000c02c0002c00001e000000,group15), (0x20f202a2102cf62002598343b28948b43c1314683f711da34c655bbb8647b48211273a3f2584f8a,group16), (0x75e296b8aa70160d09d8444aa85c14db74465722ebd31c6092189c130247d181ea02475db1e483a3,group17), (0x9e80020013000200600000f4d0a000000f8653b4841d9f548be3ccef7aeaf2b4b290fe7c55ed1060,group18), (0xd2807eda1a11c00001f40700c6000702991394005001a0292001405702d902b60c243e0664b04b40,group19), (0x340068000344050220a0013d02d07dd26652caf26be30e17664a4e2f2e6ce757c34d3c9e0,group20), (0x3c0200280f001603c0048016f6a8060c19017800080b003c088000010044ea47c02e00000098000,group21), (0x8140084ba00030000006050409834b05fa05d41107a40,group22), (0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x783a0b8199d00a06f80000000000000000000000000000000000000002000030003c000000000000,group24), (0xc564427001000000000000000000000000e73c000039d,group25), (0xc000000000000000000000000000000000000000000000000000000000000000000,group26), (0x6ba56577b311d1317a2d0761b07b5b055200a00c9be2654b1e06b002989a02800182400000000000,group28), (0x58c8a1ad597219006629bebb01a06b32033a1acf7f6a1722535c363bcc6f6de40da630c63b737226,group29), (0x6473ce50a3b68d8a54de6615656b5471cc7b69b12edf0c4f5666ca2aba894e612b5edc2aa7e8ce34,group30), (0x4014417b93d3f8c48551cca4a637ad,group31), (0xcf8000640000000013b304f400000000000000000000000000d02a0e80000018c0000000000,group32)] (Packet.add 29 q1908 (Packet.add 2 q1909 (Packet.add 1 q1906 (Packet.add 20 q1900 (Packet.add 30 q1901 (Packet.add 22 q1902 (Packet.add 25 q1903 (Packet.add 15 p223 (Packet.add 9 p225 (partial_zero s)))))))))) (by decide +kernel)
lemma q1910 : Good s t1910 := Bundle.recover ready fiveMask_ok wiredM14R21S1 0 (by decide) t1910 p227 (by decide +kernel) (by decide +kernel)
lemma p228 : Good s v228 := Short.verify (d:=stride) hs stream_ok v228 [] (Packet.add 24 q1910 (Packet.add 7 p226 (partial_zero s))) (by decide +kernel)
lemma q1911 : Good s t1911 := Bundle.recover ready fiveMask_ok wiredM14R3S0 5 (by decide) t1911 p107 (by decide +kernel) (by decide +kernel)
lemma p229 : Good s v229 := Short.verify (d:=stride) hs stream_ok v229 [(0x35ee6a200a848d05cec34c0aef888b209c84abe7c8170259c23ca8e17a765a60bcdc9f080000000,packedGroup1), (0x1b00200,packedGroup2), (0x9283601f40d0132f0700068383280006334a4dc32cd83b15041ae80002400000000000000000,packedGroup3), (0xf51c9372c79036088d1e025800006002000000000014000a00802400001c002a003800000603bc12,group4), (0xcdf89f0517f6a25d5623aa25e023148de3508e52320712287c3df658081b00011e352e9824a03437,group5), (0xcbc01db8005400ea0003d800003cfa01c95364613b227029619aeb9bd3e01aadcbbd50f841e1673,group6), (0xf2c78988776bab72403813dc4e98009f7bdcc3c079b79cbdba21c003f01500a0082015707bb84da4,group7), (0x3c80e95b7321af5ab8af30828cfb5b06199546528a5a7e5f3aca76e182e711e8912ed74c280c2ced,group8), (0xabe40a9c00e000e36682030f668817002c007a4000015,group9), (0x3800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x583c72321d5b10ce8c602806000360031660000000000,group11), (0xa605b8d55666b4ea92a6e208576af834f020226a91ef25f40b2641c00000000000000005c0038000,group13), (0x5d45db007087619a3c08517843c9ea595fea08582ea9ee61b46ba762ec3456e91d06b922c1ab25e7,group14), (0xcd9f5af471bb587196329db930c8ac0b8beb6f88d57bef3ae79f220980000240007000001a000000,group15), (0x56b105c070462ba0021802b1a8fc333a5715f01e9e5e44cbb0b525ea6ca1996810936b82bd88e05,group16), (0x59305d8d862013da1f736129e6c854be3c8b258fb46a00c986f5ed3a02e252402882c9bf29688156,group17), (0x60400280020032006a400575722c00883d0ce4f135c803ee891757d6fb6e0960489083f05532818c,group18), (0xbc0161465c4c0179002d000098800203e9ec6800b000a04ce003c07a803803a0067257042cc024a0,group19), (0x2e000000014000684000200a0000cdc0876d254bc94ce36f24cfe6d8440b3544e373c1cb10d1e0,group20), (0x481b002c06801706c006001307680ba4070256003c1700120280000541e9215e61ce0000003000e,group21), (0xc0c00939800006000183040209834e020a04400b06de0,group22), (0x50000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x381204812068060764000000000000000000000000000000000000000280002e0018000000000000,group24), (0x1aa8de366d000000000000000000a0000016c8000031c,group25), (0x28000000000000000000000000000000000000000000000000000000000000000000,group26), (0xb31278d23b2fad165d14272ea09b0fa02b75e0330400000000000000000000000000000000000000,group27), (0x6dc611d5b72b7b82f8a00759c025dc05bc07981c0669218247002409d064043c0501dc3b8c3f52f9,group28), (0x82877542ebd192c0202d1df73c3ca4d56a89966524d61361f06ac9800a1dc463eb08038e0f29a5ea,group29), (0x49575abf6a092927a2874cae1b908fd368d09045df26c958814f371469fef2d9d0e435ddec72d8af,group30), (0xe522ba80d81862716ed8518103803d969bce5e645806838e0882e389eb624ea9f62e55f7b7489c2,group31), (0x60c0006801ad2b30707506b60d03745127d07b63201ef948001322090e48e9f4ac507456627,group32)] (Packet.add 17 q1911 (Packet.add 14 q1908 (Packet.add 28 q1898 (Packet.add 6 q1900 (Packet.add 29 q1901 (Packet.add 11 q1902 (Packet.add 18 q1903 (Packet.add 20 p223 (Packet.add 18 p225 (Packet.add 3 p227 (partial_zero s))))))))))) (by decide +kernel)
lemma q1912 : Good s t1912 := Bundle.recover ready fiveMask_ok wiredM14R21S1 5 (by decide) t1912 p229 (by decide +kernel) (by decide +kernel)
lemma p230 : Good s v230 := Short.verify (d:=stride) hs stream_ok v230 [] (Packet.add 9 q1912 (Packet.add 22 p228 (partial_zero s))) (by decide +kernel)
lemma q1913 : Good s t1913 := Bundle.recover ready fiveMask_ok wiredM14R12S0 15 (by decide) t1913 p102 (by decide +kernel) (by decide +kernel)
lemma q1914 : Good s t1914 := Bundle.recover ready fiveMask_ok wiredM14R21S1 10 (by decide) t1914 p43 (by decide +kernel) (by decide +kernel)
lemma p231 : Good s v231 := Short.verify (d:=stride) hs stream_ok v231 [(0x640818380408150065d054033811ba8000f653364004bbd222c6633f00002800000000000000000,packedGroup3), (0x55c8e4b0b0a0320bdcd400d40000e004c0000000002e000840d0320000140020003000003c0a3c0b,group4), (0xd8b0d5a7d2a3db07ab0c44ede5038623664dd02de1d886a733a214bdb81d300167a66008b7400c97,group5), (0x3ab0033480044003800010800002cc3830394f173a32d9e4fb78146860f7b863e0e165d187b62903,group6), (0xbca1994233564eb54f230427c514006bb8da501b7b6e164a87070005cc0f047803d413e063d73849,group7), (0x90814d32c945dd48be2fc6d5698c2733f0878874e199e72977cb60c5fa4713fdcaf32db6cca0bd1c,group8), (0xca5400580048378c2103000910000000160016600000e,group9), (0x1000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x2de290f441400000000000000000048000000000000,group11), (0x9abbe5a001a25cb037db5012347039656768a35805c25264162a0020000000000000000000000000,group13), (0xb760db026aabfbcf53254f1c7a77813c9a01ca0a8f504167b633e522f6818ccae15c82b2ec783c00,group14), (0x8a6f30c765ced40e3c72aa09552f1c1e5dc90f39c4e392bb065a0800800500c00054000002000000,group15), (0x417401268022bb581d2600364f8c01ef261add4897809e2254decfaf51b0ea509d42b9120e6a38e,group16), (0x185b45990fde861c67bc1b67a7bad91a71c15695224a88ac4f04f4ac01a6bb00b5825ed3c96081a1,group17), (0x2780050002000c004a200194a708000001e146e17c26ce32f888698a8f58938697184bc055341f00,group18), (0xe801722c255901e301e201c125001d0372b10000a801701ba003406b83af06e601d22d026f002820,group19), (0x2e002c0001b0010060b001e90a617c4059d2769b9b269345d3c436ada2b5fa67facff2640,group20), (0x180800340a001306c006001c42b80b3c1a0790007818000c0b000004c16d55eb4cb600000018000,group21), (0xf4800f5720002c00033506e6058087019e01b41703ae0,group22), (0xa0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xb822090135503806580000000000000000000000000000000000000003200012005c000000000000,group24), (0xf5e50c07c900000000000000000260000138200000346,group25), (0x2a000000000000000000000000000000000000000000000000000000000000000000,group26), (0xbf200d2a200c0fe2c11c0133105ef1052002701d30a456becc06ec0d55dd05000d03400000000000,group28), (0xbe9c4d5c8a97179050be0829344d289fb75e202e053376afba7eec8141a7956af4226fea36992877,group29), (0x5b5452a05a7f6b646eac5d88f277a8926a97f7cd144d9b53af5c447dc91082b2178de51128c6d1a8,group30), (0x6808e3b0b4e98ab84c8d504245fb1e,group31), (0x78c000180000000029be04de00000000000000000000000000282a090000000f90000000000,group32)] (Packet.add 26 q1913 (Packet.add 5 q1914 (Packet.add 21 q1909 (Packet.add 3 q1906 (Packet.add 14 q1900 (Packet.add 29 q1901 (Packet.add 23 q1902 (Packet.add 18 q1903 (Packet.add 11 p223 (Packet.add 28 p227 (Packet.add 7 p229 (partial_zero s)))))))))))) (by decide +kernel)
lemma q1915 : Good s t1915 := Bundle.recover ready fiveMask_ok wiredM14R21S1 15 (by decide) t1915 p231 (by decide +kernel) (by decide +kernel)
lemma p232 : Good s v232 := Short.verify (d:=stride) hs stream_ok v232 [] (Packet.add 13 q1915 (Packet.add 18 p230 (partial_zero s))) (by decide +kernel)
lemma q1916 : Good s t1916 := Bundle.recover ready fiveMask_ok wiredM14R0S0 5 (by decide) t1916 p107 (by decide +kernel) (by decide +kernel)
lemma p233 : Good s v233 := Short.verify (d:=stride) hs stream_ok v233 [(0x3ba56b4206727221e06659e5110000daea957c0d360050dc1720a1bef8a55e6f221fd625a000000,packedGroup1), (0x1700260,packedGroup2), (0x4400702c055819004b302006c826700000dbab77f446cb604a75847c80001c00000000000000000,packedGroup3), (0x919438242e082408389c06560002e003000000000016002780b01600001c0012003400002a0c6400,group4), (0xf070d0a41481d0f53477991a00375c45c62b2f3da3ca7525bd9dced5240928009139f8e5c4c054a1,group5), (0xa85e0e92600500006740b9c00002ea5805e7cbcd022a7de6b7f5c4e0b6508efc89623716fd8ec889,group6), (0x514c237781d13133015922ac775c0003f67023c3aeca066a49584005600d051c08080bada95096ef,group7), (0xa781d3a58a6d6627977558e4918ccfa170a130f0cb1080d15d9f67c651d142eec1dfa6a0500458f2,group8), (0x96fc0a8000a8237a94c4012384201900080018a00001d,group9), (0xc000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xe032422ee4ae8b4a07809816000260004a00000000000,group11), (0x2a7dccef054229993eed0d3b5aa86a528ae87050651aa8041ac6c0b00000000000000003800c0000,group13), (0x170f0302f85d73e58f85dc6cfaeedd7d2fd1d92d0148d33d90091537d387f5b12d131e9d8ac591f0,group14), (0x34cb6098086dbd36bb9bbfa8c6621e16a7d5c726bf97bc11e0444206801a02800000000036000000,group15), (0x10de0035a070c118033c839a2060ead3193170b07681121b4888e3489469bce5da15958196db82f,group16), (0x4c538e46e239d5cd108b7e1ccaa905e4063b8f10b4c4360f184cfb5101c23a80c301d243a27880cd,group17), (0xe5400080030026003060030f4b700098a8c6b85e1a587af838f3e7988262c3dea031f7de8c6c6af6,group18), (0x1040f7dd50a0c0c4016503817f000903a6faf0003801505ac00141308347065e059e4201cf301520,group19), (0xeb52a001a0038000226020080b0012d70d21365dd20768f55d89cfa3a16a569debc141552e2366e0,group20), (0x2c0c00200000070400080015070e088c0c016a00080d002e010000024075eab8b412000000b800c,group21), (0xec800c864000200000c502460201e4062a03bc0407100,group22), (0xe8000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x1001000cb8060b7800000000000000000000000000000000000000030000260004000000000000,group24), (0x20abbb37a9000000000000000002e00001abb4000032d,group25), (0x36000000000000000000000000000000000000000000000000000000000000000000,group26), (0xf5832d4343263dab1b30e28c83adac802e67b4e904c0000000000000000000000000000000000000,group27), (0x1d531e058b8a4916d8660454d0140d04f201140de19c57d9eb06de0cee5804300e81ea91575c40d4,group28), (0x1f64ee8dc4096ea079cf49bbc8f51193145d0da161adaa03d4d0c8d1a01308c7d95f7491d549d14f,group29), (0xbf882170fd3636fe476bbbdc67631c0c3703619e3b6aa7a306bb4e988799c9153368c23b90bf23dc,group30), (0x806572635c3f8652cf58a2eed9cbaff300df23929fa6537390201d24ac48c5457cd1de24e6ebb2cc,group31), (0x2780002f1c570db0213b020a0db24d1b44a00a2226af9ad0007f8606d4598c9126c2b04242b,group32)] (Packet.add 2 q1916 (Packet.add 29 q1913 (Packet.add 22 q1909 (Packet.add 11 q1906 (Packet.add 15 q1897 (Packet.add 28 q1898 (Packet.add 14 q1900 (Packet.add 12 q1901 (Packet.add 26 q1902 (Packet.add 20 q1903 (Packet.add 11 p223 (Packet.add 30 p225 (Packet.add 11 p227 (Packet.add 25 p229 (Packet.add 12 p231 (partial_zero s)))))))))))))))) (by decide +kernel)
lemma q1917 : Good s t1917 := Bundle.recover ready fiveMask_ok wiredM14R21S1 20 (by decide) t1917 p233 (by decide +kernel) (by decide +kernel)
lemma q1918 : Good s t1918 := shift hs t1918 35468083200 0xd0c0074e50003000f930057d7000e000fad00583a0019000fed00585e001300232b0031a5001a001f03003202001a001f5f003204001500239d003333001a001fa20032ea000100235a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1919 : Good s t1919 := shift hs t1919 35468083201 0xfed0074e50003001f5f0057d7000e001fa200583a001900235a00585e001300395a0031a5001a00363f003202001a00396a00320400150039b8003333001a0039b30032ea0001003d5c0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1920 : Good s t1920 := shift hs t1920 35468083232 0xfad0074e50003001f030057d7000e00239d00583a0019001fa200585e00130039630031a5001a00397b003202001a00363f0032040015003d68003333001a0039b80032ea00010039b30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1921 : Good s t1921 := shift hs t1921 35468083200 0xd0c0074e50008000f930057d70005000fb20057fa001c000fad00583a0009000fed00585e001200250800323f0015002692003192000a0023e7003290000f001fc90031f40018001f03003202000d001f5f003204001a0023860032a90007001f0600321e0005001f5b003248000200239d0033330016001fa20032ea000d00235a0033b6000d003cef0016ab00180039630012d8001700395a00130d000f00397b0017b8000900363f0013d1001300396a0017f600130039690017f4001b0036390013bb00130039520018260014003d6800235e00050039b8001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1922 : Good s t1922 := shift hs t1922 35468084224 0xfb20074e50003001fc90057d7000e001f0600583a0019001f5b00585e0013003d470031a5001a003628003202001a00362a0032040015003969003333001a0036390032ea00010039520033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1923 : Good s t1923 := shift hs t1923 35468083200 0xd0c0074e5000200132a0057e4001c000f930057d70004000fb20057fa001b000fad00583a0016000fed00585e000d00162600349f001500250800323f000a0029740031ac000a00269200319200150023330031a600180023810031db00050023da0031f900020023e70032900013001fc90031f40009001f030032020018001f5f00320400110023860032a90014001f0600321e0002001f5b003248000c00239d0033330006001fa20032ea000b00235a0033b6000b003cef0016ab0007003d470016fc0018003d5f001a5b001b0039c00015e20013003d69001a89001400362800139a001800362a001397001100397b0017b8000e00363f0013d1000b00396a0017f6000b0039690017f4001c0036390013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p234 : Good s v234 := Short.verify (d:=stride) hs stream_ok v234 [] (Packet.add 6 q1917 (Packet.add 25 p232 (Packet.add 27 q1919 (Packet.add 10 q1920 (Packet.add 26 q1921 (Packet.add 30 q1922 (Packet.add 9 q1923 (partial_zero s)))))))) (by decide +kernel)
lemma q1924 : Good s t1924 := Bundle.recover ready fiveMask_ok wiredM14R12S0 20 (by decide) t1924 p101 (by decide +kernel) (by decide +kernel)
lemma q1925 : Good s t1925 := Bundle.recover ready fiveMask_ok wiredM14R21S1 25 (by decide) t1925 p42 (by decide +kernel) (by decide +kernel)
lemma q1926 : Good s t1926 := shift hs t1926 1108344833 0xf700074e500030012590057d7000e00130300583a00190016bf00585e00130027a40031a5001a0023de003202001a0027650032040015002827003333001a0027f60032ea0001002b4b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1927 : Good s t1927 := shift hs t1927 1108344864 0xf440074e500030012900057d7000e00172300583a001900130300585e00130027760031a5001a0027d9003202001a0023de0032040015002b90003333001a0028270032ea00010027f60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1928 : Good s t1928 := shift hs t1928 1108344832 0xf590074e50008000e940057d70005000eb60057fa001c000f4400583a0009000f7000585e0012000fad00323f00150017c1003192000a00162d003290000f00120b0031f40018001290003202000d001259003204001a0016120032a9000700124200321e000500126e003248000200172300333300160013030032ea000d0016bf0033b6000d002af40016ab00180027760012d800170027a400130d000f0027d90017b800090023de0013d100130027650017f600130027c40017f4001b0023fa0013bb00130027a30018260014002b9000235e0005002827001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1929 : Good s t1929 := shift hs t1929 1108344832 0x135100587b0010000e940057d7000a000eb60057fa0018000f4400583a0017000f7000585e000a000d0b00349f0007000fad00323f0012001c640031ac001d0017db0031a800030017c100319200120018000031cd00090018050031ba001200165e0031a600180016750031a5000d0016ed0031db00190016ec0031f9000200162d003290001e00120b0031f4000f001290003202001600125900320400100016120032a9000300124200321e000d00126e003248001800172300333300080013030032ea000d0016bf0033b6001d002af40016ab00060027a900127c00030027700012fc00060027760012d800120027a400130d0017002b8a001a5b00090028000015e2001b002b3f001a8900020023de0013d100020027650017f6000b0027c40017f400010023fa0013bb00030027a3001826000b002b9000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1930 : Good s t1930 := shift hs t1930 1108345856 0xeb60074e5000300120b0057d7000e00124200583a001900126e00585e0013002b610031a5001a002351003202001a00235400320400150027c4003333001a0023fa0032ea00010027a30033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma q1931 : Good s t1931 := shift hs t1931 1108344832 0xf590074e5000200122a0057e4001c000e940057d70004000eb60057fa001b000f4400583a0016000f7000585e000d000d0b00349f0015000fad00323f000a001c640031ac000a0017c1003192001500165e0031a600180016ed0031db00050016ec0031f9000200162d003290001300120b0031f40009001290003202001800125900320400110016120032a9001400124200321e000200126e003248000c00172300333300060013030032ea000b0016bf0033b6000b002af40016ab0007002b610016fc0018002b8a001a5b001b0028000015e20013002b3f001a89001400235100139a001800235400139700110027d90017b8000e0023de0013d1000b0027650017f6000b0027c40017f4001c0023fa0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p235 : Good s v235 := Short.verify (d:=stride) hs stream_ok v235 [(0x6c0ca00a001818056b905c14e0009b0000679c5ea28005fb498ebed500004000000000000000000,packedGroup3), (0x119a80f175b8200e34f4059400032000800000000034006ec0a80a00000d002c0024000028022402,group4), (0xd8911c8b6da92c31ca99c4aaae6d470ad14c3fbe32cd31650211c3d06415a0011b855927ab1057b5,group5), (0x82fc06e5e00240000000a1000001c43017698317cc084efa63983afa12f18c233c6abd0e16562fa1,group6), (0xcbd1087b0c0ab1b667a1189e14400ccb16c57155d28d3d7cd05c001f00902d00660117b68746c1e,group7), (0x70009f611c2b90fd707351f82e15dc5f13c36a036c1641bd918ef48434512f5a3260219eb7eece36,group8), (0xc82e001400c8149c5784002d700003001e0002e000007,group9), (0xc800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x2fe4cf1bde8eb8f1800000000000070000000000000,group11), (0xf359a48625431ca825bbec14c34d27da5186f5b6f45156f81a828080000000000000000000000000,group13), (0x82a6e700e968da7edcfe14139e20f31026f79f397d9e8c58d8c4e2cf3e9606eab109a4e091370139,group14), (0x816bd76685302437d7bb8d12f4c0614465798fd58d939e07374ab80f000d04c0001c000018000000,group15), (0x39a605d6606b678022b8804e617cab128af24c03f818ceaf135d736f6cf63eab4cddcea8f3a7a06,group16), (0x2c0b1c8efaa6274e17ae1175def0cedc3847b3328c77d5bd7e8a41e9031c46816303935c15c80175,group17), (0xe60008000300180003c0037658b400002777a73eec9f48cb856b0160b6941996f9f7923b67794820,group18), (0x5301e9be678b0022830704002e8001068d6040007000300bc00780be82c6039a03a7ac0108000040,group19), (0x1000480006040382c0880050a67c6ea8a71e6bbd4e379023f4b60d6130e52166ce6cc0d60,group20), (0x480f001c06801204c002000da6d801281b06a000040000100a80000141cb76c9e67200000088000,group21), (0x71400668a000240001d405520583db06e80af41a07460,group22), (0x28000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x800a0100d9281e066c0000000000000000000000000000000000000003800008004c000000000000,group24), (0xa928e4df13000000000000000001e00000af640000384,group25), (0x2a000000000000000000000000000000000000000000000000000000000000000000,group26), (0xa040c8eb96f543c9ee810673101df103e005f00c996b9b92cc00ac0c55dd02c00d03000000000000,group28), (0xbe9c4d5c8a97179047ba87792b7b9963fb245071e2c877e2af0d15e557acefb1b44c0bc9ab536bc8,group29), (0x5b5452a05a7f6b646eac5d88f277a8926a97f7cd144d9b53af5c447dc91082b2178de51128c6d1a8,group30), (0xe808e3b0b4e98ab84c8d504245fb1e,group31), (0x9d000078000000001cd6024a00000000000000000000000000b0280b0000001630000000000,group32)] (Packet.join (Packet.add 29 q1924 (Packet.add 2 q1925 (Packet.add 23 q1914 (Packet.add 18 q1909 (Packet.add 16 q1906 (Packet.add 10 q1900 (Packet.add 18 q1901 (Packet.add 22 q1902 (Packet.add 27 q1903 (Packet.add 1 p223 (Packet.add 25 p225 (Packet.add 14 p227 (Packet.add 6 p229 (Packet.add 19 p231 (Packet.add 23 p233 (Packet.add 13 q1926 (partial_zero s))))))))))))))))) (Packet.add 19 q1927 (Packet.add 26 q1928 (Packet.add 20 q1929 (Packet.add 3 q1930 (Packet.add 29 q1931 (partial_zero s))))))) (by decide +kernel)
lemma q1932 : Good s t1932 := Bundle.recover ready fiveMask_ok wiredM14R21S1 30 (by decide) t1932 p235 (by decide +kernel) (by decide +kernel)
lemma p236 : Good s v236 := Short.verify (d:=stride) hs stream_ok v236 [] (Packet.add 13 q1932 (Packet.add 18 p234 (partial_zero s))) (by decide +kernel)
lemma q1933 : Good s t1933 := Bundle.recover ready fiveMask_ok wiredM14R12S0 25 (by decide) t1933 p100 (by decide +kernel) (by decide +kernel)
lemma q1934 : Good s t1934 := Bundle.recover ready fiveMask_ok wiredM14R21S1 35 (by decide) t1934 p41 (by decide +kernel) (by decide +kernel)
lemma p237 : Good s v237 := Short.verify (d:=stride) hs stream_ok v237 [(0x81820060b64100280106c08883660000078b056a2ba9774a2153bcb00002800000000000000000,packedGroup3), (0x907344559a80060ef9e605e400002006800000000022000f602000000003003600040000080be009,group4), (0x60cda11d3bf647ef5c040aaa64307abf465b3d5c05acf31b5b748f1b0003200195ccec2193d00aa9,group5), (0x5b7207e9e002400a80009440000292b02cac86aec401828380a5e6485c0f8ec13096b12090cc9778,group6), (0xe87bd785fd7a4d604e32dc62f95c00bdb0815f3c929e5ea54b00c00cf017007808b005e2ee349919,group7), (0xde8114003e255304748f374be0e5dc452da702d2a86e2992b7e11790972716acb77386e2a4b05fb3,group8), (0xd76a0044005834932999001cc000190018001b8000003,group9), (0x5000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x4f5681703e4fd2ac00000000000054000000000000,group11), (0xb5d13bf0e885b747b4eaa01911a0c676b1875687e406320129901b0000000000000000000000000,group13), (0x6b6f1600ab04fc01a59add340db015254975a7538ced3211719eddbd02e7cbcdbc08d99cd3c28a9c,group14), (0x137701db5ddc01127253124815e9dcbc5e879513af1d5cdb23393a05800203400070000004000000,group15), (0x164c02c42030b7283dc3838fdc445f486c19d2d6e98c72aa4ef35b01d481321330c61a5220a3a89,group16), (0x313867e34fd05a65acf3a73d30d10088d6e7bd5244d3d7a9b1c1a86302442ec0a4008146ea6c0000,group17), (0xcc000f0009001a00552007689f3800003207bbab09d382ddef809a8cabc73a532018db84a0d431a0,group18), (0x9f815756c843c0d1008801007d801e06b83628000001d05a2005802b03420402083c4a0487d07380,group19), (0xa00540006720800c0880163316ac1d50c057a687a7144bc22eb3bfbc09ae12c77c803160,group20), (0x40b003408001303c00c80034d240c740d017a001017001a0100000380d6822749a2000000f0000,group21), (0x6d80005aa0001c00015305020d018506bc011819070a0,group22), (0x78000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x602e0301bbd82407800000000000000000000000000000000000000000e000320060000000000000,group24), (0x856738b05b000000000000000003200001262800002e3,group25), (0x20000000000000000000000000000000000000000000000000000000000000000000,group26), (0x7bdb3b3a7cf6a07e1ab04eca008ea00700a2c06ab066e4852048408c2bc01400402000000000000,group28), (0x9a2a644ccfdac3601b2323db797b247ede86dcf021aca3492ddc9f162b3dd2b7d156c924a326d036,group29), (0x91f7bb0683f20266612088c73738cdf61d3f1c41a93617b870a87aced98c3ed13d0f719bd22788c,group30), (0xb80d5d4afee26e1c34c47c6260b8ae,group31), (0x54800014000000001f71063c00000000000000000000000000c00c0580000037b0000000000,group32)] (Packet.join (Packet.add 24 q1933 (Packet.add 7 q1934 (Packet.add 12 q1925 (Packet.add 19 q1914 (Packet.add 17 q1909 (Packet.add 29 q1906 (Packet.add 14 q1901 (Packet.add 16 q1902 (Packet.add 16 q1903 (Packet.add 29 p223 (Packet.add 6 p225 (Packet.add 2 p227 (Packet.add 18 p229 (Packet.add 18 p231 (Packet.add 29 p233 (Packet.add 18 q1926 (partial_zero s))))))))))))))))) (Packet.add 11 q1927 (Packet.add 22 q1928 (Packet.add 5 q1929 (Packet.add 3 q1930 (Packet.add 29 q1931 (Packet.add 30 p235 (partial_zero s)))))))) (by decide +kernel)
lemma q1935 : Good s t1935 := Bundle.recover ready fiveMask_ok wiredM14R21S1 40 (by decide) t1935 p237 (by decide +kernel) (by decide +kernel)
lemma p238 : Good s v238 := Short.verify (d:=stride) hs stream_ok v238 [] (Packet.add 2 q1935 (Packet.add 29 p236 (partial_zero s))) (by decide +kernel)
lemma q1936 : Good s t1936 := Bundle.recover ready fiveMask_ok wiredM14R12S0 30 (by decide) t1936 p99 (by decide +kernel) (by decide +kernel)
def cells33 : List ℕ := [rawCell2112, rawCell2113, rawCell2114, rawCell2115, rawCell2116, rawCell2117, rawCell2118, rawCell2119, rawCell2120, rawCell2121, rawCell2122, rawCell2123, rawCell2124, rawCell2125, rawCell2126, rawCell2127, rawCell2128, rawCell2129, rawCell2130, rawCell2131, rawCell2132, rawCell2133, rawCell2134, rawCell2135, rawCell2136, rawCell2137, rawCell2138, rawCell2139, rawCell2140, rawCell2141, rawCell2142, rawCell2143, rawCell2144, rawCell2145, rawCell2146, rawCell2147, rawCell2148, rawCell2149, rawCell2150, rawCell2151, rawCell2152, rawCell2153, rawCell2154, rawCell2155, rawCell2156, rawCell2157, rawCell2158, rawCell2159, rawCell2160, rawCell2161, rawCell2162, rawCell2163, rawCell2164, rawCell2165, rawCell2166, rawCell2167, rawCell2168, rawCell2169, rawCell2170, rawCell2171, rawCell2172, rawCell2173, rawCell2174, rawCell2175]
def group33 : Short.Bucket s stream stride := ⟨cells33,by decide +kernel,directPush (x:=rawCell2112) (by decide +kernel) q1890 (directPush (x:=rawCell2113) (by decide +kernel) q1891 (directPush (x:=rawCell2114) (by decide +kernel) q1892 (directPush (x:=rawCell2115) (by decide +kernel) q1893 (directPush (x:=rawCell2116) (by decide +kernel) q1894 (directPush (x:=rawCell2117) (by decide +kernel) q1895 (directPush (x:=rawCell2118) (by decide +kernel) p222 (directPush (x:=rawCell2119) (by decide +kernel) q1896 (directPush (x:=rawCell2120) (by decide +kernel) q1897 (directPush (x:=rawCell2121) (by decide +kernel) q1898 (directPush (x:=rawCell2122) (by decide +kernel) q1899 (directPush (x:=rawCell2123) (by decide +kernel) q1900 (directPush (x:=rawCell2124) (by decide +kernel) q1901 (directPush (x:=rawCell2125) (by decide +kernel) q1902 (directPush (x:=rawCell2126) (by decide +kernel) q1903 (directPush (x:=rawCell2127) (by decide +kernel) p223 (directPush (x:=rawCell2128) (by decide +kernel) q1904 (directPush (x:=rawCell2129) (by decide +kernel) p224 (directPush (x:=rawCell2130) (by decide +kernel) q1905 (directPush (x:=rawCell2131) (by decide +kernel) q1906 (directPush (x:=rawCell2132) (by decide +kernel) p225 (directPush (x:=rawCell2133) (by decide +kernel) q1907 (directPush (x:=rawCell2134) (by decide +kernel) p226 (directPush (x:=rawCell2135) (by decide +kernel) q1908 (directPush (x:=rawCell2136) (by decide +kernel) q1909 (directPush (x:=rawCell2137) (by decide +kernel) p227 (directPush (x:=rawCell2138) (by decide +kernel) q1910 (directPush (x:=rawCell2139) (by decide +kernel) p228 (directPush (x:=rawCell2140) (by decide +kernel) q1911 (directPush (x:=rawCell2141) (by decide +kernel) p229 (directPush (x:=rawCell2142) (by decide +kernel) q1912 (directPush (x:=rawCell2143) (by decide +kernel) p230 (directPush (x:=rawCell2144) (by decide +kernel) q1913 (directPush (x:=rawCell2145) (by decide +kernel) q1914 (directPush (x:=rawCell2146) (by decide +kernel) p231 (directPush (x:=rawCell2147) (by decide +kernel) q1915 (directPush (x:=rawCell2148) (by decide +kernel) p232 (directPush (x:=rawCell2149) (by decide +kernel) q1916 (directPush (x:=rawCell2150) (by decide +kernel) p233 (directPush (x:=rawCell2151) (by decide +kernel) q1917 (directPush (x:=rawCell2152) (by decide +kernel) q1918 (directPush (x:=rawCell2153) (by decide +kernel) q1919 (directPush (x:=rawCell2154) (by decide +kernel) q1920 (directPush (x:=rawCell2155) (by decide +kernel) q1921 (directPush (x:=rawCell2156) (by decide +kernel) q1922 (directPush (x:=rawCell2157) (by decide +kernel) q1923 (directPush (x:=rawCell2158) (by decide +kernel) p234 (directPush (x:=rawCell2159) (by decide +kernel) q1924 (directPush (x:=rawCell2160) (by decide +kernel) q1925 (directPush (x:=rawCell2161) (by decide +kernel) q1926 (directPush (x:=rawCell2162) (by decide +kernel) q1927 (directPush (x:=rawCell2163) (by decide +kernel) q1928 (directPush (x:=rawCell2164) (by decide +kernel) q1929 (directPush (x:=rawCell2165) (by decide +kernel) q1930 (directPush (x:=rawCell2166) (by decide +kernel) q1931 (directPush (x:=rawCell2167) (by decide +kernel) p235 (directPush (x:=rawCell2168) (by decide +kernel) q1932 (directPush (x:=rawCell2169) (by decide +kernel) p236 (directPush (x:=rawCell2170) (by decide +kernel) q1933 (directPush (x:=rawCell2171) (by decide +kernel) q1934 (directPush (x:=rawCell2172) (by decide +kernel) p237 (directPush (x:=rawCell2173) (by decide +kernel) q1935 (directPush (x:=rawCell2174) (by decide +kernel) p238 (directPush (x:=rawCell2175) (by decide +kernel) q1936 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
lemma q1937 : Good s t1937 := Bundle.recover ready fiveMask_ok wiredM14R21S1 45 (by decide) t1937 p39 (by decide +kernel) (by decide +kernel)
lemma q1938 : Good s t1938 := shift hs t1938 34363932672 0x24bb0074e50003002e390057d7000e00303700583a001900303e00585e001300500d0031a5001a004846003202001a0048760032040015004e41003333001a00497a0032ea0001004de60033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p239 : Good s v239 := Short.verify (d:=stride) hs stream_ok v239 [(0x3c0830040270070006c02403682a678000a15c1833d74b4e048482ae00006800000000000000000,packedGroup3), (0x2f292de1ea080804daae049c00030006c0000000003a005420901e0000120038001400002e039403,group4), (0x4647715e2b91f9a0b1083f3729d04946df246ab8c732641ed7a214b80813580016f22c4aee502d73,group5), (0x55aa01a80000400e00004c800000b658204e8b249450cdd4486db86ca3c1aa3346414ff440d72f3c,group6), (0xd56391d93c7db9877a60af6ed3dc00c6d5ad39c74d16d6b8d500c0086c1e0184049c16895e5deeea,group7), (0xe901e44bd7319f623961cac07a8a4c36013785506bd5a169e27dc94372727198d3759417b12711e8,group8), (0xc4620070003034276c7e0022e000170012001ee000012,group9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x3a256b4651ea2a58a00000000000060000000000000,group11), (0xd7712f544d1ac955d9754afa43ed179d4e60c77048e28b0813b080d0000000000000000000000000,group13), (0x82da818203819ebb5ef445e5a4f56b85734452ae76e65c3206446e6a726fcd9002bad208352d8997,group14), (0x2b3a4cc6dc0c1e40f8da5977d1f4234ebd62dc55f14d03f291f09602801200c00020000018000000,group15), (0x6d62066f8034f6a810880136282433afcae79cdc51814ac8d1afd186a4562657ee32e44b95822ee,group16), (0x29f6f52d30b5462c2b4a0ec07a09b6c1b07664a28f21199e2b17680a8237b701c0022b6e0deb0087,group17), (0x14001001b002e00546003b6847800001ee61b05a58d471f8e0b1b006b43cb9afae66bd8cdbbee60,group18), (0x6941acc21537000d01fb01813180160446ca08007001c06d600001e401ab04dc0a134f0137d01520,group19), (0x2c00180004d20601e0c0015610374a0ce7b03ed8d39f296feeb93c4ec309e7a4ce92879e0,group20), (0x640f000a03801300c00b00132ef80730120218006404001209000001419641e3446c00000008000,group21), (0x7a00075ee0003a00000f05dc0e81ec049c0d881903b80,group22), (0x38000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x680605026c90200678000000000000000000000000000000000000000180000e0028000000000000,group24), (0x122f19e84f00000000000000000320000113d400002b4,group25), (0x12000000000000000000000000000000000000000000000000000000000000000000,group26), (0xd011d7752a44cc0484890731905f9900ba0b30099e95b568ae018a0124c805800a02600000000000,group28), (0xd0cfa05f6ab25802ab53b58729bc7de06d2ea202539ed8106cd3daa520649106c2943f6eb9c2808,group29), (0x92acb5faf412125f412e915e27a11eae93a1208abe4f82b502966e3857ddedb1b14c4bbbdae5355e,group30), (0x781e61b96d41d72ec5eab6f6f91384,group31), (0xc4c0004c000000003e2a042e00000000000000000000000000702e0b8000000580000000000,group32), (0x7800a30000c0b91b1e7900000000000100002940001600011900017c800006e6c800000000000000,group33)] (Packet.add 16 q1937 (Packet.add 8 q1938 (partial_zero s))) (by decide +kernel)
lemma q1939 : Good s t1939 := Bundle.recover ready fiveMask_ok wiredM14R21S1 50 (by decide) t1939 p239 (by decide +kernel) (by decide +kernel)
lemma p240 : Good s v240 := Short.verify (d:=stride) hs stream_ok v240 [(0x5800000000000000000000000000000000000000000000000000000000000000000000000000000,group33)] (Packet.add 9 q1939 (partial_zero s)) (by decide +kernel)
lemma q1940 : Good s t1940 := Bundle.recover ready fiveMask_ok wiredM14R9S0 35 (by decide) t1940 p106 (by decide +kernel) (by decide +kernel)
lemma p241 : Good s v241 := Short.verify (d:=stride) hs stream_ok v241 [(0x5e1bd55802eead4e2937fa370702da2eb6ac67478f9ca8000000000000000000000000000000000,packedGroup1), (0x120,packedGroup2), (0x44061012099819026150280080256d00002935827119bbe12d6b154d00000000000000000000000,packedGroup3), (0xcf99a6660f881402b862046400026001c000000000280036c0b038000013000e003000003a01841c,group4), (0x3ad4a4559006bdda220bb6d8da5afeba60489d4f1b7329ddfccab86bb815200154d679d72fb07334,group5), (0xcd740f12c00740098000184000024a701f79ecc9a7992b4a84211845ac6b13f2cf748536d61f4319,group6), (0xaa541224eeae699a8e03c218a16000bf5cf14d1a4949835adcb3000d580704b208341bd1712059d3,group7), (0xa4008b0abb8f0c3cbb4eb96cde50d62447c7aeab2a593b4e74f413131e0eb0a74521482d35128cd,group8), (0xc3d6056800c8015a533003ac6b8c1c002c004c4000007,group9), (0x4000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xf841b2d7181ec2040e03200012007b010000000000,group11), (0x38900995654e134e6deda43a436ce5ddf43a032714faad9406704110000000000000000700018000,group13), (0x891dcd805647536513132de4f0265384b4d3681edaa094c32ca5d099946f5c29dab55837aa0e1044,group14), (0x970e44d72968c61ca96c9540a61f3c15e3d42eddd85363a11719560900010480004000000a000000,group15), (0x71660213806881280d9b8326c5f38dc07d3d7ce4e7d829801987c6669cb28dcfa61cb719e1b51c5,group16), (0xce2ab1d221c7aa984858c9692bc71cd99642c4e75c4f2757c446290200fe3b80f6832e7ace1a00a8,group17), (0x4200348195072600476044817a9c195ec689fb723271db6512c99522039b948c0747b6acd987cd1e,group18), (0xbe81b9c88ec180de82590080eb801301c0f7c000a000e0052004819f03b0003c0928d606a4702120,group19), (0x10a0ed81a073a0481405013493fa034a5b92ce404a16063080f94a5d60acd8ed6da80a8080,group20), (0x29c00014401038b0340b30187d3b002cc1206e808b00000d60f00e0cf81b914dc7d7200001a50240,group21), (0x838009ca40056c00499a05f00480c401e607880404f00,group22), (0x40000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xd8100502b170240d0000000000000000000000000000000000000000010000060030000000000000,group24), (0x533de61cce000000000000000001200000803c0000167,group25), (0x10000000000000000000000000000000000000000000000000000000000000000000,group26), (0x9c19e118458a66282aa6d6d43b20343038ac86cf02c0000000000000000000000000000000000000,group27), (0xf01cc4b10272b40464f70396500725071804d406be00f3102900020c234e02d202039bf750449957,group28), (0xc934326477ed60b010942287b705eded8d4af57934b61ab3080447c1d7419016dad10477a426f00e,group29), (0x80afbd9a249b90137109804731b9c6ef91e9b8e28968b0bdd38162de74cc65d789aa7b88de913c46,group30), (0xb9b426849764a58b22f9376a054ee085410df0d160249c71133807a6a76f7537065862be30381e47,group31), (0x9f4000540000000076c204b20000000000000000000000000011d000931597bd30988619891,group32), (0x18019880000d65a6144f00000000000180001de0000a0003d50000a40000dded4880000000000000,group33)] (Packet.add 28 q1940 (Packet.add 9 q1938 (Packet.add 26 p239 (partial_zero s)))) (by decide +kernel)
lemma q1941 : Good s t1941 := Bundle.recover ready fiveMask_ok wiredM14R21S1 55 (by decide) t1941 p241 (by decide +kernel) (by decide +kernel)
lemma q1942 : Good s t1942 := shift hs t1942 35468115968 0xf930074e500030023e70057d7000e001f0300583a0019001f5f00585e00130039530031a5001a0039af003202001a00397c003204001500397b003333001a00363f0032ea000100396a0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p242 : Good s v242 := Short.verify (d:=stride) hs stream_ok v242 [] (Packet.add 10 q1941 (Packet.add 21 p240 (Packet.add 22 q1942 (partial_zero s)))) (by decide +kernel)
lemma q1943 : Good s t1943 := Bundle.recover ready fiveMask_ok wiredM14R9S0 40 (by decide) t1943 p104 (by decide +kernel) (by decide +kernel)
lemma q1944 : Good s t1944 := Bundle.recover ready fiveMask_ok wiredM14R12S0 35 (by decide) t1944 q594 (by decide +kernel) (by decide +kernel)
lemma q1945 : Good s t1945 := shift hs t1945 1108377600 0xe940074e5000300162d0057d7000e00129000583a001900125900585e00130027440031a5001a0027a5003202001a00278100320400150027d9003333001a0023de0032ea00010027650033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma p243 : Good s v243 := Short.verify (d:=stride) hs stream_ok v243 [(0x196af24409c95c7c75863fab9da9c1cdd7ca4395bb55d8000000000000000000000000000000000,packedGroup1), (0x400340,packedGroup2), (0x3819b000060c1107b3c03413d813dc0000d82b91ac10279cc4b3d5e8c0005c00000000000000000,packedGroup3), (0x90f1a43752a81000ccd805440003c006000000000022007a40183a00001d0026003400001c056014,group4), (0x60843170623178b868eb504b238501935be4d42a7423a5cef5cab868700fa8002d8afd68f4c03237,group5), (0x6c2a053da001c00400000d000001ef002c61f31e1d940e14763780791104e444ae42cd4bc0922a7c,group6), (0x32641b85cf089dd83292c43d318c0009eec9a41c36d783b95278800214190778093804cba0dc69b9,group7), (0xd3c0d21192f595332f1ea732bbebd53434d1e58a8671699eec0997c5b6aa34aa621d9dd94d7688b9,group8), (0xdf620e5c003817e16d860547696c160000005fc000002,group9), (0x4800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x201fa169c181ae643460b0320002c004db30000000000,group11), (0x37527d0b6b2129c2f298b3680a82bd28d0f49a4b98da6f0406ac01d00000000000000000c00a8000,group13), (0x1d8e200845a50e2079581b5ef438aa0f611f68570aa8b67c8610ddd81ae85a2752c154814c2f039,group14), (0x8a925869311136219e35ef31c9b9b4dd6a4a41b4aa0750d423ec280b801a0540000400000c000000,group15), (0x1d0a00015072b668258181a2aea46c3da5a46c07043e440ec1628cb1ad1d013eb782819b55de627,group16), (0xdbc329215aa8d5d94366d4426688c24d4d60360fc3d324e458ec5cdc03d16c00068367d4754c007c,group17), (0xd5005f03c604cc0619c001cfd994080034b7ec5b8faccd671ee58a57c3cd52c4b97609e790a11415,group18), (0x3b81a1958e6bc17e0301030015001a00b724ec006001903a4005c088011905820d9a580359806aa0,group19), (0x7300de41203220e82a0e024523c1ddd2f9c5ab5c7af30f3b04938fc8dc664db01280233b00,group20), (0x6a40b06580d005207402e00d1159e0d5c1603500f280b05200381c07b01a10e5e2e2a00001150360,group21), (0x6680050e000116006d2a04ea0b8260017c0d240e00e00,group22), (0x30000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xb8260881ac082e01e000000000000000000000000000000000000000034000180000000000000000,group24), (0xddbaa8614e000000000000000002a000006a08000036f,group25), (0xe01c0003b200380078018de5abd2400064003800000c00003c00000000000,group28), (0x4704eb1f2d209093fc3f2cee696f078afc92f53ebd917d8b5e1132a05cb9a400,group29), (0xe99cc0d753494228a3835953af51e9d7ac5094fb899d261212f00000000000000000000000000000,group31), (0xa980002800000000100803000000000000000000000000000060e60d8000003350000000351,group32), (0x1aa8000648b83d72f00000000000100001d20001400023b00002e00002f65d280000000000000,group33)] (Packet.add 28 q1943 (Packet.add 3 q1944 (Packet.add 9 q1937 (Packet.add 4 q1938 (Packet.add 12 p239 (Packet.add 18 p241 (Packet.add 25 q1945 (partial_zero s)))))))) (by decide +kernel)
lemma q1946 : Good s t1946 := Bundle.recover ready fiveMask_ok wiredM14R21S2 0 (by decide) t1946 p243 (by decide +kernel) (by decide +kernel)
lemma p244 : Good s v244 := Short.verify (d:=stride) hs stream_ok v244 [] (Packet.add 20 q1946 (Packet.add 11 p242 (partial_zero s))) (by decide +kernel)
lemma q1947 : Good s t1947 := Bundle.recover ready fiveMask_ok wiredM14R9S0 45 (by decide) t1947 p103 (by decide +kernel) (by decide +kernel)
lemma q1948 : Good s t1948 := Bundle.recover ready fiveMask_ok wiredM14R12S0 40 (by decide) t1948 q593 (by decide +kernel) (by decide +kernel)
lemma p245 : Good s v245 := Short.verify (d:=stride) hs stream_ok v245 [(0x1b93e10803fb17461f3396bd4e45ee41620dcfb499d930000000000000000000000000000000000,packedGroup1), (0x1100100,packedGroup2), (0x1c07a0040c84080396403c17a82a1080008971286abd481cdc3af6b800001000000000000000000,packedGroup3), (0xbe7b3a1600200a04ea6400aa00034006800000000020000ca0b01000000000060010000004014814,group4), (0xe0a405cdc2be7adacab76d192cc2851bd0ba4f6d5f139947090000093012b001aa2627f44eb03485,group5), (0xb16e07490007800a000011c000021e982e5cd162c3aa0d4fce08ad5db8ee853559e9e9f4b552d551,group6), (0x9620453a151624400c479153cccc00f20a88ae12ba6f64c88184800b2c0f05c405240da15ca2326c,group7), (0x34c0edddfd1345c2080667ab028a9c5396b53a6b0c1bd0905000a7058b2b0bd05da22b28e56b6851,group8), (0x33ce036000a832ab9dcb01f000d006000600260000012,group9), (0xb000000000000000000000000000000000000000000000000000000000000000000000,group10), (0xb83dd6ced16ade043c40e80600036000d9e0000000000,group11), (0x1f21c6a60f6a6abe90f0076fba126486c64d40216ec73ce01aeac1e0000000000000000280048000,group13), (0xb856a28072402d5347890f2cfc35172e02d8d78e38c0406fd15f8e1c27d565b762b32f5ec1cc1b57,group14), (0xdcd1e6deed2c8568b82b275556c3253ab9823153a6a2146b1cf7260280140180001c000012000000,group15), (0x7727071be01a5698204e80f73ea149446b9fb7d2820088f22db5c132a01e6b434e687748e3dd72f,group16), (0xf3659c707d543c9e68f03d6b115c42cdc06340c4af20ebf5ef876f3d827c8bc01c8105aec2588360,group17), (0x2e00c580a703f40010208371de0c0bb5e6554defcbcb486c57cf93960365069a76032680789be799,group18), (0xad407c5368b580f5021c0400ed001b00f5265800000140188004c1dd81b205100ba28e00ea8052a0,group19), (0x33805400b0574078040982abbbb7c6bc5e9a23e254d8501951a428c52e073c069b846aa900,group20), (0x8281c042c0f031501810a813dc73c08001502860df40806a60b81404bc1cc95ae30ca00001858380,group21), (0xd44009d5a002f40055cb00f604008c0376015013024a0,group22), (0xc0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x501e0b0274c0080aa0000000000000000000000000000000000000000120003a0024000000000000,group24), (0x809aaedbaf00000000000000000180000042780000378,group25), (0x59a93c2b1d93d7836c8a13b6580d975035bab2190200000000000000000000000000000000000000,group27), (0x1300400013a0064003800deef71a9c0002400d8000001e00038e99c717ab7c,group28), (0x81565d83f2dd404dd25a8224ab4b8e75b97487f0fd5f5e6d9d7da244c5cf000,group29), (0xbcbc0b9a5446e5b59394ad9a687237a451259e31d5dc5c05ebc80000000000000000000000000000,group31), (0x5f40007800000000600c04020000000000000000000000000057520d4524f4ea962a2a2a898,group32), (0x1008000dd0664ba0100000000000340005c80003c00001b000081800062cea900000000000000,group33)] (Packet.add 27 q1947 (Packet.add 4 q1948 (Packet.add 3 q1944 (Packet.add 23 q1937 (Packet.add 27 q1938 (Packet.add 7 p239 (Packet.add 25 p241 (Packet.add 27 p243 (partial_zero s))))))))) (by decide +kernel)
lemma q1949 : Good s t1949 := Bundle.recover ready fiveMask_ok wiredM14R21S2 5 (by decide) t1949 p245 (by decide +kernel) (by decide +kernel)
lemma p246 : Good s v246 := Short.verify (d:=stride) hs stream_ok v246 [] (Packet.add 10 q1949 (Packet.add 21 p244 (partial_zero s))) (by decide +kernel)
lemma q1950 : Good s t1950 := Bundle.recover ready fiveMask_ok wiredM14R6S0 35 (by decide) t1950 p106 (by decide +kernel) (by decide +kernel)
lemma p247 : Good s v247 := Short.verify (d:=stride) hs stream_ok v247 [(0x2ea80a280a1562e50dd2612e0b1e1f0804a8d254a7af7cc0b893d0143c7a2d70000000000000000,packedGroup1), (0x1000160,packedGroup2), (0x6018102400a812018cb018080813ad80008927eadf68b23bb581f1ef40002000000000000000000,packedGroup3), (0x56e0d4339e003c0af10d001c0001a005400000000032004520682200001e0034006000002201a014,group4), (0x60122eb0ddc7bc05e40bcb1d4d6346165eec5f0e6e600b4a579052d21c0b68006f7945ca68800567,group5), (0x7e640afba005400680009940000235a0383d5b9cc16ab02d83ce63b53c098e53335ce51f276ec99e,group6), (0x6dcce091732304ef6e2dd6f82af800e522a2512b4992e88d7a9e4009e01b051808c80c9fadccae4c,group7), (0x8481c2e246c66e832706235e9ed2e270930145c083aced28f59ac60a05aa20d8e6a055c6441e6a91,group8), (0x730e086400300e13683b0359789018001e001b4000004,group9), (0xd800000000000000000000000000000000000000000000000000000000000000000000,group10), (0x80d282683d049b70500881a00018002ea60000000000,group11), (0x7e47da220a491c6a2b2e80bdcb0faf896a021ebce00fe5a8032a0140000000000000000000068000,group13), (0xcb767a806025d4c157b2d54078ebd10835429b085170fa9345dba583dc66cd09b960254d556a8540,group14), (0x3e72dc84e2880d8e5b9718e9f1359ee5e24aac54142770025ec260d000c04c00024000000000000,group15), (0x1e3b0212a012f938208601716b8b15149d6e761abd273ba89a59d1e6bd57982c13e5edce2c81674,group16), (0x9f535613334d5318323b0d2dcc123366f93f297a6eed5dcd80db867080a68a40a180f26ab22701a1,group17), (0x5d003d038d053a0aa16054af540c0c0c0777f8fdc47b10bf4d2ba9ebfadb3ca99e4043eb724ccb26,group18), (0x4b400727d0a1416b0332000009001b04d44d80007000501b600180d180c805a8025f6a04efd07600,group19), (0x5854d024406d40802980100a0903c1b4fce8d6af2b7316ab6e49b97178d5d831bd3374a133b6f1a0,group20), (0xebc17019806839c05806081eb623c0a4800012e04ec1e03ca0d80a07941e665ba395a002001a0181,group21), (0xb4400816800688001662072c04831a04ea0f180205d40,group22), (0xb0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0x401c0780ac60000dcc00000000000000000000000000000000000000026000220010000000000000,group24), (0xf5cb0933a7000000000000000002800001452c0000184,group25), (0x3871d2308a1c8e40d16cade866c04960334989be0580000000000000000000000000000000000000,group27), (0x9912cca1e48e400000090600006d200740048000a88cea6c0001000a800007a4000017eee089328f,group28), (0xb9b2534b42324ed4ad719f03a273dc3cd6561e0888254e44ee72bd4b6e7032f,group29), (0x34c645a03ca5d38c446b7ab816bd0ed5159863084d96626a47300000000000000000000000000000,group31), (0xc700005b40000000400e010a008c18803195a55206fa55b1a0d2b407222b2f4f91310c36526,group32), (0xed00004d417e22f200000000000200005760001c00025a00017880003b3aca00000000000000,group33)] (Packet.add 11 q1950 (Packet.add 20 q1947 (Packet.add 22 q1944 (Packet.add 26 q1937 (Packet.add 3 q1938 (Packet.add 13 p239 (Packet.add 28 p241 (Packet.add 4 q1945 (Packet.add 30 p243 (Packet.add 4 p245 (partial_zero s))))))))))) (by decide +kernel)
lemma q1951 : Good s t1951 := Bundle.recover ready fiveMask_ok wiredM14R21S2 10 (by decide) t1951 p247 (by decide +kernel) (by decide +kernel)
lemma p248 : Good s v248 := Short.verify (d:=stride) hs stream_ok v248 [] (Packet.add 4 q1951 (Packet.add 27 p246 (partial_zero s))) (by decide +kernel)
lemma q1952 : Good s t1952 := Bundle.recover ready fiveMask_ok wiredM14R9S0 50 (by decide) t1952 p102 (by decide +kernel) (by decide +kernel)
lemma q1953 : Good s t1953 := Bundle.recover ready fiveMask_ok wiredM14R12S0 45 (by decide) t1953 q592 (by decide +kernel) (by decide +kernel)
lemma p249 : Good s v249 := Short.verify (d:=stride) hs stream_ok v249 [(0x499dd1700512a52bd53362d6829d8f5b3255f819d32c98000000000000000000000000000000000,packedGroup1), (0x13000e0,packedGroup2), (0x7018601a0c10100100206c0f501c2d80009722bf5038da0dc33a6b6740001800000000000000000,packedGroup3), (0xb19e20aa8d201008d33c037c00002003000000000008002ce07806000008003800140000080bb019,group4), (0x4b31e9a78da6ac68dab4bcddac1eaf2349e11376723b94f8c8dc7a48f406280174d6110043b00766,group5), (0x59e000920007000780005e40000203e832bf768f8584c2d4d0e48b084845c4439df9be16dd9ba879,group6), (0xf364c7776ed92f5ba0953118d94400e2591e221910637440f98dc008bc1c002a005c1d4344c389ea,group7), (0xa90113d73825ad688deb61156a4040a75d0ec168d030034007b5aaf6d84676a25581c838a081d848,group8), (0x98ec04f400c0388c6ee5031bdb541b0010007aa00001d,group9), (0x9000000000000000000000000000000000000000000000000000000000000000000000,group10), (0x9007e843cc9ad1b4fa404018000260006f90000000000,group11), (0xae4769f0a638d6826c6c125d432d6a9a4772193e6bb8c540184cc0300000000000000002400c0000,group13), (0x8b3806026a584167750e98dea956ac5f7a88da8a7474bc8c49bbc57ec824102a113bd6e2fcbe9f90,group14), (0xc30e104f2cc5381beb5b7a8e6242b8f682191db89c6a3f1026b6300c001a02000058000028000000,group15), (0xd2702a2e0764c2838b5824eaf52c34bd29f859ac8814ac6f54bc6e6ccd46943a9af065812f1f63,group16), (0x116b56ad27796f6c9460e2b0ca7495741912778bf35ac063167741bd809d0840e001508ad223017e,group17), (0x9803002dd02a8003160e10abd1c14bc698e5ae30d81c9f25c99e35379f1918d89db8b06ab21cf3c,group18), (0xd7814b70e3d240f080bc068104000a07b70504003000301a4000018081eb071a01267d0276506a40,group19), (0x2d20abc0c06d20c8200f03a9b49d4bb9c738900b919e84444628b8c5e2829b9443c0989bc0,group20), (0x3f01604bc0e823a0301248388af7402d816023005080904620b022076c194f77b96b8000011f0040,group21), (0xb4400c58e0078a0071ab03780e808e048c01b41c06ec0,group22), (0xe0000000000000000000000000000000000000000000000000000000000000000000000000000000,group23), (0xb8320d836d10120b600000000000000000000000000000000000000003c000020008000000000000,group24), (0xf10bca77b700000000000000000360000036a00000231,group25), (0x851f695e4eece12a70778eb9b62939b809c4258b0180000000000000000000000000000000000000,group27), (0x130700003f80014007000c6c0b40c0000700030000072600027ab35459df95,group28), (0x28d1ba64422a6672aed1865b625dbce02576b5bcd32134e03acf44c6c27f0800,group29), (0xc98db3ad219a54283af7b1f0e54f8da4e404c0d3bc190465a1780000000000000000000000000000,group31), (0x76800020000000001c0b03fc000000000000000000000000004e1e0a17c33d97b4dcb7ddd06,group32), (0x17b80006f491688260000000000078000010000080000da00009d80002b975100000000000000,group33)] (Packet.add 4 q1952 (Packet.add 27 q1953 (Packet.add 16 q1948 (Packet.add 18 q1944 (Packet.add 6 q1937 (Packet.add 23 q1938 (Packet.add 10 p239 (Packet.add 13 p241 (Packet.add 27 q1945 (Packet.add 20 p243 (Packet.add 18 p245 (Packet.add 2 p247 (partial_zero s))))))))))))) (by decide +kernel)
lemma q1954 : Good s t1954 := Bundle.recover ready fiveMask_ok wiredM14R21S2 15 (by decide) t1954 p249 (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
