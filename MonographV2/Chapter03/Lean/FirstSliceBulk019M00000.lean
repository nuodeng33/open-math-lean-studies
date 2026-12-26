module
public import FirstSliceDirect019
public import FirstSliceRoute019C
meta import FirstSliceDirect019
meta import FirstSliceRoute019C
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell287 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 286)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t226 : ℕ := Short.expand stream stride rawCell287
lemma q226 : Good s t226 := Packet.move hs ready path12_sound t226 p60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell288 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xe000000060000000000000000000000000000000,4)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v61 : ℕ := Short.expand stream stride rawCell288
lemma p61 : Good s v61 := Short.verify (d:=stride) hs stream_ok v61 [] (Packet.add 28 q226 (Packet.add 3 q222 (partial_zero s))) (by decide +kernel)
def rawCell289 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path3 (← fetch 194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t227 : ℕ := Short.expand stream stride rawCell289
lemma q227 : Good s t227 := Packet.move hs ready path3_sound t227 p32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell290 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xbb4a069244c4d52824ba4668154549bd32b4033a9740000000000000000000000000000000000000,0), (0x7800f,1), (0xae70aa508b6920b7d4129aec000000000000000000000000000,2), (0x1015580c0064000731c06818a8137c8160bf4ee22dab01fac04769b580505000000000000000000,3), (0x1c004011c82204a100c82f701cc06b01908340bb409,4)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v62 : ℕ := Short.expand stream stride rawCell290
lemma p62 : Good s v62 := Short.verify (d:=stride) hs stream_ok v62 [(0xbb4a069244c4d52824ba4668154549bd32b4033a9740000000000000000000000000000000000000,packedGroup0), (0x7800f,packedGroup1), (0xae70aa508b6920b7d4129aec000000000000000000000000000,packedGroup2), (0x1015580c0064000731c06818a8137c8160bf4ee22dab01fac04769b580505000000000000000000,packedGroup3)] (Packet.join (Packet.add 14 q227 (Packet.add 17 q224 (Packet.add 9 q220 (Packet.add 17 q222 (Packet.add 8 q219 (Packet.add 23 q216 (Packet.add 6 q214 (Packet.add 12 q212 (Packet.add 13 q207 (Packet.add 9 p50 (Packet.add 23 p51 (Packet.add 26 p52 (Packet.add 1 q210 (Packet.add 25 p53 (Packet.add 13 p54 (Packet.add 7 p55 (partial_zero s))))))))))))))))) (Packet.add 23 p56 (Packet.add 25 p57 (Packet.add 8 p58 (Packet.add 25 p59 (Packet.add 16 p60 (partial_zero s))))))) (by decide +kernel)
def rawCell291 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 290)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t228 : ℕ := Short.expand stream stride rawCell291
lemma q228 : Good s t228 := Packet.move hs ready path12_sound t228 p62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell292 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x200000500000400000000000000000000000000000000000000000000000000000000000000,3), (0xb00090000006400001a00000600020068000000000000,4)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v63 : ℕ := Short.expand stream stride rawCell292
lemma p63 : Good s v63 := Short.verify (d:=stride) hs stream_ok v63 [(0x200000500000400000000000000000000000000000000000000000000000000000000000000,packedGroup3)] (Packet.add 22 q228 (Packet.add 9 p61 (Packet.add 25 q223 (Packet.add 13 q219 (Packet.add 6 q216 (Packet.add 1 q214 (Packet.add 26 q212 (partial_zero s)))))))) (by decide +kernel)
def rawCell293 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path3 (← fetch 192)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t229 : ℕ := Short.expand stream stride rawCell293
lemma q229 : Good s t229 := Packet.move hs ready path3_sound t229 p31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell294 : ℕ := by
  run_tac
    let w := short (thin 35 0x2d4509480ae0211445522b616a5583a8a6b444b505c29504e529f78aad3395805540a0e880a918a9d579495d92b0c465451390a029a0206d4181f6819b98a584820b502d4ed09ae146f5da426b352bd68655ae0d0b5898d6ae071d56653aad4db5e1be6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t230 : ℕ := Short.expand stream stride rawCell294
lemma q230 : Good s t230 := shift hs t230 2098176 0x17010074e50002001ab70057e4001c0015d90057d70004001ae90057fa001b00164c00583a001600168100585e000d00115400349f00150015f300323f000a001dbe0031ac000a001d750031920015001ffe0031a600180020b70031db00050020d60031f90002001fdd00329000130020460031f40009001b700032020018001bba00320400110024b00032a900140020b500321e00020020cf003248000c00215d0033330006001c7d0032ea000b0020f20033b6000b0030300016ab00070031b20016fc0018003049001a5b001b002fb20015e20013003059001a890014002e5800139a0018002e700013970011002e480017b8000e002b9f0013d1000b002e570017f6000b0030640017f4001c002eaa0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell295 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xdf4d838399f77c72911c8ee0b764e3d746709b087bc0000000000000000000000000000000000000,0), (0xc0008,1), (0xf95c29dc34c5722bd306f268ab0a54ba84000000000000000000000000000,2), (0x7404002e005c000032c06c1be80c9f0000935586d34da6957a208e0200000000000000000000000,3), (0x26c00680003f400200007aa00829106fc06dc1cb012001c0f,4)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v64 : ℕ := Short.expand stream stride rawCell295
lemma p64 : Good s v64 := Short.verify (d:=stride) hs stream_ok v64 [(0xdf4d838399f77c72911c8ee0b764e3d746709b087bc0000000000000000000000000000000000000,packedGroup0), (0xc0008,packedGroup1), (0xf95c29dc34c5722bd306f268ab0a54ba84000000000000000000000000000,packedGroup2), (0x7404002e005c000032c06c1be80c9f0000935586d34da6957a208e0200000000000000000000000,packedGroup3)] (Packet.join (Packet.add 22 q229 (Packet.add 9 q230 (Packet.add 26 q225 (Packet.add 8 q223 (Packet.add 21 q219 (Packet.add 17 q216 (Packet.add 30 q214 (Packet.add 23 q212 (Packet.add 7 q207 (Packet.add 15 p50 (Packet.add 9 p52 (Packet.add 22 q210 (Packet.add 28 p53 (Packet.add 13 p54 (Packet.add 27 p55 (Packet.add 20 p56 (partial_zero s))))))))))))))))) (Packet.add 1 p57 (Packet.add 30 p58 (Packet.add 15 p60 (Packet.add 26 p62 (partial_zero s)))))) (by decide +kernel)
def rawCell296 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t231 : ℕ := Short.expand stream stride rawCell296
lemma q231 : Good s t231 := Packet.move hs ready path12_sound t231 p64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell297 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x48005044110000020000101606547be6b1deab5cba8870a01e03400000000000000000,3), (0xe0001e000000000000000000000000000000000000000000000,4)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v65 : ℕ := Short.expand stream stride rawCell297
lemma p65 : Good s v65 := Short.verify (d:=stride) hs stream_ok v65 [(0x48005044110000020000101606547be6b1deab5cba8870a01e03400000000000000000,packedGroup3)] (Packet.add 14 q231 (Packet.add 30 p63 (partial_zero s))) (by decide +kernel)
def rawCell298 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path0 (← fetch 194)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t232 : ℕ := Short.expand stream stride rawCell298
lemma q232 : Good s t232 := Packet.move hs ready path0_sound t232 p32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell299 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x41662ecb9cf06b2d687d1262ed697609090a6f8c1bc0000000000000000000000000000000000000,0), (0x90004,1), (0xfed775f797550f36187738d4f2e5d8b424000000000000000000000000000,2), (0x2812a01e003000001470080c8026660000f659da9f74b3c21871fd05c1800c00000000000000000,3), (0x2000a02e002800018c074800064403819c077a0d3c03580e0d0009,4)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v66 : ℕ := Short.expand stream stride rawCell299
lemma p66 : Good s v66 := Short.verify (d:=stride) hs stream_ok v66 [(0x41662ecb9cf06b2d687d1262ed697609090a6f8c1bc0000000000000000000000000000000000000,packedGroup0), (0x90004,packedGroup1), (0xfed775f797550f36187738d4f2e5d8b424000000000000000000000000000,packedGroup2), (0x2812a01e003000001470080c8026660000f659da9f74b3c21871fd05c1800c00000000000000000,packedGroup3)] (Packet.join (Packet.add 8 q232 (Packet.add 23 q229 (Packet.add 6 q225 (Packet.add 18 q223 (Packet.add 2 q219 (Packet.add 28 q216 (Packet.add 29 q214 (Packet.add 15 q212 (Packet.add 9 p50 (Packet.add 26 p51 (Packet.add 7 p52 (Packet.add 11 q210 (Packet.add 3 p53 (Packet.add 26 p54 (Packet.add 29 p55 (Packet.add 12 p56 (partial_zero s))))))))))))))))) (Packet.add 7 p57 (Packet.add 25 p58 (Packet.add 14 p59 (Packet.add 6 p60 (Packet.add 10 p62 (Packet.add 20 p64 (partial_zero s)))))))) (by decide +kernel)
def rawCell300 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 299)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t233 : ℕ := Short.expand stream stride rawCell300
lemma q233 : Good s t233 := Packet.move hs ready path12_sound t233 p66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell301 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x741c002e0d001b001500681ce808a002c05f1f89bcd7b1071b7a9baf80806800000000000000000,3), (0x7001c000018000000000000000000000000000000000000000030003,4)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v67 : ℕ := Short.expand stream stride rawCell301
lemma p67 : Good s v67 := Short.verify (d:=stride) hs stream_ok v67 [(0x741c002e0d001b001500681ce808a002c05f1f89bcd7b1071b7a9baf80806800000000000000000,packedGroup3)] (Packet.add 7 q233 (Packet.add 24 p63 (Packet.add 14 p65 (Packet.add 3 p50 (Packet.add 6 p51 (partial_zero s)))))) (by decide +kernel)
def rawCell302 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t234 : ℕ := Short.expand stream stride rawCell302
lemma q234 : Good s t234 := Packet.move hs ready path9_sound t234 p64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell303 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 275)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t235 : ℕ := Short.expand stream stride rawCell303
lemma q235 : Good s t235 := Packet.move hs ready path12_sound t235 p57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell304 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 299)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t236 : ℕ := Short.expand stream stride rawCell304
lemma q236 : Good s t236 := Packet.move hs ready path9_sound t236 p66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell305 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 179)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t237 : ℕ := Short.expand stream stride rawCell305
lemma q237 : Good s t237 := Packet.move hs ready path9_sound t237 q150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell306 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 180)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t238 : ℕ := Short.expand stream stride rawCell306
lemma q238 : Good s t238 := Packet.move hs ready path9_sound t238 q151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell307 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 181)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t239 : ℕ := Short.expand stream stride rawCell307
lemma q239 : Good s t239 := Packet.move hs ready path9_sound t239 q152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell308 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 278)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t240 : ℕ := Short.expand stream stride rawCell308
lemma q240 : Good s t240 := Packet.move hs ready path12_sound t240 p58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell309 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 153)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t241 : ℕ := Short.expand stream stride rawCell309
lemma q241 : Good s t241 := Packet.move hs ready path12_sound t241 p26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell310 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 283)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t242 : ℕ := Short.expand stream stride rawCell310
lemma q242 : Good s t242 := Packet.move hs ready path12_sound t242 p59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell311 : ℕ := by
  run_tac
    let w := short (thin 10 0x22e0a182ca0e3b8432e7a84d4af5d1b06ba53dd6ac9bae992750c12ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t243 : ℕ := Short.expand stream stride rawCell311
lemma q243 : Good s t243 := shift hs t243 2097154 0x1e4f0074e500030020bb0057d7000e00241a00583a001900279f00585e00130030590031a5001a002e8e003202001a00306b003204001500317b003333001a0031770032ea00010033530033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell312 : ℕ := by
  run_tac
    let w := short (thin 10 0x100ca1b3814e36a43277084d2135d1d4eba360d6ac97ae993750b24ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t244 : ℕ := Short.expand stream stride rawCell312
lemma q244 : Good s t244 := shift hs t244 2097185 0x199a0074e50003001c070057d7000e0023cc00583a001900241a00585e0013002fb20031a5001a002ed7003202001a002e8e0032040015003179003333001a00317b0032ea00010031770033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell313 : ℕ := by
  run_tac
    let w := short (thin 10 0x2244a1d5e94e7524326d484d46f5d2a16ba3a9d6b045ae992f50b26ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t245 : ℕ := Short.expand stream stride rawCell313
lemma q245 : Good s t245 := shift hs t245 2097216 0x1e280074e500030020540057d7000e0027b400583a00190023cc00585e00130030490031a5001a003070003202001a002ed70032040015003350003333001a0031790032ea000100317b0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell314 : ℕ := by
  run_tac
    let w := short (thin 28 0x4a82900d85142d4ae4489494032a49e2554d74a5014a0f5d92b157a5359c0ad029a070fb40adcc509d490b1b520d3b841ab41ae146f5ba426af542d52753accd8359aa36bb36cd666f7ad208b52b25ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t246 : ℕ := Short.expand stream stride rawCell314
lemma q246 : Good s t246 := shift hs t246 2097184 0x1a3f0074e500080016030057d7000500164c0057fa001c001e2800583a000900199a00585e0012001a8800323f00150018f4003192000a00208b003290000f001b700031f40018002054003202000d001c07003204001a0020b50032a9000700215d00321e0005001c7d00324800020027b400333300160023cc0032ea000d00241a0033b6000d0030ce0016ab00180030490012d80017002fb200130d000f0030700017b80009002ed70013d10013002e8e0017f600130030740017f4001b002e9a0013bb0013002ea9001826001400335000235e0005003179001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell315 : ℕ := by
  run_tac
    let w := short (thin 40 0x9699600d85282d4ac44895740329555b29d3c4a945095d3802866ba54a1cca49ff1520094300aa835be50c9a5a0202943cbb253eaf4ab3381500534061f6835b98ac3a920836a41a77087568353291ea334cd4ca37ac92135bc01ea9628d76c7da88ea7511b06ab546d426d9a8cdef55c116a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t247 : ℕ := Short.expand stream stride rawCell315
lemma q247 : Good s t247 := shift hs t247 2097184 0x143500587b00100016030057d7000a00164c0057fa0018001e2800583a001700199a00585e000a00157900349f0007001a8800323f0012001e380031ac001d0019170031a800030018f40031920012001e0a0031cd00090019950031ba001200206b0031a600180020b70031a5000d00275b0031db00190023ad0031f9000200208b003290001e001b700031f4000f0020540032020016001c0700320400100020b50032a9000300215d00321e000d001c7d00324800180027b400333300080023cc0032ea000d00241a0033b6001d0030ce0016ab000600305100127c0003002e7a0012fc00060030490012d80012002fb200130d0017003331001a5b00090031560015e2001b00316c001a890002002ed70013d10002002e8e0017f6000b0030740017f40001002e9a0013bb0003002ea9001826000b00335000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell316 : ℕ := by
  run_tac
    let w := short (thin 10 0x3a8a1b1194e6e62b212084d4735d038eba329d6a6d9ae8def50aa26a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t248 : ℕ := Short.expand stream stride rawCell316
lemma q248 : Good s t248 := shift hs t248 2098177 0x16810074e50003001bba0057d7000e001c7d00583a00190020f200585e001300304a0031a5001a002b9f003202001a002e570032040015002e9a003333001a002ea90032ea00010030720033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell317 : ℕ := by
  run_tac
    let w := short (thin 10 0x2d4a1aec94e0fb432dcc54d4575d18d6ba071d6aa8dae8db3509bdea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t249 : ℕ := Short.expand stream stride rawCell317
lemma q249 : Good s t249 := shift hs t249 2098208 0x164c0074e50003001b700057d7000e00215d00583a0019001c7d00585e00130030430031a5001a002e48003202001a002b9f0032040015003074003333001a002e9a0032ea0001002ea90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell318 : ℕ := by
  run_tac
    let w := short (thin 28 0x16a290084515548ae05a9490ea2a40b8555f78a552314faaf2b0bb253588cad22720705340a0da8083ed0b37314d09041aa05ae14575ba8e6af31ad520e3accca759a9b6bb37cd66a71ad151b529b66a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t250 : ℕ := Short.expand stream stride rawCell318
lemma q250 : Good s t250 := shift hs t250 2098176 0x17010074e500080015d90057d70005001ae90057fa001c00164c00583a000900168100585e00120015f300323f0015001d75003192000a001fdd003290000f0020460031f40018001b70003202000d001bba003204001a0024b00032a900070020b500321e00050020cf003248000200215d0033330016001c7d0032ea000d0020f20033b6000d0030300016ab00180030430012d8001700304a00130d000f002e480017b80009002b9f0013d10013002e570017f600130030640017f4001b002eaa0013bb0013003066001826001400307400235e0005002e9a001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell319 : ℕ := by
  run_tac
    let w := short (thin 40 0x94b960084529548ac05a9570ea294d1129c170a941395d414286fbc548d74a49cb152a672b090a8341550c83a202a462bd55e53d764ab31195044e4060a68341b50c07da086e629a12087540b531906a3322d4ca2bac94735ba8dea9484d76a57a881c751194eab536d426f9a8d4e355aa36a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t251 : ℕ := Short.expand stream stride rawCell319
lemma q251 : Good s t251 := shift hs t251 2098176 0x141700587b00100015d90057d7000a001ae90057fa001800164c00583a001700168100585e000a00115400349f00070015f300323f0012001dbe0031ac001d0019ab0031a80003001d7500319200120018f40031cd000900192d0031ba0012001ffe0031a600180024e70031a5000d0020b70031db00190020d60031f90002001fdd003290001e0020460031f4000f001b700032020016001bba00320400100024b00032a900030020b500321e000d0020cf003248001800215d0033330008001c7d0032ea000d0020f20033b6001d0030300016ab0006002e4e00127c0003002e500012fc00060030430012d8001200304a00130d0017003049001a5b0009002fb20015e2001b003059001a890002002b9f0013d10002002e570017f6000b0030640017f40001002eaa0013bb0003003066001826000b00307400235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cells4 : List ℕ := [(rawv50 &&& cap16), (rawt206 &&& cap16), (rawt207 &&& cap16), (rawv51 &&& cap16), (rawt208 &&& cap16), (rawv52 &&& cap16), (rawt209 &&& cap16), (rawt210 &&& cap16), (rawv53 &&& cap16), (rawt211 &&& cap16), (rawt212 &&& cap16), (rawv54 &&& cap16), (rawt213 &&& cap16), (rawt214 &&& cap16), (rawv55 &&& cap16), (rawt215 &&& cap16), (rawt216 &&& cap16), (rawv56 &&& cap16), (rawt217 &&& cap16), (rawv57 &&& cap16), (rawt218 &&& cap16), (rawt219 &&& cap16), (rawv58 &&& cap16), (rawt220 &&& cap16), (rawt221 &&& cap16), (rawt222 &&& cap16), (rawt223 &&& cap16), (rawv59 &&& cap16), (rawt224 &&& cap16), (rawt225 &&& cap16), (rawv60 &&& cap16), rawCell287, rawCell288, rawCell289, rawCell290, rawCell291, rawCell292, rawCell293, rawCell294, rawCell295, rawCell296, rawCell297, rawCell298, rawCell299, rawCell300, rawCell301, rawCell302, rawCell303, rawCell304, rawCell305, rawCell306, rawCell307, rawCell308, rawCell309, rawCell310, rawCell311, rawCell312, rawCell313, rawCell314, rawCell315, rawCell316, rawCell317, rawCell318, rawCell319]
def group4 : Short.Bucket s stream stride := ⟨cells4,by decide +kernel,Short.push (x:=rawv50) slots_ok p50 (Short.push (x:=rawt206) slots_ok q206 (Short.push (x:=rawt207) slots_ok q207 (Short.push (x:=rawv51) slots_ok p51 (Short.push (x:=rawt208) slots_ok q208 (Short.push (x:=rawv52) slots_ok p52 (Short.push (x:=rawt209) slots_ok q209 (Short.push (x:=rawt210) slots_ok q210 (Short.push (x:=rawv53) slots_ok p53 (Short.push (x:=rawt211) slots_ok q211 (Short.push (x:=rawt212) slots_ok q212 (Short.push (x:=rawv54) slots_ok p54 (Short.push (x:=rawt213) slots_ok q213 (Short.push (x:=rawt214) slots_ok q214 (Short.push (x:=rawv55) slots_ok p55 (Short.push (x:=rawt215) slots_ok q215 (Short.push (x:=rawt216) slots_ok q216 (Short.push (x:=rawv56) slots_ok p56 (Short.push (x:=rawt217) slots_ok q217 (Short.push (x:=rawv57) slots_ok p57 (Short.push (x:=rawt218) slots_ok q218 (Short.push (x:=rawt219) slots_ok q219 (Short.push (x:=rawv58) slots_ok p58 (Short.push (x:=rawt220) slots_ok q220 (Short.push (x:=rawt221) slots_ok q221 (Short.push (x:=rawt222) slots_ok q222 (Short.push (x:=rawt223) slots_ok q223 (Short.push (x:=rawv59) slots_ok p59 (Short.push (x:=rawt224) slots_ok q224 (Short.push (x:=rawt225) slots_ok q225 (Short.push (x:=rawv60) slots_ok p60 (directPush (x:=rawCell287) (by decide +kernel) q226 (directPush (x:=rawCell288) (by decide +kernel) p61 (directPush (x:=rawCell289) (by decide +kernel) q227 (directPush (x:=rawCell290) (by decide +kernel) p62 (directPush (x:=rawCell291) (by decide +kernel) q228 (directPush (x:=rawCell292) (by decide +kernel) p63 (directPush (x:=rawCell293) (by decide +kernel) q229 (directPush (x:=rawCell294) (by decide +kernel) q230 (directPush (x:=rawCell295) (by decide +kernel) p64 (directPush (x:=rawCell296) (by decide +kernel) q231 (directPush (x:=rawCell297) (by decide +kernel) p65 (directPush (x:=rawCell298) (by decide +kernel) q232 (directPush (x:=rawCell299) (by decide +kernel) p66 (directPush (x:=rawCell300) (by decide +kernel) q233 (directPush (x:=rawCell301) (by decide +kernel) p67 (directPush (x:=rawCell302) (by decide +kernel) q234 (directPush (x:=rawCell303) (by decide +kernel) q235 (directPush (x:=rawCell304) (by decide +kernel) q236 (directPush (x:=rawCell305) (by decide +kernel) q237 (directPush (x:=rawCell306) (by decide +kernel) q238 (directPush (x:=rawCell307) (by decide +kernel) q239 (directPush (x:=rawCell308) (by decide +kernel) q240 (directPush (x:=rawCell309) (by decide +kernel) q241 (directPush (x:=rawCell310) (by decide +kernel) q242 (directPush (x:=rawCell311) (by decide +kernel) q243 (directPush (x:=rawCell312) (by decide +kernel) q244 (directPush (x:=rawCell313) (by decide +kernel) q245 (directPush (x:=rawCell314) (by decide +kernel) q246 (directPush (x:=rawCell315) (by decide +kernel) q247 (directPush (x:=rawCell316) (by decide +kernel) q248 (directPush (x:=rawCell317) (by decide +kernel) q249 (directPush (x:=rawCell318) (by decide +kernel) q250 (directPush (x:=rawCell319) (by decide +kernel) q251 (Short.empty s stream stride))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩
def rawCell320 : ℕ := by
  run_tac
    let w := short (thin 10 0x1548a1d5794e0534320da84da135d1956ba342d6aa6dae8df350a9c6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t252 : ℕ := Short.expand stream stride rawCell320
lemma q252 : Good s t252 := shift hs t252 2099200 0x1ae90074e500030020460057d7000e0020b500583a00190020cf00585e00130031b20031a5001a002e58003202001a002e700032040015003064003333001a002eaa0032ea00010030660033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell321 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc8000058000201b00000b800008000000000000000000000003cc0000000000000000000000,3), (0x74df7988ae8043655331aa80d0000006000000000000002040e00a00000500120048000000002800,4), (0x13,5)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v68 : ℕ := Short.expand stream stride rawCell321
lemma p68 : Good s v68 := Short.verify (d:=stride) hs stream_ok v68 [(0xc8000058000201b00000b800008000000000000000000000003cc0000000000000000000000,packedGroup3), (0x74df7988ae8043655331aa80d0000006000000000000002040e00a00000500120048000000002800,group4)] (Packet.add 19 q252 (partial_zero s)) (by decide +kernel)
def rawCell322 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path6 (← fetch 299)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t253 : ℕ := Short.expand stream stride rawCell322
lemma q253 : Good s t253 := Packet.move hs ready path6_sound t253 p66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell323 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 290)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t254 : ℕ := Short.expand stream stride rawCell323
lemma q254 : Good s t254 := Packet.move hs ready path9_sound t254 p62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell324 : ℕ := by
  run_tac
    let w := short (thin 10 0x27ca1828a0e6362b203284cccf5d1afeba539d6a6e7ae8d5750aa86a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t255 : ℕ := Short.expand stream stride rawCell324
lemma q255 : Good s t255 := shift hs t255 1114113 0x16360074e500030020b30057d7000e001bcd00583a001900207b00585e0013002e610031a5001a002e8d003202001a0030670032040015002ea1003333001a002e830032ea000100307e0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell325 : ℕ := by
  run_tac
    let w := short (thin 10 0x234a181720eab62b2c6c54cc875d299eba35fd6aa65ae8dcf509aaea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t256 : ℕ := Short.expand stream stride rawCell325
lemma q256 : Good s t256 := shift hs t256 1114144 0x16240074e500030020900057d7000e00204d00583a0019001bcd00585e0013002e4f0031a5001a003061003202001a002e8d0032040015003060003333001a002ea10032ea0001002e830033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell326 : ℕ := by
  run_tac
    let w := short (thin 28 0xf7290990514148ae04694909f2a40ea554bf0a522020fa9c2b005c8341450d52494759728ac5e50aad8ab31b14d01941ad0fae0c875b999eaf533d526bfacd4e759997ebb09ed66695ad14cb529b9ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t257 : ℕ := Short.expand stream stride rawCell326
lemma q257 : Good s t257 := shift hs t257 1114112 0x168e0074e50008001a5f0057d700050015e90057fa001c00162400583a000900163600585e001200160c00323f0015001893003192000a0024a2003290000f0020330031f40018002090003202000d0020b3003204001a001fe00032a90007001b2e00321e0005001bc6003248000200204d0033330016001bcd0032ea000d00207b0033b6000d0031b50016ab0018002e4f0012d80017002e6100130d000f0030610017b80009002e8d0013d100130030670017f60013002e5d0017f4001b002bcc0013bb0013002e78001826001400306000235e0005002ea1001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell327 : ℕ := by
  run_tac
    let w := short (thin 40 0x940960990528148ac04695709f294c7329c1d4a93f395d8262865f8548ceca49e415241e43148c5340a50c80420244043d53853c0b90b028a10a49286b2e5358bcac55b14863629a032875a1f5328a6a352ed4c643ac8ccf5ba89ea9343d76a0ba88d7f5129ceab32fd4213da8cd2b55a996a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t258 : ℕ := Short.expand stream stride rawCell327
lemma q258 : Good s t258 := shift hs t258 1114112 0x140c00587b0010001a5f0057d7000a0015e90057fa001800162400583a001700163600585e000a00110500349f000700160c00323f0012001d7e0031ac001d001dbd0031a8000300189300319200120018d20031cd000900195f0031ba00120024800031a60018001fdd0031a5000d00208b0031db001900206a0031f900020024a2003290001e0020330031f4000f00209000320200160020b30032040010001fe00032a90003001b2e00321e000d001bc6003248001800204d0033330008001bcd0032ea000d00207b0033b6001d0031b50016ab000600304200127c000300305c0012fc0006002e4f0012d80012002e6100130d0017003041001a5b0009002e710015e2001b003033001a890002002e8d0013d100020030670017f6000b002e5d0017f40001002bcc0013bb0003002e78001826000b00306000235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell328 : ℕ := by
  run_tac
    let w := short (thin 35 0x1ee50934cae2641440522b611a55827ca6b1ccb5075294fce528bf0aaa0f21802940a01080910109d4e14902e4300a2846924aa2cb94262f29956c5198d8a580ca0b687d4ea17ae144f5d9a1eb3505d68665ae0d1758a99eae35fd56a73aaccbf5e04f6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t259 : ℕ := Short.expand stream stride rawCell328
lemma q259 : Good s t259 := shift hs t259 1114112 0x168e0074e50002001a6a0057e4001c001a5f0057d700040015e90057fa001b00162400583a001600163600585e000d00110500349f001500160c00323f000a001d7e0031ac000a00189300319200150024800031a6001800208b0031db000500206a0031f900020024a200329000130020330031f4000900209000320200180020b30032040011001fe00032a90014001b2e00321e0002001bc6003248000c00204d0033330006001bcd0032ea000b00207b0033b6000b0031b50016ab00070030390016fc0018003041001a5b001b002e710015e20013003033001a890014002e6000139a0018002e7300139700110030610017b8000e002e8d0013d1000b0030670017f6000b002e5d0017f4001c002bcc0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell329 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 175)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t260 : ℕ := Short.expand stream stride rawCell329
lemma q260 : Good s t260 := Packet.move hs ready path9_sound t260 q147 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell330 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path6 (← fetch 181)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t261 : ℕ := Short.expand stream stride rawCell330
lemma q261 : Good s t261 := Packet.move hs ready path6_sound t261 q152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell331 : ℕ := by
  run_tac
    let w := short (thin 10 0x1320a1a2020e02e4320a284d5335d2a5eba53fd6aa67ae8d7f50a9cea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t262 : ℕ := Short.expand stream stride rawCell331
lemma q262 : Good s t262 := shift hs t262 1146880 0x1a5f0074e500030024a20057d7000e00209000583a00190020b300585e001300307a0031a5001a003079003202001a00306d0032040015003061003333001a002e8d0032ea00010030670033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell332 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x99c74b020000000000000000000000000000000000000000000000000000000000,4), (0xe79e45130336400,5)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v69 : ℕ := Short.expand stream stride rawCell332
lemma p69 : Good s v69 := Short.verify (d:=stride) hs stream_ok v69 [(0x99c74b020000000000000000000000000000000000000000000000000000000000,group4)] (Packet.add 25 q253 (Packet.add 6 q254 (Packet.add 3 q255 (Packet.add 24 q256 (Packet.add 4 q257 (Packet.add 10 q258 (Packet.add 4 q259 (Packet.add 15 q260 (Packet.add 30 q261 (Packet.add 28 q262 (partial_zero s))))))))))) (by decide +kernel)
def rawCell333 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 286)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t263 : ℕ := Short.expand stream stride rawCell333
lemma q263 : Good s t263 := Packet.move hs ready path9_sound t263 p60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell334 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path12 (← fetch 273)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t264 : ℕ := Short.expand stream stride rawCell334
lemma q264 : Good s t264 := Packet.move hs ready path12_sound t264 p56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell335 : ℕ := by
  run_tac
    let w := short (thin 10 0x148a1d4e14e5972b2c5e54d42f5d1996ba345d6a65fae827b509a56a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t265 : ℕ := Short.expand stream stride rawCell335
lemma q265 : Good s t265 := shift hs t265 1115136 0x15e90074e500030020330057d7000e001b2e00583a0019001bc600585e00130030390031a5001a002e60003202001a002e730032040015002e5d003333001a002bcc0032ea0001002e780033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell336 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x50000078000701400000500001800000000000000000000000c381a05800000000000000000,3), (0x857d97d47828324bcf5e004020000004800e0000001a005440783600000d000e0000000000001c00,4), (0xbe4d58c9707b8990099c,5)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v70 : ℕ := Short.expand stream stride rawCell336
lemma p70 : Good s v70 := Short.verify (d:=stride) hs stream_ok v70 [(0x50000078000701400000500001800000000000000000000000c381a05800000000000000000,packedGroup3), (0x857d97d47828324bcf5e004020000004800e0000001a005440783600000d000e0000000000001c00,group4)] (Packet.add 6 q263 (Packet.add 25 q264 (Packet.add 2 q253 (Packet.add 25 q255 (Packet.add 4 q256 (Packet.add 14 q257 (Packet.add 15 q258 (Packet.add 23 q265 (Packet.add 16 q259 (Packet.add 11 q260 (Packet.add 18 q261 (Packet.add 17 q262 (Packet.add 21 p69 (Packet.add 28 q252 (Packet.add 12 p68 (partial_zero s)))))))))))))))) (by decide +kernel)
def rawCell337 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path6 (← fetch 295)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t266 : ℕ := Short.expand stream stride rawCell337
lemma q266 : Good s t266 := Packet.move hs ready path6_sound t266 p64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell338 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xa800004c000440000000e000010000000000000000000000006bc1604800000000000000000,3), (0xf1de634e657d9ee05dd10000c0000004800a80000008004200e8300000030036001c000000002000,4), (0x309a00e9ea8abe56090218d,5)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v71 : ℕ := Short.expand stream stride rawCell338
lemma p71 : Good s v71 := Short.verify (d:=stride) hs stream_ok v71 [(0xa800004c000440000000e000010000000000000000000000006bc1604800000000000000000,packedGroup3), (0xf1de634e657d9ee05dd10000c0000004800a80000008004200e8300000030036001c000000002000,group4)] (Packet.add 24 q266 (Packet.add 7 q263 (Packet.add 8 q253 (Packet.add 9 q255 (Packet.add 16 q256 (Packet.add 21 q257 (Packet.add 28 q258 (Packet.add 20 q265 (Packet.add 11 q259 (Packet.add 5 q260 (Packet.add 10 q261 (Packet.add 29 q262 (Packet.add 9 p69 (Packet.add 13 q252 (Packet.add 12 p68 (Packet.add 9 p70 (partial_zero s))))))))))))))))) (by decide +kernel)
def rawCell339 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path3 (← fetch 299)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t267 : ℕ := Short.expand stream stride rawCell339
lemma q267 : Good s t267 := Packet.move hs ready path3_sound t267 p66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell340 : ℕ := by
  run_tac
    let w := short (thin 10 0x2aba51a8014e9782b34b254e7790d15c6ba2d6d6a9d3ae93a350a77ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t268 : ℕ := Short.expand stream stride rawCell340
lemma q268 : Good s t268 := shift hs t268 33554466 0x157a0074e50003001a970057d7000e001f0f00583a0019001ff000585e0013002a400031a5001a002de6003202001a002e040032040015003017003333001a0030160032ea000100301d0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell341 : ℕ := by
  run_tac
    let w := short (thin 10 0x2a5251a4514e99a2b32f054e8110d177eba2b8d6a9bbae93a750a746a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t269 : ℕ := Short.expand stream stride rawCell341
lemma q269 : Good s t269 := shift hs t269 33554497 0x15600074e50003001a210057d7000e001f3100583a0019001f0f00585e0013002a660031a5001a002e1d003202001a002de6003204001500300b003333001a0030170032ea00010030160033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell342 : ℕ := by
  run_tac
    let w := short (thin 28 0x1d29136b2968da5e1f0949a94964784556448a544214f3ed2b1214535228ad4629478e828a936508d910b4cd14d97829a3dbae08335bd0220f49fd525dfaccae359a63ebb2c8d66607ad186f52a6eea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t270 : ℕ := Short.expand stream stride rawCell342
lemma q270 : Good s t270 := shift hs t270 33554496 0x15b40074e500080014810057d700050015020057fa001c00197800583a000900156000585e001200195900323f0015001ea9003192000a001e1b003290000f0019840031f40018001ea1003202000d001a21003204001a001e5c0032a90007001e7f00321e0005001a3200324800020023c60033330016001f310032ea000d001f0f0033b6000d002d1b0016ab0018002d3a0012d80017002a6600130d000f002fcd0017b80009002e1d0013d10013002de60017f60013002ff50017f4001b002df60013bb0013002e31001826001400314900235e000500300b001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell343 : ℕ := by
  run_tac
    let w := short (thin 40 0x4cb2a136b2aa8da5c1f0957a9495535729cf08a946b15d923287224548b6104cee1523c62b08345362a4aca1c1428842bc7da53e428ab2451508c52871d053526cac1b220899a29b2f05747b7530f66a39d140c419aca8110ba436a9281d76499a88bbf5115c6ab4c7d42591a8cc0f55b0dea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t271 : ℕ := Short.expand stream stride rawCell343
lemma q271 : Good s t271 := shift hs t271 33554496 0x1a6200587b00100014810057d7000a0015020057fa001800197800583a001700156000585e000a00147700349f000700195900323f0012001e6d0031ac001d001eba0031a80003001ea9003192001200233a0031cd0009001f730031ba001200195d0031a600180019b10031a5000d001e400031db00190019cf0031f90002001e1b003290001e0019840031f4000f001ea10032020016001a210032040010001e5c0032a90003001e7f00321e000d001a3200324800180023c60033330008001f310032ea000d001f0f0033b6001d002d1b0016ab0006002d1a00127c0003002a330012fc0006002d3a0012d80012002a6600130d0017002fb4001a5b0009002daf0015e2001b002d7a001a890002002e1d0013d10002002de60017f6000b002ff50017f40001002df60013bb0003002e31001826000b00314900235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell344 : ℕ := by
  run_tac
    let w := short (thin 10 0x29ba51a1914e4f62b327c54c8835d51ba1a25bd6a607ae8b8750a5e6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t272 : ℕ := Short.expand stream stride rawCell344
lemma q272 : Good s t272 := shift hs t272 33555458 0x153a0074e500030019c90057d7000e001a8d00583a0019001ed500585e0013002d4e0031a5001a002a99003202001a002d890032040015002e31003333001a002e0f0032ea0001002fea0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell345 : ℕ := by
  run_tac
    let w := short (thin 10 0x195e5180194e49b2b29ec54e7a50d52f21aa3742a591ae8c0f50970ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t273 : ℕ := Short.expand stream stride rawCell345
lemma q273 : Good s t273 := shift hs t273 33555489 0x11230074e5000300159a0057d7000e001a3200583a0019001a8d00585e0013002a4b0031a5001a002ac0003202001a002a990032040015002df6003333001a002e310032ea0001002e0f0033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell346 : ℕ := by
  run_tac
    let w := short (thin 10 0x28da519f694e8e82b293654c8035d13febaa5e42a98fae8b2350981ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t274 : ℕ := Short.expand stream stride rawCell346
lemma q274 : Good s t274 := shift hs t274 33555520 0x15020074e500030019840057d7000e001e7f00583a0019001a3200585e0013002d2e0031a5001a002dad003202001a002ac00032040015002ff5003333001a002df60032ea0001002e310033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell347 : ℕ := by
  run_tac
    let w := short (thin 28 0x6bb950bab29674a5e51b4a96579654e52d6408a51fa14f4292b07da53400cad47c1478c528a9cc50a3a0ab24d94d4f629b27e8608035bcf4a0f27fd534bc84e8dd09a57ebb2c2d66595ad131f529646a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t275 : ℕ := Short.expand stream stride rawCell347
lemma q275 : Good s t275 := shift hs t275 33555488 0x11870074e500080010a10057d7000500149e0057fa001c00150200583a000900112300585e001200153e00323f0015001e99003192000a00198b003290000f0019c00031f40018001984003202000d00159a003204001a001e8f0032a90007001e5c00321e0005001a7d0032480002001e7f0033330016001a320032ea000d001a8d0033b6000d0029a10016ab0018002d2e0012d80017002a4b00130d000f002dad0017b80009002ac00013d10013002a990017f60013002fdd0017f4001b002df00013bb0013002df80018260014002ff500235e0005002df6001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell348 : ℕ := by
  run_tac
    let w := short (thin 40 0x282a0bab2aa74a5c51b4b7657954b0529e9ca591e995d48e28720454a448a4a8c1529c49706b8535068acd2e4a23f42bc85253cfb4ab0019508f828718a535398ac47414849b29a9ec5764fd034a420360e40c401aca7a50b9066a9a044373bc80a9790151ba0b4afd42585a8cb2b55a63ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t276 : ℕ := Short.expand stream stride rawCell348
lemma q276 : Good s t276 := shift hs t276 33555488 0x15bf00587b00100010a10057d7000a00149e0057fa001800150200583a001700112300585e000a00104e00349f000700153e00323f001200196a0031ac001d001a250031a80003001e990031920012001ea90031cd0009001aaf0031ba00120014900031a600180018f30031a5000d0019b10031db00190015280031f9000200198b003290001e0019c00031f4000f001984003202001600159a0032040010001e8f0032a90003001e5c00321e000d001a7d0032480018001e7f0033330008001a320032ea000d001a8d0033b6001d0029a10016ab00060029aa00127c00030026700012fc0006002d2e0012d80012002a4b00130d0017002d3a001a5b0009002a660015e2001b002a40001a890002002ac00013d10002002a990017f6000b002fdd0017f40001002df00013bb0003002df8001826000b002ff500235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell349 : ℕ := by
  run_tac
    let w := short (thin 10 0x281e51a0894e4e62b32ce54c9135d514a1a27ed6a585ae8b2b50a43ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t277 : ℕ := Short.expand stream stride rawCell349
lemma q277 : Good s t277 := shift hs t277 33556481 0x14d30074e500030019a80057d7000e001a7d00583a0019001efe00585e0013002d720031a5001a002a8b003202001a002dac0032040015002df0003333001a002df80032ea0001002fb50033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell350 : ℕ := by
  run_tac
    let w := short (thin 10 0x274a51a1494e8c52b29cc54c9035d11febaa2942a95fae8b0b509656a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t278 : ℕ := Short.expand stream stride rawCell350
lemma q278 : Good s t278 := shift hs t278 33556512 0x149e0074e500030019c00057d7000e001e5c00583a0019001a7d00585e0013002d6e0031a5001a002d6d003202001a002a8b0032040015002fdd003333001a002df00032ea0001002df80033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell351 : ℕ := by
  run_tac
    let w := short (thin 28 0x85291391294e0cae4e94a9a079654512d4bdd0545c94f8ce2b0852535044ad1552078f828b2ec50a314ab27314d96729a31dae09035b9226af23fd5345284c9fb59a56ebb2add66957ad12bf529616a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t279 : ℕ := Short.expand stream stride rawCell351
lemma q279 : Good s t279 := shift hs t279 33556480 0x161c0074e500080014940057d7000500191a0057fa001c00149e00583a00090014d300585e00120014f400323f0015002359003192000a001e50003290000f001e650031f400180019c0003202000d0019a8003204001a00230c0032a90007001e8f00321e0005001f0d0032480002001e5c0033330016001a7d0032ea000d001efe0033b6000d002cbc0016ab0018002d6e0012d80017002d7200130d000f002d6d0017b80009002a8b0013d10013002dac0017f60013002fdb0017f4001b002ddb0013bb0013002fd90018260014002fdd00235e0005002df0001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell352 : ℕ := by
  run_tac
    let w := short (thin 40 0x3d72a13912a8e0cac4e94b7a07954b3729e8a25943b15d91f2865ee84a408a4cbf9523292b10d0534d70ac9e69428b92bd19c53d0a4ab2089502aa4071f05365d8ac4629484e629b2ce57463b5349ca0393640c481ac89135b9006a99e9436441a8a8a50113f6ab4add4255ba8d2af55a57ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t280 : ℕ := Short.expand stream stride rawCell352
lemma q280 : Good s t280 := shift hs t280 33556480 0x196e00587b00100014940057d7000a00191a0057fa001800149e00583a00170014d300585e000a00106700349f00070014f400323f0012001e0d0031ac001d001eb60031a800030023590031920012001e990031cd0009001f160031ba00120018c00031a60018001dff0031a5000d0018f30031db00190019640031f90002001e50003290001e001e650031f4000f0019c000320200160019a8003204001000230c0032a90003001e8f00321e000d001f0d0032480018001e5c0033330008001a7d0032ea000d001efe0033b6001d002cbc0016ab000600299b00127c00030029980012fc0006002d6e0012d80012002d7200130d0017002d2e001a5b0009002a4b0015e2001b002d4e001a890002002a8b0013d10002002dac0017f6000b002fdb0017f40001002ddb0013bb0003002fd9001826000b002fdd00235e0001 40 545 p14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell353 : ℕ := by
  run_tac
    let w := short (thin 10 0xe0ca1c6714e8f82b32ec54d1475d1406ba2a7d6a95bae8ab750a55ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t281 : ℕ := Short.expand stream stride rawCell353
lemma q281 : Good s t281 := shift hs t281 33557504 0x191a0074e50003001e650057d7000e001e8f00583a0019001f0d00585e0013002f7f0031a5001a002dae003202001a002dd50032040015002fdb003333001a002ddb0032ea0001002fd90033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell354 : ℕ := by
  run_tac
    let w := short (thin 35 0x10a50a4da5e4e44a43832b73a52da81e56acdcb5a289550ec528bdd0a99495835c28a79a50a2e4a9c671494292b0822544aa90a47c14297629918a519398a5cb394b18ed4e8a3ae08035dcf4a13220d68501ae0a9f5891feaea294164fdaad2b75e156ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t282 : ℕ := Short.expand stream stride rawCell354
lemma q282 : Good s t282 := shift hs t282 33556480 0x161c0074e500020014020057e4001c0014940057d7000400191a0057fa001b00149e00583a00160014d300585e000d00106700349f00150014f400323f000a001e0d0031ac000a00235900319200150018c00031a600180018f30031db00050019640031f90002001e500032900013001e650031f400090019c000320200180019a8003204001100230c0032a90014001e8f00321e0002001f0d003248000c001e5c0033330006001a7d0032ea000b001efe0033b6000b002cbc0016ab0007002f7f0016fc0018002d2e001a5b001b002a4b0015e20013002d4e001a890014002dae00139a0018002dd50013970011002d6d0017b8000e002a8b0013d1000b002dac0017f6000b002fdb0017f4001c002ddb0013bb0001 35 523 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell355 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path15 (← fetch 46)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t283 : ℕ := Short.expand stream stride rawCell355
lemma q283 : Good s t283 := Packet.move hs ready path15_sound t283 q30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell356 : ℕ := by
  run_tac
    let w := short (thin 10 0x283a51c8994e5002b336254e4e10d15eeba4a8d6a571ae8b5b50a49ea1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t284 : ℕ := Short.expand stream stride rawCell356
lemma q284 : Good s t284 := shift hs t284 33587202 0x14da0074e50003001eaa0057d7000e001a9700583a0019001f4800585e001300299a0031a5001a002deb003202001a002fd60032040015002de6003333001a002e040032ea0001002fc10033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell357 : ℕ := by
  run_tac
    let w := short (thin 10 0x18f251a2414e48a2b2a0054d8390d149eba2bdd6a5dfae8ae35096b6a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t285 : ℕ := Short.expand stream stride rawCell357
lemma q285 : Good s t285 := shift hs t285 33587233 0x11080074e500030019df0057d7000e001a2100583a0019001a9700585e00130026700031a5001a002dc1003202001a002deb0032040015002e1d003333001a002de60032ea0001002e040033b60001 10 162 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
