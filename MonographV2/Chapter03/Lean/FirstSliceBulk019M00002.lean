module
public import FirstSliceBulk019M00001
meta import FirstSliceDirect019
meta import FirstSliceRoute019C
meta import Lean
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def rawCell418 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path15 (← fetch 203)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t346 : ℕ := Short.expand stream stride rawCell418
lemma q346 : Good s t346 := Packet.move hs ready path15_sound t346 p36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell419 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path15 (← fetch 205)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t347 : ℕ := Short.expand stream stride rawCell419
lemma q347 : Good s t347 := Packet.move hs ready path15_sound t347 p37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell420 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0x240410060ac007056a301806502a5880c0b5d30107d1cc6b7e470065c1402800000000000000000,3), (0xc8533073d1bd209b6d7206f73002e005400d0000002a004f60581200000f002e004800003a04a01a,4), (0x3294e7f63d5e29b294dceda85ae19c7cf2d8345c36e9332e9ee15c30abcc8000055f7ab49800533d,5), (0x1d618b1c93914335ebb3ca949f16d1df349c389720f66,6)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v72 : ℕ := Short.expand stream stride rawCell420
lemma p72 : Good s v72 := Short.verify (d:=stride) hs stream_ok v72 [(0x240410060ac007056a301806502a5880c0b5d30107d1cc6b7e470065c1402800000000000000000,packedGroup3), (0xc8533073d1bd209b6d7206f73002e005400d0000002a004f60581200000f002e004800003a04a01a,group4), (0x3294e7f63d5e29b294dceda85ae19c7cf2d8345c36e9332e9ee15c30abcc8000055f7ab49800533d,group5)] (Packet.join (Packet.add 6 q312 (Packet.add 27 q313 (Packet.add 3 q314 (Packet.add 4 q315 (Packet.add 23 q316 (Packet.add 4 q317 (Packet.add 14 q318 (Packet.add 24 q319 (Packet.add 9 q320 (Packet.add 26 q321 (Packet.add 28 q322 (Packet.add 27 q323 (Packet.add 17 q324 (Packet.add 22 q325 (Packet.add 5 q326 (Packet.add 30 q327 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 9 q328 (Packet.add 10 q329 (Packet.add 10 q330 (Packet.add 25 q331 (Packet.add 19 q332 (Packet.add 29 q333 (Packet.add 26 q334 (Packet.add 11 q335 (Packet.add 19 q336 (Packet.add 1 q337 (Packet.add 5 q338 (Packet.add 18 q339 (Packet.add 19 q340 (Packet.add 4 q341 (Packet.add 7 q342 (Packet.add 22 q343 (partial_zero s))))))))))))))))) (Packet.add 24 q344 (Packet.add 16 q345 (Packet.add 21 q346 (Packet.add 3 q347 (partial_zero s))))))) (by decide +kernel)
def rawCell421 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path6 (← fetch 176)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t348 : ℕ := Short.expand stream stride rawCell421
lemma q348 : Good s t348 := Packet.move hs ready path6_sound t348 p28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell422 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path9 (← fetch 167)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t349 : ℕ := Short.expand stream stride rawCell422
lemma q349 : Good s t349 := Packet.move hs ready path9_sound t349 p27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell423 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w := shiftedRow path15 (← fetch 151)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t350 : ℕ := Short.expand stream stride rawCell423
lemma q350 : Good s t350 := Packet.move hs ready path15_sound t350 q125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell424 : ℕ := by
  run_tac
    let w := short (thin 28 0xa5e9511b729652e5e4b4ca99d596538b2d6288a53f394f4142b0700534d98ad3ef14735d28a72c50a1ccab1ff14d8a029a953ae084b5b910eaf1edd532e284c7eb598e4ebb9e3426423ad1173529276a1)
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def t351 : ℕ := Short.expand stream stride rawCell424
lemma q351 : Good s t351 := shift hs t351 35651584 0x152a0074e500080013a70057d700050014170057fa001c00143500583a00090014a100585e001200149100323f0015001e39003192000a001d7e003290000f0019ab0031f40018001917003202000d0018fd003204001a001d750032a900070018f400321e000500192d0032480002001e0a00333300160019950032ea000d001e370033b6000d002fd70016ab0018002d400012d80017002d4f00130d000f002d1b0017b800090029d30013d10013002d280017f60013002cf70017f4001b002a450013bb0013002d3f0018260014002f8a00235e0005002d7c001eea0001 28 420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rawCell425 : ℕ := by
  run_tac
    let fetch : ℕ → Lean.Elab.Tactic.TacticM ℕ := fun n => do
      if n < 287 then return initialCells[n]!
      let id := Lean.Name.str `MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix ("rawCell" ++ toString n)
      let some e := (← Lean.getConstInfo id).value? | throwError "missing vector"
      let some a := e.consumeMData.rawNatLit? | throwError "not a literal"
      return a
    let w ← proposedRow fetch [(0xc03c002085416022db0500a281d8c01807a365bb0270c29bac58a9280b00000000000000000000,3), (0x584813f8f34b55b9049206f1e003a006800e00000018003ca01012000015000e003800001406d815,4), (0x8ad0bd4a287473d4919b970b4a04c034153f3822edefe7471335479eac07c0000e38b79a18f00022,5), (0x3a936d0b204568685d6f658023d80a2b328b84f310c26b148a0,6)]
    Lean.Elab.Tactic.closeMainGoal `packed (Lean.mkRawNatLit w)
def v73 : ℕ := Short.expand stream stride rawCell425
lemma p73 : Good s v73 := Short.verify (d:=stride) hs stream_ok v73 [(0xc03c002085416022db0500a281d8c01807a365bb0270c29bac58a9280b00000000000000000000,packedGroup3), (0x584813f8f34b55b9049206f1e003a006800e00000018003ca01012000015000e003800001406d815,group4), (0x8ad0bd4a287473d4919b970b4a04c034153f3822edefe7471335479eac07c0000e38b79a18f00022,group5)] (Packet.join (Packet.add 27 q348 (Packet.add 4 q349 (Packet.add 21 q350 (Packet.add 5 q313 (Packet.add 18 q314 (Packet.add 2 q315 (Packet.add 11 q316 (Packet.add 19 q317 (Packet.add 16 q318 (Packet.add 1 q319 (Packet.add 17 q320 (Packet.add 25 q321 (Packet.add 19 q322 (Packet.add 16 q323 (Packet.add 11 q324 (Packet.add 20 q325 (partial_zero s))))))))))))))))) (Packet.join (Packet.add 12 q326 (Packet.add 22 q327 (Packet.add 2 q328 (Packet.add 5 q329 (Packet.add 27 q331 (Packet.add 3 q332 (Packet.add 1 q333 (Packet.add 11 q335 (Packet.add 3 q351 (Packet.add 22 q336 (Packet.add 23 q337 (Packet.add 21 q338 (Packet.add 11 q339 (Packet.add 8 q340 (Packet.add 3 q341 (Packet.add 26 q342 (partial_zero s))))))))))))))))) (Packet.add 10 q343 (Packet.add 4 q344 (Packet.add 16 q345 (Packet.add 12 q346 (Packet.add 1 q347 (Packet.add 13 p72 (partial_zero s))))))))) (by decide +kernel)
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
