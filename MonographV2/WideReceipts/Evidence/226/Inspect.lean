module
import all BReflection.TransferWideSoundness
import all BReflection.TransferWideChunk
import all BReflection.TransferWideChunkSoundness
import all BReflection.TransferWideNodeSoundness
import all BReflection.WidePacketArithmetic
import all BReflection.WordPermutation
import all BReflection.WidePacketLinear
import all BReflection.WidePacketShift
import all BReflection.WidePacketBridge
import all BReflection.WidePacketPacked
import all BReflection.WordAction
import all NW226.Prepare
import all NW226.Original
import all NW226.Routes
import all NW226.Block0000
import all NW226.Block0001
import all NW226.Block0002
import all NW226.Block0003
import all NW226.Block0004
import all NW226.Block0005
import all NW226.Block0006
import all NW226.Block0007
import all NW226.Block0008
import all NW226.Block0009
import all NW226.Block0010
import all NW226.Block0011
import all NW226.Block0012
import all NW226.Block0013
import all NW226.Block0014
import all NW226.Final
import Lean
open Lean
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferWideSoundness,`BReflection.TransferWideChunk,`BReflection.TransferWideChunkSoundness,`BReflection.TransferWideNodeSoundness,`BReflection.WidePacketArithmetic,`BReflection.WordPermutation,`BReflection.WidePacketLinear,`BReflection.WidePacketShift,`BReflection.WidePacketBridge,`BReflection.WidePacketPacked,`BReflection.WordAction,`NW226.Prepare,`NW226.Original,`NW226.Routes,`NW226.Block0000,`NW226.Block0001,`NW226.Block0002,`NW226.Block0003,`NW226.Block0004,`NW226.Block0005,`NW226.Block0006,`NW226.Block0007,`NW226.Block0008,`NW226.Block0009,`NW226.Block0010,`NW226.Block0011,`NW226.Block0012,`NW226.Block0013,`NW226.Block0014,`NW226.Final]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless selected.contains m do continue
    let mut codes := ""
    let mut total := 0
    let mut proofs := 0
    for ci in data.constants do
      let name := ci.name
      if let .axiomInfo _ := ci then
        throwError "new axiom {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {name}"
      let a : Nat := if axs.contains `propext then 1 else 0
      let b : Nat := if axs.contains `Classical.choice then 2 else 0
      let c : Nat := if axs.contains `Quot.sound then 4 else 0
      let d : Nat := if ci.isTheorem then 8 else 0
      if ci.isTheorem then
        proofs := proofs + 1
      codes := codes.push (Char.ofNat (65+a+b+c+d))
      total := total + 1
    logInfo s!"AUDIT {m} {total} {proofs} {codes}"

#print axioms MultiplicationBudget.BReflection.TransferWide.System226.sys226_reflection_tenth_complete_te0100w_unit_ideal
