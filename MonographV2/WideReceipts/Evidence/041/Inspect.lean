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
import all NW041.Prepare
import all NW041.Original
import all NW041.Routes
import all NW041.Block0000
import all NW041.Block0001
import all NW041.Block0002
import all NW041.Block0003
import all NW041.Block0004
import all NW041.Block0005
import all NW041.Block0006
import all NW041.Block0007P000
import all NW041.Block0007P001
import all NW041.Block0007P002
import all NW041.Block0007
import all NW041.Block0008P000
import all NW041.Block0008P001
import all NW041.Block0008P002
import all NW041.Block0008P003
import all NW041.Block0008P004
import all NW041.Block0008
import all NW041.Block0009P000
import all NW041.Block0009P001
import all NW041.Block0009P002
import all NW041.Block0009
import all NW041.Final
import Lean
open Lean
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferWideSoundness,`BReflection.TransferWideChunk,`BReflection.TransferWideChunkSoundness,`BReflection.TransferWideNodeSoundness,`BReflection.WidePacketArithmetic,`BReflection.WordPermutation,`BReflection.WidePacketLinear,`BReflection.WidePacketShift,`BReflection.WidePacketBridge,`BReflection.WidePacketPacked,`BReflection.WordAction,`NW041.Prepare,`NW041.Original,`NW041.Routes,`NW041.Block0000,`NW041.Block0001,`NW041.Block0002,`NW041.Block0003,`NW041.Block0004,`NW041.Block0005,`NW041.Block0006,`NW041.Block0007P000,`NW041.Block0007P001,`NW041.Block0007P002,`NW041.Block0007,`NW041.Block0008P000,`NW041.Block0008P001,`NW041.Block0008P002,`NW041.Block0008P003,`NW041.Block0008P004,`NW041.Block0008,`NW041.Block0009P000,`NW041.Block0009P001,`NW041.Block0009P002,`NW041.Block0009,`NW041.Final]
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

#print axioms MultiplicationBudget.BReflection.TransferWide.System041.sys041_reflection_balanced_complete_pdb00_unit_ideal
