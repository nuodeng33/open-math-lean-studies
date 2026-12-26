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
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferWideSoundness, `BReflection.TransferWideChunk, `BReflection.TransferWideChunkSoundness, `BReflection.TransferWideNodeSoundness, `BReflection.WidePacketArithmetic, `BReflection.WordPermutation, `BReflection.WidePacketLinear, `BReflection.WidePacketShift, `BReflection.WidePacketBridge, `BReflection.WidePacketPacked, `BReflection.WordAction]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless selected.contains mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms {name} {axs}"
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
