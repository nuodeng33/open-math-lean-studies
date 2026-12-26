module

import all OriginalBlocks.BlockCap
import all OriginalBlocks.Conditional
import all OriginalBlocks.Expose
import all OriginalBlocks.Fibers
import all OriginalBlocks.Final
import all OriginalBlocks.Geometric
import all OriginalBlocks.Main
import all OriginalBlocks.Sorted
import all OriginalBlocks.Tail
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`OriginalBlocks).isPrefixOf n
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless localMod mod do continue
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let deps := info.getUsedConstantsAsSet.toList.filter fun c =>
        match env.getModuleIdxFor? c with
        | some i => localMod env.header.moduleNames[i]! ||
            (`OriginalOuter).isPrefixOf env.header.moduleNames[i]! ||
            (`WeightedSinc).isPrefixOf env.header.moduleNames[i]! ||
            (`FourierSharing).isPrefixOf env.header.moduleNames[i]! ||
            (`WideWeightedActivation).isPrefixOf env.header.moduleNames[i]! ||
            (`DiscreteFourier).isPrefixOf env.header.moduleNames[i]! ||
            (`ActivationPartition).isPrefixOf env.header.moduleNames[i]! ||
            (`WidePhasePacking).isPrefixOf env.header.moduleNames[i]! ||
            (`ActivationBudget).isPrefixOf env.header.moduleNames[i]! ||
            (`ActivationGeometry).isPrefixOf env.header.moduleNames[i]! ||
            (`ActivationGrowth).isPrefixOf env.header.moduleNames[i]! ||
            (`FrequencyPacking).isPrefixOf env.header.moduleNames[i]! ||
            (`WeightedActivation).isPrefixOf env.header.moduleNames[i]!
        | none => false
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString)),
        ("uses", toJson ((deps.mergeSort Name.lt).map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
