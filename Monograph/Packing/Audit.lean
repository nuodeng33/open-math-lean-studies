module

import all Packing.Atom
import all Packing.Average
import all Packing.Cascade
import all Packing.Character
import all Packing.Clock
import all Packing.Coin
import all Packing.Concentration
import all Packing.Decay
import all Packing.Delete
import all Packing.Differences
import all Packing.Distribution
import all Packing.Efficient
import all Packing.Greedy
import all Packing.Groups
import all Packing.Kernel
import all Packing.KernelMean
import all Packing.Law
import all Packing.Main
import all Packing.Matching
import all Packing.Obstruction
import all Packing.PowerLaw
import all Packing.Ready
import all Packing.Regime
import all Packing.Room
import all Packing.Sampling
import all Packing.Scale
import all Packing.Slack
import all Packing.SmallBall
import all Packing.Sources
import all Packing.Spectrum
import all Packing.Tail
import all Packing.Tone
import all Packing.Trial
import all Packing.Windows
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`Packing).isPrefixOf n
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
            (`ReverseBounds).isPrefixOf env.header.moduleNames[i]! ||
            (`CutRanks).isPrefixOf env.header.moduleNames[i]! ||
            (`Variations).isPrefixOf env.header.moduleNames[i]! ||
            (`Specialization).isPrefixOf env.header.moduleNames[i]! ||
            (`MatrixCertificates).isPrefixOf env.header.moduleNames[i]! ||
            (`BudgetAsymptotics).isPrefixOf env.header.moduleNames[i]! ||
            (`TaperedConstruction).isPrefixOf env.header.moduleNames[i]! ||
            (`Connections).isPrefixOf env.header.moduleNames[i]!
        | none => false
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString)),
        ("uses", toJson ((deps.mergeSort Name.lt).map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
