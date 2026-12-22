module

import all Generic32.Circuit
import all Generic32.Degree32BBranchArithmetic
import all Generic32.Degree32BGeneric
import all Generic32.Degree32BLinear
import all Generic32.Degree32BranchCoordinate
import all Generic32.Degree32TwoBranches
import all Generic32.Density
import all Generic32.FivefoldBallNoSOS
import all Generic32.FivefoldBallWitness
import all Generic32.Guard
import all Generic32.MultiplicationFivefold
import all Generic32.MultiplicationFivefoldOcticGuard
import all Generic32.MultiplicationFivefoldSOS
import all Generic32.MultiplicationFivefoldSlice
import all Generic32.MultiplicationGenericExact
import all Generic32.MultiplicationOddFiber
import all Generic32.MultiplicationRealFactorDescent
import all Generic32.MultiplicationSwapParity
import all Generic32.MultiplicationWireTranslation
import all Generic32.Pivots
import all Generic32.Recovery
import all Generic32.Regular
import all Generic32.RowChanges
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Include private proofs, constructors and compiler-generated helpers.
run_cmd do
  let env ← getEnv
  let localMod := fun n => (`Generic32).isPrefixOf n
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
            (`MatrixCertificates).isPrefixOf env.header.moduleNames[i]!
        | none => false
      let line := (← findDeclarationRanges? name).map (·.selectionRange.pos.line)
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("line", toJson line), ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString)),
        ("uses", toJson ((deps.mergeSort Name.lt).map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
