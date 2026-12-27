module
import all CF272.Prefix014
import all CF272.Prefix029
import all CF272.Prefix044
import all CF272.Prefix059
import all CF272.Prefix074
import all CF272.Prefix089
import all CF272.Prefix104
import all CF272.Prefix119
import all CF272.Original
import all CF272.Block0000
import all CF272.Block0001
import all CF272.Block0002
import all CF272.Block0003
import all CF272.Block0004
import all CF272.Block0005
import all CF272.Block0006
import all CF272.Block0007
import all CF272.Block0008
import all CF272.Block0009
import all CF272.Block0010
import all CF272.Block0011
import all CF272.Block0012
import all CF272.Block0013
import all CF272.Block0014
import all CF272.Block0015
import all CF272.Block0016
import all CF272.Block0017
import all CF272.Block0018
import all CF272.Block0019
import all CF272.Block0020
import all CF272.Block0021
import all CF272.Final
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`CF272.Prefix014, `CF272.Prefix029, `CF272.Prefix044, `CF272.Prefix059, `CF272.Prefix074, `CF272.Prefix089, `CF272.Prefix104, `CF272.Prefix119, `CF272.Original, `CF272.Block0000, `CF272.Block0001, `CF272.Block0002, `CF272.Block0003, `CF272.Block0004, `CF272.Block0005, `CF272.Block0006, `CF272.Block0007, `CF272.Block0008, `CF272.Block0009, `CF272.Block0010, `CF272.Block0011, `CF272.Block0012, `CF272.Block0013, `CF272.Block0014, `CF272.Block0015, `CF272.Block0016, `CF272.Block0017, `CF272.Block0018, `CF272.Block0019, `CF272.Block0020, `CF272.Block0021, `CF272.Final]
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
