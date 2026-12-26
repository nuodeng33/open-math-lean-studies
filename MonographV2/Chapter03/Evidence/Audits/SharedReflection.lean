module
import all OrderedB.Centered
import all OrderedB.Gates
import all OrderedB.Raw
import all OrderedB.Shift
import all OrderedB.Slice
import all OrderedB.Substitution
import all OrderedB.Generic
import all OrderedB.Center
import all OrderedB.Top
import all OrderedB.Jet
import all OrderedB.Local
import all OrderedB.OffPoint
import all OrderedB.SlicePoint
import all OrderedB.Regular
import all OrderedB.Dominance
import all OrderedB.FunctionField
import all OrderedB.OddDegree
import all ReflectionB.Independent
import all ReflectionB.Geometric
import all ReflectionB.Conjugation
import all ReflectionB.Counts
import all ReflectionB.Ultra
import all ReflectionB.Pack
import all ReflectionB.Exhaust
import all ReflectionB.OpenDegree
import all ReflectionB.GenericParity
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`OrderedB.Centered, `OrderedB.Gates, `OrderedB.Raw, `OrderedB.Shift, `OrderedB.Slice, `OrderedB.Substitution, `OrderedB.Generic, `OrderedB.Center, `OrderedB.Top, `OrderedB.Jet, `OrderedB.Local, `OrderedB.OffPoint, `OrderedB.SlicePoint, `OrderedB.Regular, `OrderedB.Dominance, `OrderedB.FunctionField, `OrderedB.OddDegree, `ReflectionB.Independent, `ReflectionB.Geometric, `ReflectionB.Conjugation, `ReflectionB.Counts, `ReflectionB.Ultra, `ReflectionB.Pack, `ReflectionB.Exhaust, `ReflectionB.OpenDegree, `ReflectionB.GenericParity]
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
