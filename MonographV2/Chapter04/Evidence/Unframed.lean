import Prop47NativeJLift
import Prop47NativeStiefelPi24
import Prop47ActualDiskFramePi31
import DropUnion.Prop47SphereProjectorCore
import Prop47NativeStiefelSphere
import Prop47OriginalRawSphereBridge
import Prop47OriginalUnframedTwist
import Prop47OriginalUnframedPi
import Prop47OriginalUnframedNoFill
import Prop47DiskCoverage
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let targets : Array String := #["Prop47NativeJLift", "Prop47NativeStiefelPi24", "Prop47ActualDiskFramePi31", "DropUnion.Prop47SphereProjectorCore", "Prop47NativeStiefelSphere", "Prop47OriginalRawSphereBridge", "Prop47OriginalUnframedTwist", "Prop47OriginalUnframedPi", "Prop47OriginalUnframedNoFill", "Prop47DiskCoverage"]
  let mut found := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless targets.contains mod.toString do continue
    found := found + 1
    logInfo m!"MODULE {mod} {data.constants.size}"
    for info in data.constants do
      let name := info.name
      let axs ← collectAxioms name
      unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms: {name} {axs}"
      let row := Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson name.toString),
        ("theorem", toJson info.isTheorem),
        ("axioms", toJson (axs.map Name.toString))]
      logInfo m!"DECL {row.compress}"
      elabCommand (← `(#print axioms $(mkIdent name)))
  unless found == targets.size do throwError "missing imports: {found} of {targets.size}"
