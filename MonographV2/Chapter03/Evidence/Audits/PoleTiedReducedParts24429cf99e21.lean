import FirstPoleTiedMainTop
import FirstPoleTiedMainRow7
import FirstPoleTiedMainRow8
import FirstPoleTiedMainRow9
import FirstPoleTiedMainRow10
import FirstPoleTiedMainInput
import FirstPoleTiedAb10a
import FirstPoleTiedAb10b
import FirstPoleTiedAb11
import FirstPoleTiedUpright
import FirstPoleTiedAxisCertified
import FirstPoleTiedAxisNormalized
import FirstPoleTiedLevelsS
import FirstPoleTiedFacesS
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstPoleTiedMainTop, `FirstPoleTiedMainRow7, `FirstPoleTiedMainRow8, `FirstPoleTiedMainRow9, `FirstPoleTiedMainRow10, `FirstPoleTiedMainInput, `FirstPoleTiedAb10a, `FirstPoleTiedAb10b, `FirstPoleTiedAb11, `FirstPoleTiedUpright, `FirstPoleTiedAxisCertified, `FirstPoleTiedAxisNormalized, `FirstPoleTiedLevelsS, `FirstPoleTiedFacesS]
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
