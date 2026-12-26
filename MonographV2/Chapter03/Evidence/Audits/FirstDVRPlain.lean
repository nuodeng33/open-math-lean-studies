import FirstRank.Point
import FirstRank.WidePivots
import FirstRank.Sliced
import FirstRank.Cut
import FirstRank.WideMem
import FirstRank.Weighted
import FirstRank.ParamDefs
import FirstRank.ParamBound
import FirstRank.ParamScale
import FirstRank.Parameters
import FirstRank.LiftPoint
import FirstRank.Specialize
import FirstRank.Packing
import FirstRank.Rows
import FirstRank.Forms
import FirstRank.Residual7
import FirstRank.Residual11
import FirstRank.Residual13
import FirstRank.Words
import FirstRank.Rows0
import FirstRank.Rows1
import FirstRank.Rows2
import FirstRank.Rows3
import FirstRank.Rows4
import FirstRank.Rows5
import FirstRank.Rows6
import FirstRank.Lift
import FirstRank.Macaulay
import FirstRank.WideRank
import FirstRank.MiddlePivots
import FirstRank.MiddleMem
import FirstRank.MiddleRank
import FirstRank.LastPivots
import FirstRank.LastMem
import FirstRank.LastRank
import FirstRank.ZeroPivots
import FirstRank.Projective
import FirstRank.Actual0
import FirstRank.Actual1
import FirstRank.Actual2
import FirstRank.Actual3
import FirstRank.Actual4
import FirstRank.Physical
import FirstRank.Core
import DVRMinLeading
import FirstRank.DVR
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`FirstRank.Point, `FirstRank.WidePivots, `FirstRank.Sliced, `FirstRank.Cut, `FirstRank.WideMem, `FirstRank.Weighted, `FirstRank.ParamDefs, `FirstRank.ParamBound, `FirstRank.ParamScale, `FirstRank.Parameters, `FirstRank.LiftPoint, `FirstRank.Specialize, `FirstRank.Packing, `FirstRank.Rows, `FirstRank.Forms, `FirstRank.Residual7, `FirstRank.Residual11, `FirstRank.Residual13, `FirstRank.Words, `FirstRank.Rows0, `FirstRank.Rows1, `FirstRank.Rows2, `FirstRank.Rows3, `FirstRank.Rows4, `FirstRank.Rows5, `FirstRank.Rows6, `FirstRank.Lift, `FirstRank.Macaulay, `FirstRank.WideRank, `FirstRank.MiddlePivots, `FirstRank.MiddleMem, `FirstRank.MiddleRank, `FirstRank.LastPivots, `FirstRank.LastMem, `FirstRank.LastRank, `FirstRank.ZeroPivots, `FirstRank.Projective, `FirstRank.Actual0, `FirstRank.Actual1, `FirstRank.Actual2, `FirstRank.Actual3, `FirstRank.Actual4, `FirstRank.Physical, `FirstRank.Core, `DVRMinLeading, `FirstRank.DVR]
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
