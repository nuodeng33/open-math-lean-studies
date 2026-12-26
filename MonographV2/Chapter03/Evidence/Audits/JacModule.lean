module
import all NormalB.Basis
import all NormalB.Shift
import all NormalB.Small
import all NormalB.Octic
import all NormalB.OctMove
import all NormalB.Twelfth
import all NormalB.Twenty
import all NormalB.Final
import all NormalB.Readout
import all NormalB.Slots
import all NormalB.Wire
import all NormalB.Action
import all NormalB.Assemble
import all NormalB.Fibers
import all NormalB.Normalize
import all NormalB.Labels
import all NormalB.Transport
import all NormalB.RationalSlice
import all NormalB.Main
import all AffineB.Octic
import all AffineB.Guard
import all AffineB.Twelve
import all AffineB.Prefix
import all AffineB.Tail
import all AffineB.Output
import all AffineB.Gates
import all AffineB.Change
import all AffineB.Coords
import all AffineB.Eliminate
import all AffineB.Square
import all AffineB.Embeddings
import all BGenericSquare.Fields
import all BGenericSquare.Geometry
import all AffineB.Map
import all AffineB.Universal
import all AffineB.Open
import all AffineB.Fiber
import all AffineB.Counts
import all AffineB.Centered
import all AffineB.Main
import all BQuarterActualLink.OriginalDegree
import all PencilJac.Atoms
import all StagesB.Grade
import all StagesB.Equivariance
import all StagesB.Support
import all StagesB.Family
import all StagesB.Specialize
import all StagesB.Naturality
import all StagesB.Scale
import all PencilJac.Physical
import all PencilJac.Criterion
import all PencilJac.Triangular
import all PencilJac.Derivative
import all PencilJac.Residue0
import all PencilJac.Check0
import all PencilJac.Residue1
import all PencilJac.Check1
import all PencilJac.Residue2
import all PencilJac.Check2
import all BReflection.ThreeMapDominance
import all StagesB.BiJet
import all StagesB.Truncate
import all StagesB.Decompose
import all StagesB.Expand
import all StagesB.Parity
import all StagesB.Atoms
import all StagesB.Compressed
import all StagesB.Short
import all BQuarterTwist.Quad
import all BQuarterActualLink.HDegreeBridge
import all StagesB.Exchange
import all StagesB.Translate
import all StagesB.Move
import all StagesB.Top
import all StagesB.Output
import all StagesB.Inverse
import all StagesB.Reduce
import Lean
open Lean Elab Command
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`NormalB.Basis, `NormalB.Shift, `NormalB.Small, `NormalB.Octic, `NormalB.OctMove, `NormalB.Twelfth, `NormalB.Twenty, `NormalB.Final, `NormalB.Readout, `NormalB.Slots, `NormalB.Wire, `NormalB.Action, `NormalB.Assemble, `NormalB.Fibers, `NormalB.Normalize, `NormalB.Labels, `NormalB.Transport, `NormalB.RationalSlice, `NormalB.Main, `AffineB.Octic, `AffineB.Guard, `AffineB.Twelve, `AffineB.Prefix, `AffineB.Tail, `AffineB.Output, `AffineB.Gates, `AffineB.Change, `AffineB.Coords, `AffineB.Eliminate, `AffineB.Square, `AffineB.Embeddings, `BGenericSquare.Fields, `BGenericSquare.Geometry, `AffineB.Map, `AffineB.Universal, `AffineB.Open, `AffineB.Fiber, `AffineB.Counts, `AffineB.Centered, `AffineB.Main, `BQuarterActualLink.OriginalDegree, `PencilJac.Atoms, `StagesB.Grade, `StagesB.Equivariance, `StagesB.Support, `StagesB.Family, `StagesB.Specialize, `StagesB.Naturality, `StagesB.Scale, `PencilJac.Physical, `PencilJac.Criterion, `PencilJac.Triangular, `PencilJac.Derivative, `PencilJac.Residue0, `PencilJac.Check0, `PencilJac.Residue1, `PencilJac.Check1, `PencilJac.Residue2, `PencilJac.Check2, `BReflection.ThreeMapDominance, `StagesB.BiJet, `StagesB.Truncate, `StagesB.Decompose, `StagesB.Expand, `StagesB.Parity, `StagesB.Atoms, `StagesB.Compressed, `StagesB.Short, `BQuarterTwist.Quad, `BQuarterActualLink.HDegreeBridge, `StagesB.Exchange, `StagesB.Translate, `StagesB.Move, `StagesB.Top, `StagesB.Output, `StagesB.Inverse, `StagesB.Reduce]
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
