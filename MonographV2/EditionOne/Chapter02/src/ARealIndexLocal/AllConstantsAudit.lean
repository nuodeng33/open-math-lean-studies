import ARealIndexLocal.ActualIndex
import ARealIndexLocal.ActualSaddles
import ARealIndexLocal.NonVacuity
import ARealIndexLocal.SampleSharp
import AQuadricTransfer.RealCount
import AResultantRegular.Generic
import Lean

open Lean Elab Command

set_option maxHeartbeats 0
set_option format.width 1000000

-- Dot-style all-constant axiom audit across ALL 16 A-class libraries (199 modules)
run_cmd do
  let env ← getEnv
  let prefixes : Array Name := #[
    `AEndWinding, `AIndexGeometry, `AIndexGrid, `AQuadric, `AQuadricAxis,
    `AQuadricParam, `AQuadricResultant, `AQuadricTransfer, `ARealIndex,
    `ARealIndexFrame, `ARealIndexLocal, `AResultant, `AResultantGeneric,
    `AResultantGenericBase, `AResultantRegular, `AResultantSample
  ]
  let isLocalMod (m : Name) : Bool := prefixes.any (·.isPrefixOf m)
  let mut modCount : Nat := 0
  let mut constCount : Nat := 0
  let mut thmCount : Nat := 0
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless isLocalMod mod do continue
    modCount := modCount + 1
    for info in data.constants do
      let name := info.name
      constCount := constCount + 1
      if info.isTheorem then thmCount := thmCount + 1
      let axs ← collectAxioms name
      unless axs.all (allowed.contains ·) do
        throwError "unexpected axioms in {mod} :: {name} -> {axs}"
  logInfo m!"ALL-CONSTANTS AUDIT PASS: {modCount} local modules, {constCount} total constants ({thmCount} theorems), 0 unexpected axioms (strictly subset of [propext, Classical.choice, Quot.sound])"
