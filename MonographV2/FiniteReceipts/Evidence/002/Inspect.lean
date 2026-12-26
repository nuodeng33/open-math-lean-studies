module
import all BReflection.TransferSoundness
import all BReflection.TransferChunk
import all BReflection.TransferChunkSoundness
import all BReflection.TransferNodeSoundness
import all BReflection.DenseArithmetic
import all BReflection.DenseLinear
import all BReflection.DenseShift
import all CF002.Original
import all CF002.Block0000
import all CF002.Block0001
import all CF002.Block0002
import all CF002.Block0003
import all CF002.Block0004
import all CF002.Block0005
import all CF002.Block0006
import all CF002.Block0007
import all CF002.Block0008
import all CF002.Block0009
import all CF002.Block0010
import all CF002.Block0011
import all CF002.Block0012
import all CF002.Block0013
import all CF002.Block0014
import all CF002.Block0015
import all CF002.Block0016
import all CF002.Block0017
import all CF002.Block0018
import all CF002.Block0019
import all CF002.Block0020
import all CF002.Block0021
import all CF002.Block0022
import all CF002.Block0023
import all CF002.Block0024
import all CF002.Block0025
import all CF002.Block0026
import all CF002.Block0027
import all CF002.Block0028
import all CF002.Block0029
import all CF002.Block0030
import all CF002.Block0031
import all CF002.Block0032
import all CF002.Block0033
import all CF002.Block0034
import all CF002.Block0035
import all CF002.Block0036
import all CF002.Block0037
import all CF002.Block0038
import all CF002.Block0039
import all CF002.Final
import Lean
open Lean
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferSoundness,`BReflection.TransferChunk,`BReflection.TransferChunkSoundness,`BReflection.TransferNodeSoundness,`BReflection.DenseArithmetic,`BReflection.DenseLinear,`BReflection.DenseShift,`CF002.Original,`CF002.Block0000,`CF002.Block0001,`CF002.Block0002,`CF002.Block0003,`CF002.Block0004,`CF002.Block0005,`CF002.Block0006,`CF002.Block0007,`CF002.Block0008,`CF002.Block0009,`CF002.Block0010,`CF002.Block0011,`CF002.Block0012,`CF002.Block0013,`CF002.Block0014,`CF002.Block0015,`CF002.Block0016,`CF002.Block0017,`CF002.Block0018,`CF002.Block0019,`CF002.Block0020,`CF002.Block0021,`CF002.Block0022,`CF002.Block0023,`CF002.Block0024,`CF002.Block0025,`CF002.Block0026,`CF002.Block0027,`CF002.Block0028,`CF002.Block0029,`CF002.Block0030,`CF002.Block0031,`CF002.Block0032,`CF002.Block0033,`CF002.Block0034,`CF002.Block0035,`CF002.Block0036,`CF002.Block0037,`CF002.Block0038,`CF002.Block0039,`CF002.Final]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless selected.contains m do continue
    let mut codes := ""
    let mut total := 0
    let mut proofs := 0
    for ci in data.constants do
      let name := ci.name
      if let .axiomInfo _ := ci then
        throwError "new axiom {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {name}"
      let a : Nat := if axs.contains `propext then 1 else 0
      let b : Nat := if axs.contains `Classical.choice then 2 else 0
      let c : Nat := if axs.contains `Quot.sound then 4 else 0
      let d : Nat := if ci.isTheorem then 8 else 0
      if ci.isTheorem then
        proofs := proofs + 1
      codes := codes.push (Char.ofNat (65+a+b+c+d))
      total := total + 1
    logInfo s!"AUDIT {m} {total} {proofs} {codes}"

#print axioms MultiplicationBudget.BReflection.System002.sys002_reflection_balanced_complete_au00g_unit_ideal
