module
import all BReflection.TransferSoundness
import all BReflection.TransferChunk
import all BReflection.TransferChunkSoundness
import all BReflection.TransferNodeSoundness
import all BReflection.DenseArithmetic
import all BReflection.DenseLinear
import all BReflection.DenseShift
import all CF236.Original
import all CF236.Block0000
import all CF236.Block0001
import all CF236.Block0002
import all CF236.Block0003
import all CF236.Block0004
import all CF236.Block0005
import all CF236.Block0006
import all CF236.Block0007
import all CF236.Block0008
import all CF236.Block0009
import all CF236.Block0010
import all CF236.Block0011
import all CF236.Block0012
import all CF236.Block0013
import all CF236.Block0014
import all CF236.Block0015
import all CF236.Block0016
import all CF236.Block0017
import all CF236.Block0018
import all CF236.Block0019
import all CF236.Block0020
import all CF236.Block0021
import all CF236.Block0022
import all CF236.Block0023
import all CF236.Block0024
import all CF236.Final
import Lean
open Lean
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferSoundness,`BReflection.TransferChunk,`BReflection.TransferChunkSoundness,`BReflection.TransferNodeSoundness,`BReflection.DenseArithmetic,`BReflection.DenseLinear,`BReflection.DenseShift,`CF236.Original,`CF236.Block0000,`CF236.Block0001,`CF236.Block0002,`CF236.Block0003,`CF236.Block0004,`CF236.Block0005,`CF236.Block0006,`CF236.Block0007,`CF236.Block0008,`CF236.Block0009,`CF236.Block0010,`CF236.Block0011,`CF236.Block0012,`CF236.Block0013,`CF236.Block0014,`CF236.Block0015,`CF236.Block0016,`CF236.Block0017,`CF236.Block0018,`CF236.Block0019,`CF236.Block0020,`CF236.Block0021,`CF236.Block0022,`CF236.Block0023,`CF236.Block0024,`CF236.Final]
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

#print axioms MultiplicationBudget.BReflection.System236.sys236_reflection_tenth_complete_te0300b_t_unit_ideal
