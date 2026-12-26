module
import all BReflection.TransferSoundness
import all BReflection.TransferChunk
import all BReflection.TransferChunkSoundness
import all BReflection.TransferNodeSoundness
import all BReflection.DenseArithmetic
import all BReflection.DenseLinear
import all BReflection.DenseShift
import all CF275.Original
import all CF275.Block0000P00
import all CF275.Block0000
import all CF275.Block0001
import all CF275.Block0002
import all CF275.Block0003
import all CF275.Block0004
import all CF275.Block0005
import all CF275.Block0006
import all CF275.Block0007
import all CF275.Block0008
import all CF275.Block0009
import all CF275.Block0010
import all CF275.Block0011
import all CF275.Block0012
import all CF275.Block0013
import all CF275.Block0014
import all CF275.Block0015
import all CF275.Block0016
import all CF275.Block0017
import all CF275.Block0018
import all CF275.Block0019
import all CF275.Block0020
import all CF275.Block0021
import all CF275.Block0022
import all CF275.Block0023
import all CF275.Block0024P00
import all CF275.Block0024P01
import all CF275.Block0024P02
import all CF275.Block0024
import all CF275.Block0025
import all CF275.Block0026
import all CF275.Block0027
import all CF275.Block0028
import all CF275.Final
import Lean
open Lean
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferSoundness,`BReflection.TransferChunk,`BReflection.TransferChunkSoundness,`BReflection.TransferNodeSoundness,`BReflection.DenseArithmetic,`BReflection.DenseLinear,`BReflection.DenseShift,`CF275.Original,`CF275.Block0000P00,`CF275.Block0000,`CF275.Block0001,`CF275.Block0002,`CF275.Block0003,`CF275.Block0004,`CF275.Block0005,`CF275.Block0006,`CF275.Block0007,`CF275.Block0008,`CF275.Block0009,`CF275.Block0010,`CF275.Block0011,`CF275.Block0012,`CF275.Block0013,`CF275.Block0014,`CF275.Block0015,`CF275.Block0016,`CF275.Block0017,`CF275.Block0018,`CF275.Block0019,`CF275.Block0020,`CF275.Block0021,`CF275.Block0022,`CF275.Block0023,`CF275.Block0024P00,`CF275.Block0024P01,`CF275.Block0024P02,`CF275.Block0024,`CF275.Block0025,`CF275.Block0026,`CF275.Block0027,`CF275.Block0028,`CF275.Final]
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

#print axioms MultiplicationBudget.BReflection.System275.sys275_reflection_tenth_complete_te1000w_r_unit_ideal
