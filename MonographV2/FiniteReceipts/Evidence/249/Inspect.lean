module
import all BReflection.TransferSoundness
import all BReflection.TransferChunk
import all BReflection.TransferChunkSoundness
import all BReflection.TransferNodeSoundness
import all BReflection.DenseArithmetic
import all BReflection.DenseLinear
import all BReflection.DenseShift
import all CF249.Original
import all CF249.Block0000
import all CF249.Block0001
import all CF249.Block0002
import all CF249.Block0003
import all CF249.Block0004
import all CF249.Block0005
import all CF249.Block0006
import all CF249.Block0007
import all CF249.Block0008
import all CF249.Block0009
import all CF249.Block0010
import all CF249.Block0011
import all CF249.Block0012
import all CF249.Block0013
import all CF249.Block0014
import all CF249.Block0015
import all CF249.Block0016
import all CF249.Block0017
import all CF249.Block0018
import all CF249.Block0019
import all CF249.Block0020
import all CF249.Block0021
import all CF249.Block0022
import all CF249.Block0023
import all CF249.Block0024
import all CF249.Block0025
import all CF249.Block0026
import all CF249.Block0027
import all CF249.Block0028
import all CF249.Block0029
import all CF249.Block0030
import all CF249.Block0031
import all CF249.Block0032
import all CF249.Block0033
import all CF249.Block0034
import all CF249.Block0035
import all CF249.Block0036
import all CF249.Block0037
import all CF249.Block0038
import all CF249.Block0039
import all CF249.Block0040
import all CF249.Block0041
import all CF249.Block0042
import all CF249.Block0043
import all CF249.Block0044
import all CF249.Block0045
import all CF249.Block0046
import all CF249.Block0047
import all CF249.Block0048
import all CF249.Block0049
import all CF249.Block0050
import all CF249.Block0051
import all CF249.Block0052
import all CF249.Block0053
import all CF249.Final
import Lean
open Lean
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferSoundness,`BReflection.TransferChunk,`BReflection.TransferChunkSoundness,`BReflection.TransferNodeSoundness,`BReflection.DenseArithmetic,`BReflection.DenseLinear,`BReflection.DenseShift,`CF249.Original,`CF249.Block0000,`CF249.Block0001,`CF249.Block0002,`CF249.Block0003,`CF249.Block0004,`CF249.Block0005,`CF249.Block0006,`CF249.Block0007,`CF249.Block0008,`CF249.Block0009,`CF249.Block0010,`CF249.Block0011,`CF249.Block0012,`CF249.Block0013,`CF249.Block0014,`CF249.Block0015,`CF249.Block0016,`CF249.Block0017,`CF249.Block0018,`CF249.Block0019,`CF249.Block0020,`CF249.Block0021,`CF249.Block0022,`CF249.Block0023,`CF249.Block0024,`CF249.Block0025,`CF249.Block0026,`CF249.Block0027,`CF249.Block0028,`CF249.Block0029,`CF249.Block0030,`CF249.Block0031,`CF249.Block0032,`CF249.Block0033,`CF249.Block0034,`CF249.Block0035,`CF249.Block0036,`CF249.Block0037,`CF249.Block0038,`CF249.Block0039,`CF249.Block0040,`CF249.Block0041,`CF249.Block0042,`CF249.Block0043,`CF249.Block0044,`CF249.Block0045,`CF249.Block0046,`CF249.Block0047,`CF249.Block0048,`CF249.Block0049,`CF249.Block0050,`CF249.Block0051,`CF249.Block0052,`CF249.Block0053,`CF249.Final]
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

#print axioms MultiplicationBudget.BReflection.System249.sys249_reflection_tenth_complete_te0400b_unit_ideal
