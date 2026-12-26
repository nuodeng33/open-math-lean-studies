module
import all BReflection.TransferSoundness
import all BReflection.TransferChunk
import all BReflection.TransferChunkSoundness
import all BReflection.TransferNodeSoundness
import all BReflection.DenseArithmetic
import all BReflection.DenseLinear
import all BReflection.DenseShift
import all CF003.Original
import all CF003.Block0000P00
import all CF003.Block0000P01
import all CF003.Block0000P02
import all CF003.Block0000
import all CF003.Block0001P00
import all CF003.Block0001P01
import all CF003.Block0001
import all CF003.Block0002P00
import all CF003.Block0002
import all CF003.Block0003P00
import all CF003.Block0003
import all CF003.Block0004P00
import all CF003.Block0004
import all CF003.Block0005P00
import all CF003.Block0005
import all CF003.Block0006P00
import all CF003.Block0006
import all CF003.Block0007P00
import all CF003.Block0007
import all CF003.Block0008
import all CF003.Block0009
import all CF003.Block0010
import all CF003.Block0011P00
import all CF003.Block0011
import all CF003.Block0012
import all CF003.Block0013
import all CF003.Block0014P00
import all CF003.Block0014
import all CF003.Block0015P00
import all CF003.Block0015
import all CF003.Block0016P00
import all CF003.Block0016
import all CF003.Block0017P00
import all CF003.Block0017
import all CF003.Block0018P00
import all CF003.Block0018
import all CF003.Block0019P00
import all CF003.Block0019
import all CF003.Block0020
import all CF003.Block0021P00
import all CF003.Block0021
import all CF003.Block0022P00
import all CF003.Block0022
import all CF003.Block0023
import all CF003.Block0024P00
import all CF003.Block0024
import all CF003.Block0025P00
import all CF003.Block0025
import all CF003.Block0026P00
import all CF003.Block0026
import all CF003.Block0027P00
import all CF003.Block0027
import all CF003.Block0028P00
import all CF003.Block0028P01
import all CF003.Block0028
import all CF003.Block0029P00
import all CF003.Block0029P01
import all CF003.Block0029P02
import all CF003.Block0029
import all CF003.Block0030
import all CF003.Block0031P00
import all CF003.Block0031
import all CF003.Block0032P00
import all CF003.Block0032
import all CF003.Block0033
import all CF003.Block0034P00
import all CF003.Block0034
import all CF003.Block0035
import all CF003.Block0036P00
import all CF003.Block0036
import all CF003.Block0037
import all CF003.Block0038
import all CF003.Block0039
import all CF003.Block0040
import all CF003.Block0041P00
import all CF003.Block0041
import all CF003.Block0042P00
import all CF003.Block0042
import all CF003.Block0043P00
import all CF003.Block0043
import all CF003.Block0044P00
import all CF003.Block0044
import all CF003.Block0045P00
import all CF003.Block0045
import all CF003.Block0046P00
import all CF003.Block0046
import all CF003.Block0047
import all CF003.Block0048P00
import all CF003.Block0048
import all CF003.Block0049
import all CF003.Block0050
import all CF003.Block0051
import all CF003.Block0052
import all CF003.Block0053
import all CF003.Block0054
import all CF003.Block0055
import all CF003.Block0056
import all CF003.Block0057
import all CF003.Block0058
import all CF003.Block0059
import all CF003.Block0060
import all CF003.Block0061
import all CF003.Block0062
import all CF003.Block0063
import all CF003.Block0064
import all CF003.Block0065
import all CF003.Block0066
import all CF003.Block0067
import all CF003.Block0068
import all CF003.Block0069
import all CF003.Block0070
import all CF003.Block0071
import all CF003.Block0072
import all CF003.Block0073
import all CF003.Block0074P00
import all CF003.Block0074P01
import all CF003.Block0074P02
import all CF003.Block0074P03
import all CF003.Block0074P04
import all CF003.Block0074P05
import all CF003.Block0074P06
import all CF003.Block0074P07
import all CF003.Block0074P08
import all CF003.Block0074P09
import all CF003.Block0074P10
import all CF003.Block0074P11
import all CF003.Block0074P12
import all CF003.Block0074P13
import all CF003.Block0074P14
import all CF003.Block0074P15
import all CF003.Block0074P16
import all CF003.Block0074P17
import all CF003.Block0074P18
import all CF003.Block0074P19
import all CF003.Block0074P20
import all CF003.Block0074P21
import all CF003.Block0074
import all CF003.Block0075
import all CF003.Final
import Lean
open Lean
set_option maxHeartbeats 0
set_option format.width 1000000
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[`BReflection.TransferSoundness,`BReflection.TransferChunk,`BReflection.TransferChunkSoundness,`BReflection.TransferNodeSoundness,`BReflection.DenseArithmetic,`BReflection.DenseLinear,`BReflection.DenseShift,`CF003.Original,`CF003.Block0000P00,`CF003.Block0000P01,`CF003.Block0000P02,`CF003.Block0000,`CF003.Block0001P00,`CF003.Block0001P01,`CF003.Block0001,`CF003.Block0002P00,`CF003.Block0002,`CF003.Block0003P00,`CF003.Block0003,`CF003.Block0004P00,`CF003.Block0004,`CF003.Block0005P00,`CF003.Block0005,`CF003.Block0006P00,`CF003.Block0006,`CF003.Block0007P00,`CF003.Block0007,`CF003.Block0008,`CF003.Block0009,`CF003.Block0010,`CF003.Block0011P00,`CF003.Block0011,`CF003.Block0012,`CF003.Block0013,`CF003.Block0014P00,`CF003.Block0014,`CF003.Block0015P00,`CF003.Block0015,`CF003.Block0016P00,`CF003.Block0016,`CF003.Block0017P00,`CF003.Block0017,`CF003.Block0018P00,`CF003.Block0018,`CF003.Block0019P00,`CF003.Block0019,`CF003.Block0020,`CF003.Block0021P00,`CF003.Block0021,`CF003.Block0022P00,`CF003.Block0022,`CF003.Block0023,`CF003.Block0024P00,`CF003.Block0024,`CF003.Block0025P00,`CF003.Block0025,`CF003.Block0026P00,`CF003.Block0026,`CF003.Block0027P00,`CF003.Block0027,`CF003.Block0028P00,`CF003.Block0028P01,`CF003.Block0028,`CF003.Block0029P00,`CF003.Block0029P01,`CF003.Block0029P02,`CF003.Block0029,`CF003.Block0030,`CF003.Block0031P00,`CF003.Block0031,`CF003.Block0032P00,`CF003.Block0032,`CF003.Block0033,`CF003.Block0034P00,`CF003.Block0034,`CF003.Block0035,`CF003.Block0036P00,`CF003.Block0036,`CF003.Block0037,`CF003.Block0038,`CF003.Block0039,`CF003.Block0040,`CF003.Block0041P00,`CF003.Block0041,`CF003.Block0042P00,`CF003.Block0042,`CF003.Block0043P00,`CF003.Block0043,`CF003.Block0044P00,`CF003.Block0044,`CF003.Block0045P00,`CF003.Block0045,`CF003.Block0046P00,`CF003.Block0046,`CF003.Block0047,`CF003.Block0048P00,`CF003.Block0048,`CF003.Block0049,`CF003.Block0050,`CF003.Block0051,`CF003.Block0052,`CF003.Block0053,`CF003.Block0054,`CF003.Block0055,`CF003.Block0056,`CF003.Block0057,`CF003.Block0058,`CF003.Block0059,`CF003.Block0060,`CF003.Block0061,`CF003.Block0062,`CF003.Block0063,`CF003.Block0064,`CF003.Block0065,`CF003.Block0066,`CF003.Block0067,`CF003.Block0068,`CF003.Block0069,`CF003.Block0070,`CF003.Block0071,`CF003.Block0072,`CF003.Block0073,`CF003.Block0074P00,`CF003.Block0074P01,`CF003.Block0074P02,`CF003.Block0074P03,`CF003.Block0074P04,`CF003.Block0074P05,`CF003.Block0074P06,`CF003.Block0074P07,`CF003.Block0074P08,`CF003.Block0074P09,`CF003.Block0074P10,`CF003.Block0074P11,`CF003.Block0074P12,`CF003.Block0074P13,`CF003.Block0074P14,`CF003.Block0074P15,`CF003.Block0074P16,`CF003.Block0074P17,`CF003.Block0074P18,`CF003.Block0074P19,`CF003.Block0074P20,`CF003.Block0074P21,`CF003.Block0074,`CF003.Block0075,`CF003.Final]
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

#print axioms MultiplicationBudget.BReflection.System003.sys003_reflection_balanced_complete_au00r_unit_ideal
