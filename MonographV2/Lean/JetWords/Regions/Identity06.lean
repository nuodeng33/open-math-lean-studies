import SevenNormThenRingPilot
import SevenOriginalResidual

-- SevenDirectConeYVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeYRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[0]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (0:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (0:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (0:ℕ) := by
  change v 1062 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[1]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (1:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (1:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (1:ℕ) := by
  change v 1057 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow02 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[2]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (2:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (2:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (2:ℕ) := by
  change v 1164 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[3]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (3:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (3:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (3:ℕ) := by
  change v 2221 = _
  have h2221 := hg 2221 (.add 2208 2220) (by decide +kernel)
  have h2220 := hg 2220 (.mul 36 89) (by decide +kernel)
  have h2208 := hg 2208 (.add 1159 2207) (by decide +kernel)
  have h2207 := hg 2207 (.mul 3 35) (by decide +kernel)
  simp only [graphOpReal] at h2221 h2220 h2208 h2207
  simp only [h2221,h2220,h2208,h2207]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow04 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[4]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (4:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (4:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (4:ℕ) := by
  change v 1267 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[5]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (5:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (5:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (5:ℕ) := by
  change v 2223 = _
  have h2223 := hg 2223 (.add 2210 2222) (by decide +kernel)
  have h2222 := hg 2222 (.mul 4 36) (by decide +kernel)
  have h2210 := hg 2210 (.add 1262 2209) (by decide +kernel)
  have h2209 := hg 2209 (.mul 2 35) (by decide +kernel)
  simp only [graphOpReal] at h2223 h2222 h2210 h2209
  simp only [h2223,h2222,h2210,h2209]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[6]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (6:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (6:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (6:ℕ) := by
  change v 2225 = _
  have h2225 := hg 2225 (.add 2212 2224) (by decide +kernel)
  have h2224 := hg 2224 (.mul 0 36) (by decide +kernel)
  have h2212 := hg 2212 (.add 1370 2211) (by decide +kernel)
  have h2211 := hg 2211 (.mul 1 35) (by decide +kernel)
  simp only [graphOpReal] at h2225 h2224 h2212 h2211
  simp only [h2225,h2224,h2212,h2211]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[7]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (7:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (7:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (7:ℕ) := by
  change v 2214 = _
  have h2214 := hg 2214 (.add 1365 2213) (by decide +kernel)
  have h2213 := hg 2213 (.mul 35 93) (by decide +kernel)
  simp only [graphOpReal] at h2214 h2213
  simp only [h2214,h2213]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[8]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (8:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (8:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (8:ℕ) := by
  change v 2226 = _
  have h2226 := hg 2226 (.add 36 1473) (by decide +kernel)
  simp only [graphOpReal] at h2226
  simp only [h2226]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[9]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (9:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (9:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (9:ℕ) := by
  change v 2216 = _
  have h2216 := hg 2216 (.add 1468 2215) (by decide +kernel)
  have h2215 := hg 2215 (.mul 35 94) (by decide +kernel)
  simp only [graphOpReal] at h2216 h2215
  simp only [h2216,h2215]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[10]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (10:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (10:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (10:ℕ) := by
  change v 2218 = _
  have h2218 := hg 2218 (.add 1576 2217) (by decide +kernel)
  have h2217 := hg 2217 (.mul 35 95) (by decide +kernel)
  simp only [graphOpReal] at h2218 h2217
  simp only [h2218,h2217]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[11]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (11:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (11:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (11:ℕ) := by
  change v 1571 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[12]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (12:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (12:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (12:ℕ) := by
  change v 2219 = _
  have h2219 := hg 2219 (.add 35 1679) (by decide +kernel)
  simp only [graphOpReal] at h2219
  simp only [h2219]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow13 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[13]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (13:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (13:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (13:ℕ) := by
  change v 1674 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow14 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[14]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (14:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (14:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (14:ℕ) := by
  change v 1782 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[15]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (15:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (15:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (15:ℕ) := by
  change v 1777 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow16 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[16]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (16:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (16:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (16:ℕ) := by
  change v 1885 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow17 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[17]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (17:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (17:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (17:ℕ) := by
  change v 1880 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow18 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[18]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (18:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (18:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (18:ℕ) := by
  change v 1988 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[19]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (19:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (19:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (19:ℕ) := by
  change v 1983 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow20 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[20]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (20:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (20:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (20:ℕ) := by
  change v 2091 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow21 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[21]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (21:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (21:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (21:ℕ) := by
  change v 2086 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow22 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[22]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (22:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (22:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (22:ℕ) := by
  change v 2151 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow23 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[23]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (23:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (23:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (23:ℕ) := by
  change v 2153 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow24 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[24]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (24:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (24:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (24:ℕ) := by
  change v 2188 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow25 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[25]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (25:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (25:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (25:ℕ) := by
  change v 2189 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow26 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[26]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (26:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (26:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (26:ℕ) := by
  change v 2190 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow27 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[27]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (27:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (27:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (27:ℕ) := by
  change v 2191 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow28 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[28]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (28:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (28:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (28:ℕ) := by
  change v 2192 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow29 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[29]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (29:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (29:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (29:ℕ) := by
  change v 2193 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow30 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[30]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (30:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (30:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (30:ℕ) := by
  change v 2194 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow31 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[31]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (31:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (31:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (31:ℕ) := by
  change v 2195 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow32 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[32]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (32:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (32:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (32:ℕ) := by
  change v 2196 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow33 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[33]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (33:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (33:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (33:ℕ) := by
  change v 2197 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow34 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[34]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (34:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (34:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (34:ℕ) := by
  change v 2198 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow35 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[35]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (35:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (35:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (35:ℕ) := by
  change v 2199 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow36 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[36]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (36:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (36:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (36:ℕ) := by
  change v 2200 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow37 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[37]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (37:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (37:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (37:ℕ) := by
  change v 2201 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow38 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[38]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (38:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (38:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (38:ℕ) := by
  change v 2202 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow39 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[39]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (39:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (39:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (39:ℕ) := by
  change v 2203 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow40 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[40]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (40:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (40:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (40:ℕ) := by
  change v 2204 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow41 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[41]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (41:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (41:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (41:ℕ) := by
  change v 2205 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow42 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[42]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (42:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (42:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (42:ℕ) := by
  change v 2206 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad]

theorem sevenConeYRow43 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[43]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (43:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (43:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (43:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad,sevenConeLitY,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeYRow44 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitY[44]! v = (sevenLiteralVec (n:=45) sevenConeLitFG v) (44:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) (44:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) (44:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitFG,sevenConeLitT,sevenConeLitH,zeroPad,sevenConeLitY,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeYActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=45) sevenConeLitY v =
      (fun i : Fin 45 => (sevenLiteralVec (n:=45) sevenConeLitFG v) i + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenConeLitT v) i.val + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenConeLitH v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeYRow00 x v hg
  · exact sevenConeYRow01 x v hg
  · exact sevenConeYRow02 x v hg
  · exact sevenConeYRow03 x v hg
  · exact sevenConeYRow04 x v hg
  · exact sevenConeYRow05 x v hg
  · exact sevenConeYRow06 x v hg
  · exact sevenConeYRow07 x v hg
  · exact sevenConeYRow08 x v hg
  · exact sevenConeYRow09 x v hg
  · exact sevenConeYRow10 x v hg
  · exact sevenConeYRow11 x v hg
  · exact sevenConeYRow12 x v hg
  · exact sevenConeYRow13 x v hg
  · exact sevenConeYRow14 x v hg
  · exact sevenConeYRow15 x v hg
  · exact sevenConeYRow16 x v hg
  · exact sevenConeYRow17 x v hg
  · exact sevenConeYRow18 x v hg
  · exact sevenConeYRow19 x v hg
  · exact sevenConeYRow20 x v hg
  · exact sevenConeYRow21 x v hg
  · exact sevenConeYRow22 x v hg
  · exact sevenConeYRow23 x v hg
  · exact sevenConeYRow24 x v hg
  · exact sevenConeYRow25 x v hg
  · exact sevenConeYRow26 x v hg
  · exact sevenConeYRow27 x v hg
  · exact sevenConeYRow28 x v hg
  · exact sevenConeYRow29 x v hg
  · exact sevenConeYRow30 x v hg
  · exact sevenConeYRow31 x v hg
  · exact sevenConeYRow32 x v hg
  · exact sevenConeYRow33 x v hg
  · exact sevenConeYRow34 x v hg
  · exact sevenConeYRow35 x v hg
  · exact sevenConeYRow36 x v hg
  · exact sevenConeYRow37 x v hg
  · exact sevenConeYRow38 x v hg
  · exact sevenConeYRow39 x v hg
  · exact sevenConeYRow40 x v hg
  · exact sevenConeYRow41 x v hg
  · exact sevenConeYRow42 x v hg
  · exact sevenConeYRow43 x v hg
  · exact sevenConeYRow44 x v hg

#print axioms sevenConeYActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeresidualVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeresidualRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[0]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (0:Fin 36))]! v - v ((0:ℕ)+37) := by
  change v 2227 = _
  have h2227 := hg 2227 (.sub 2204 37) (by decide +kernel)
  simp only [graphOpReal] at h2227
  simp only [h2227]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[1]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (1:Fin 36))]! v - v ((1:ℕ)+37) := by
  change v 2228 = _
  have h2228 := hg 2228 (.sub 2202 38) (by decide +kernel)
  simp only [graphOpReal] at h2228
  simp only [h2228]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[2]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (2:Fin 36))]! v - v ((2:ℕ)+37) := by
  change v 2229 = _
  have h2229 := hg 2229 (.sub 2201 39) (by decide +kernel)
  simp only [graphOpReal] at h2229
  simp only [h2229]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[3]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (3:Fin 36))]! v - v ((3:ℕ)+37) := by
  change v 2230 = _
  have h2230 := hg 2230 (.sub 2200 40) (by decide +kernel)
  simp only [graphOpReal] at h2230
  simp only [h2230]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[4]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (4:Fin 36))]! v - v ((4:ℕ)+37) := by
  change v 2231 = _
  have h2231 := hg 2231 (.sub 2199 41) (by decide +kernel)
  simp only [graphOpReal] at h2231
  simp only [h2231]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[5]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (5:Fin 36))]! v - v ((5:ℕ)+37) := by
  change v 2232 = _
  have h2232 := hg 2232 (.sub 2198 42) (by decide +kernel)
  simp only [graphOpReal] at h2232
  simp only [h2232]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[6]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (6:Fin 36))]! v - v ((6:ℕ)+37) := by
  change v 2233 = _
  have h2233 := hg 2233 (.sub 2197 43) (by decide +kernel)
  simp only [graphOpReal] at h2233
  simp only [h2233]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[7]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (7:Fin 36))]! v - v ((7:ℕ)+37) := by
  change v 2234 = _
  have h2234 := hg 2234 (.sub 2196 44) (by decide +kernel)
  simp only [graphOpReal] at h2234
  simp only [h2234]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[8]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (8:Fin 36))]! v - v ((8:ℕ)+37) := by
  change v 2235 = _
  have h2235 := hg 2235 (.sub 2195 45) (by decide +kernel)
  simp only [graphOpReal] at h2235
  simp only [h2235]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[9]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (9:Fin 36))]! v - v ((9:ℕ)+37) := by
  change v 2236 = _
  have h2236 := hg 2236 (.sub 2194 46) (by decide +kernel)
  simp only [graphOpReal] at h2236
  simp only [h2236]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[10]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (10:Fin 36))]! v - v ((10:ℕ)+37) := by
  change v 2237 = _
  have h2237 := hg 2237 (.sub 2193 47) (by decide +kernel)
  simp only [graphOpReal] at h2237
  simp only [h2237]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[11]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (11:Fin 36))]! v - v ((11:ℕ)+37) := by
  change v 2238 = _
  have h2238 := hg 2238 (.sub 2192 48) (by decide +kernel)
  simp only [graphOpReal] at h2238
  simp only [h2238]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[12]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (12:Fin 36))]! v - v ((12:ℕ)+37) := by
  change v 2239 = _
  have h2239 := hg 2239 (.sub 2191 49) (by decide +kernel)
  simp only [graphOpReal] at h2239
  simp only [h2239]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[13]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (13:Fin 36))]! v - v ((13:ℕ)+37) := by
  change v 2240 = _
  have h2240 := hg 2240 (.sub 2190 50) (by decide +kernel)
  simp only [graphOpReal] at h2240
  simp only [h2240]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[14]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (14:Fin 36))]! v - v ((14:ℕ)+37) := by
  change v 2241 = _
  have h2241 := hg 2241 (.sub 2189 51) (by decide +kernel)
  simp only [graphOpReal] at h2241
  simp only [h2241]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[15]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (15:Fin 36))]! v - v ((15:ℕ)+37) := by
  change v 2242 = _
  have h2242 := hg 2242 (.sub 2188 52) (by decide +kernel)
  simp only [graphOpReal] at h2242
  simp only [h2242]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[16]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (16:Fin 36))]! v - v ((16:ℕ)+37) := by
  change v 2243 = _
  have h2243 := hg 2243 (.sub 2153 53) (by decide +kernel)
  simp only [graphOpReal] at h2243
  simp only [h2243]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[17]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (17:Fin 36))]! v - v ((17:ℕ)+37) := by
  change v 2244 = _
  have h2244 := hg 2244 (.sub 2151 54) (by decide +kernel)
  simp only [graphOpReal] at h2244
  simp only [h2244]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[18]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (18:Fin 36))]! v - v ((18:ℕ)+37) := by
  change v 2245 = _
  have h2245 := hg 2245 (.sub 2086 55) (by decide +kernel)
  simp only [graphOpReal] at h2245
  simp only [h2245]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow19 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[19]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (19:Fin 36))]! v - v ((19:ℕ)+37) := by
  change v 2246 = _
  have h2246 := hg 2246 (.sub 2091 56) (by decide +kernel)
  simp only [graphOpReal] at h2246
  simp only [h2246]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow20 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[20]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (20:Fin 36))]! v - v ((20:ℕ)+37) := by
  change v 2247 = _
  have h2247 := hg 2247 (.sub 1983 57) (by decide +kernel)
  simp only [graphOpReal] at h2247
  simp only [h2247]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow21 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[21]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (21:Fin 36))]! v - v ((21:ℕ)+37) := by
  change v 2248 = _
  have h2248 := hg 2248 (.sub 1988 58) (by decide +kernel)
  simp only [graphOpReal] at h2248
  simp only [h2248]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow22 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[22]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (22:Fin 36))]! v - v ((22:ℕ)+37) := by
  change v 2249 = _
  have h2249 := hg 2249 (.sub 1880 59) (by decide +kernel)
  simp only [graphOpReal] at h2249
  simp only [h2249]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow23 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[23]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (23:Fin 36))]! v - v ((23:ℕ)+37) := by
  change v 2250 = _
  have h2250 := hg 2250 (.sub 1885 60) (by decide +kernel)
  simp only [graphOpReal] at h2250
  simp only [h2250]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow24 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[24]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (24:Fin 36))]! v - v ((24:ℕ)+37) := by
  change v 2251 = _
  have h2251 := hg 2251 (.sub 1777 61) (by decide +kernel)
  simp only [graphOpReal] at h2251
  simp only [h2251]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow25 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[25]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (25:Fin 36))]! v - v ((25:ℕ)+37) := by
  change v 2252 = _
  have h2252 := hg 2252 (.sub 1782 62) (by decide +kernel)
  simp only [graphOpReal] at h2252
  simp only [h2252]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow26 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[26]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (26:Fin 36))]! v - v ((26:ℕ)+37) := by
  change v 2253 = _
  have h2253 := hg 2253 (.sub 1674 63) (by decide +kernel)
  simp only [graphOpReal] at h2253
  simp only [h2253]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow27 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[27]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (27:Fin 36))]! v - v ((27:ℕ)+37) := by
  change v 2254 = _
  have h2254 := hg 2254 (.sub 2219 64) (by decide +kernel)
  simp only [graphOpReal] at h2254
  simp only [h2254]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow28 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[28]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (28:Fin 36))]! v - v ((28:ℕ)+37) := by
  change v 2255 = _
  have h2255 := hg 2255 (.sub 1571 65) (by decide +kernel)
  simp only [graphOpReal] at h2255
  simp only [h2255]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow29 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[29]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (29:Fin 36))]! v - v ((29:ℕ)+37) := by
  change v 2256 = _
  have h2256 := hg 2256 (.sub 2218 66) (by decide +kernel)
  simp only [graphOpReal] at h2256
  simp only [h2256]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow30 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[30]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (30:Fin 36))]! v - v ((30:ℕ)+37) := by
  change v 2257 = _
  have h2257 := hg 2257 (.sub 2216 67) (by decide +kernel)
  simp only [graphOpReal] at h2257
  simp only [h2257]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow31 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[31]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (31:Fin 36))]! v - v ((31:ℕ)+37) := by
  change v 2258 = _
  have h2258 := hg 2258 (.sub 2226 68) (by decide +kernel)
  simp only [graphOpReal] at h2258
  simp only [h2258]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow32 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[32]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (32:Fin 36))]! v - v ((32:ℕ)+37) := by
  change v 2259 = _
  have h2259 := hg 2259 (.sub 2214 69) (by decide +kernel)
  simp only [graphOpReal] at h2259
  simp only [h2259]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow33 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[33]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (33:Fin 36))]! v - v ((33:ℕ)+37) := by
  change v 2260 = _
  have h2260 := hg 2260 (.sub 2225 70) (by decide +kernel)
  simp only [graphOpReal] at h2260
  simp only [h2260]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow34 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[34]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (34:Fin 36))]! v - v ((34:ℕ)+37) := by
  change v 2261 = _
  have h2261 := hg 2261 (.sub 2223 71) (by decide +kernel)
  simp only [graphOpReal] at h2261
  simp only [h2261]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualRow35 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitresidual[35]! v = sevenRawValue sevenConeLitY[(sevenGraphActiveIndex (35:Fin 36))]! v - v ((35:ℕ)+37) := by
  change v 2262 = _
  have h2262 := hg 2262 (.sub 2221 72) (by decide +kernel)
  simp only [graphOpReal] at h2262
  simp only [h2262]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitY,sevenGraphActiveIndex]

theorem sevenConeresidualActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=36) sevenConeLitresidual v =
      (fun i : Fin 36 => sevenRawValue sevenConeLitY[(sevenGraphActiveIndex i)]! v - v (i.val+37)) := by
  funext i
  fin_cases i
  · exact sevenConeresidualRow00 x v hg
  · exact sevenConeresidualRow01 x v hg
  · exact sevenConeresidualRow02 x v hg
  · exact sevenConeresidualRow03 x v hg
  · exact sevenConeresidualRow04 x v hg
  · exact sevenConeresidualRow05 x v hg
  · exact sevenConeresidualRow06 x v hg
  · exact sevenConeresidualRow07 x v hg
  · exact sevenConeresidualRow08 x v hg
  · exact sevenConeresidualRow09 x v hg
  · exact sevenConeresidualRow10 x v hg
  · exact sevenConeresidualRow11 x v hg
  · exact sevenConeresidualRow12 x v hg
  · exact sevenConeresidualRow13 x v hg
  · exact sevenConeresidualRow14 x v hg
  · exact sevenConeresidualRow15 x v hg
  · exact sevenConeresidualRow16 x v hg
  · exact sevenConeresidualRow17 x v hg
  · exact sevenConeresidualRow18 x v hg
  · exact sevenConeresidualRow19 x v hg
  · exact sevenConeresidualRow20 x v hg
  · exact sevenConeresidualRow21 x v hg
  · exact sevenConeresidualRow22 x v hg
  · exact sevenConeresidualRow23 x v hg
  · exact sevenConeresidualRow24 x v hg
  · exact sevenConeresidualRow25 x v hg
  · exact sevenConeresidualRow26 x v hg
  · exact sevenConeresidualRow27 x v hg
  · exact sevenConeresidualRow28 x v hg
  · exact sevenConeresidualRow29 x v hg
  · exact sevenConeresidualRow30 x v hg
  · exact sevenConeresidualRow31 x v hg
  · exact sevenConeresidualRow32 x v hg
  · exact sevenConeresidualRow33 x v hg
  · exact sevenConeresidualRow34 x v hg
  · exact sevenConeresidualRow35 x v hg

#print axioms sevenConeresidualActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeHVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeHRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[0]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (0:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeHRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[1]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (1:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeHRow02 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[2]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (2:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeHRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[3]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (3:Fin 9) := by
  change v 88 = _
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h38 h5 h4 h0
  simp only [h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h38,h5,h4,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeHRow04 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[4]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (4:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeHRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[5]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (5:Fin 9) := by
  change v 4 = _
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h4
  simp only [h4]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeHRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[6]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (6:Fin 9) := by
  change v 0 = _
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h0
  simp only [h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeHRow07 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[7]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (7:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeHRow08 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitH[8]! v = sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) (8:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitH,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeHActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=9) sevenCubeLitH v =
      (fun i : Fin 9 => sevenH (fun j : Fin 37 => x j.val) (x 5) (x 38) i) := by
  funext i
  fin_cases i
  · exact sevenCubeHRow00 x v hg
  · exact sevenCubeHRow01 x v hg
  · exact sevenCubeHRow02 x v hg
  · exact sevenCubeHRow03 x v hg
  · exact sevenCubeHRow04 x v hg
  · exact sevenCubeHRow05 x v hg
  · exact sevenCubeHRow06 x v hg
  · exact sevenCubeHRow07 x v hg
  · exact sevenCubeHRow08 x v hg

#print axioms sevenCubeHActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeTVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeTRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[0]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (0:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeTRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[1]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (1:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeTRow02 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[2]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (2:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeTRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[3]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (3:Fin 13) := by
  change v 3 = _
  have h3 := hg 3 (.input 3) (by decide +kernel)
  simp only [graphOpReal] at h3
  simp only [h3]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeTRow04 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[4]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (4:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeTRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[5]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (5:Fin 13) := by
  change v 2 = _
  have h2 := hg 2 (.input 2) (by decide +kernel)
  simp only [graphOpReal] at h2
  simp only [h2]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeTRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[6]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (6:Fin 13) := by
  change v 1 = _
  have h1 := hg 1 (.input 1) (by decide +kernel)
  simp only [graphOpReal] at h1
  simp only [h1]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeTRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[7]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (7:Fin 13) := by
  change v 92 = _
  have h92 := hg 92 (.add 90 91) (by decide +kernel)
  have h91 := hg 91 (.mul 4 78) (by decide +kernel)
  have h90 := hg 90 (.add 88 89) (by decide +kernel)
  have h89 := hg 89 (.mul 0 83) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h92 h91 h90 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h38 h5 h4 h0
  simp only [h92,h91,h90,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h38,h5,h4,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeTRow08 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[8]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (8:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeTRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[9]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (9:Fin 13) := by
  change v 93 = _
  have h93 := hg 93 (.add 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h93 h83 h82 h81 h80 h79 h5 h4
  simp only [h93,h83,h82,h81,h80,h79,h5,h4]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeTRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[10]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (10:Fin 13) := by
  change v 94 = _
  have h94 := hg 94 (.add 0 78) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h94 h78 h77 h76 h75 h0
  simp only [h94,h78,h77,h76,h75,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeTRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[11]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (11:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeTRow12 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitT[12]! v = sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) (12:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitT,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeTActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=13) sevenCubeLitT v =
      (fun i : Fin 13 => sevenT (fun j : Fin 37 => x j.val) (x 5) (x 38) i) := by
  funext i
  fin_cases i
  · exact sevenCubeTRow00 x v hg
  · exact sevenCubeTRow01 x v hg
  · exact sevenCubeTRow02 x v hg
  · exact sevenCubeTRow03 x v hg
  · exact sevenCubeTRow04 x v hg
  · exact sevenCubeTRow05 x v hg
  · exact sevenCubeTRow06 x v hg
  · exact sevenCubeTRow07 x v hg
  · exact sevenCubeTRow08 x v hg
  · exact sevenCubeTRow09 x v hg
  · exact sevenCubeTRow10 x v hg
  · exact sevenCubeTRow11 x v hg
  · exact sevenCubeTRow12 x v hg

#print axioms sevenCubeTActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeMVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeMRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[0]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (0:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeMRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[1]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (1:Fin 13) := by
  change v 9 = _
  have h9 := hg 9 (.input 9) (by decide +kernel)
  simp only [graphOpReal] at h9
  simp only [h9]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[2]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (2:Fin 13) := by
  change v 8 = _
  have h8 := hg 8 (.input 8) (by decide +kernel)
  simp only [graphOpReal] at h8
  simp only [h8]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[3]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (3:Fin 13) := by
  change v 104 = _
  have h104 := hg 104 (.add 3 101) (by decide +kernel)
  have h101 := hg 101 (.mul 6 88) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h6 := hg 6 (.input 6) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h3 := hg 3 (.input 3) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h104 h101 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h38 h6 h5 h4 h3 h0
  simp only [h104,h101,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h38,h6,h5,h4,h3,h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  left
  ring

theorem sevenCubeMRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[4]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (4:Fin 13) := by
  change v 7 = _
  have h7 := hg 7 (.input 7) (by decide +kernel)
  simp only [graphOpReal] at h7
  simp only [h7]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[5]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (5:Fin 13) := by
  change v 105 = _
  have h105 := hg 105 (.add 2 102) (by decide +kernel)
  have h102 := hg 102 (.mul 4 6) (by decide +kernel)
  have h6 := hg 6 (.input 6) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h2 := hg 2 (.input 2) (by decide +kernel)
  simp only [graphOpReal] at h105 h102 h6 h4 h2
  simp only [h105,h102,h6,h4,h2]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[6]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (6:Fin 13) := by
  change v 106 = _
  have h106 := hg 106 (.add 1 103) (by decide +kernel)
  have h103 := hg 103 (.mul 0 6) (by decide +kernel)
  have h6 := hg 6 (.input 6) (by decide +kernel)
  have h1 := hg 1 (.input 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h106 h103 h6 h1 h0
  simp only [h106,h103,h6,h1,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[7]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (7:Fin 13) := by
  change v 92 = _
  have h92 := hg 92 (.add 90 91) (by decide +kernel)
  have h91 := hg 91 (.mul 4 78) (by decide +kernel)
  have h90 := hg 90 (.add 88 89) (by decide +kernel)
  have h89 := hg 89 (.mul 0 83) (by decide +kernel)
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h92 h91 h90 h89 h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h78 h77 h76 h75 h38 h5 h4 h0
  simp only [h92,h91,h90,h89,h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h78,h77,h76,h75,h38,h5,h4,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[8]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (8:Fin 13) := by
  change v 6 = _
  have h6 := hg 6 (.input 6) (by decide +kernel)
  simp only [graphOpReal] at h6
  simp only [h6]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[9]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (9:Fin 13) := by
  change v 93 = _
  have h93 := hg 93 (.add 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h93 h83 h82 h81 h80 h79 h5 h4
  simp only [h93,h83,h82,h81,h80,h79,h5,h4]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[10]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (10:Fin 13) := by
  change v 94 = _
  have h94 := hg 94 (.add 0 78) (by decide +kernel)
  have h78 := hg 78 (.mul 76 77) (by decide +kernel)
  have h77 := hg 77 (.const 4 3) (by decide +kernel)
  have h76 := hg 76 (.mul 0 75) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h94 h78 h77 h76 h75 h0
  simp only [h94,h78,h77,h76,h75,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeMRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[11]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (11:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeMRow12 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitM[12]! v = sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) (12:Fin 13) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitM,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeMActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=13) sevenCubeLitM v =
      (fun i : Fin 13 => sevenM (fun j : Fin 37 => x j.val) (x 5) (x 38) i) := by
  funext i
  fin_cases i
  · exact sevenCubeMRow00 x v hg
  · exact sevenCubeMRow01 x v hg
  · exact sevenCubeMRow02 x v hg
  · exact sevenCubeMRow03 x v hg
  · exact sevenCubeMRow04 x v hg
  · exact sevenCubeMRow05 x v hg
  · exact sevenCubeMRow06 x v hg
  · exact sevenCubeMRow07 x v hg
  · exact sevenCubeMRow08 x v hg
  · exact sevenCubeMRow09 x v hg
  · exact sevenCubeMRow10 x v hg
  · exact sevenCubeMRow11 x v hg
  · exact sevenCubeMRow12 x v hg

#print axioms sevenCubeMActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeRVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeRRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[0]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (0:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeRRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[1]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (1:Fin 9) := by
  change v 12 = _
  have h12 := hg 12 (.input 12) (by decide +kernel)
  simp only [graphOpReal] at h12
  simp only [h12]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeRRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[2]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (2:Fin 9) := by
  change v 11 = _
  have h11 := hg 11 (.input 11) (by decide +kernel)
  simp only [graphOpReal] at h11
  simp only [h11]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeRRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[3]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (3:Fin 9) := by
  change v 88 = _
  have h88 := hg 88 (.add 85 87) (by decide +kernel)
  have h87 := hg 87 (.mul 38 86) (by decide +kernel)
  have h86 := hg 86 (.const 1 4) (by decide +kernel)
  have h85 := hg 85 (.mul 0 84) (by decide +kernel)
  have h84 := hg 84 (.sub 4 83) (by decide +kernel)
  have h83 := hg 83 (.mul 81 82) (by decide +kernel)
  have h82 := hg 82 (.const 1 3) (by decide +kernel)
  have h81 := hg 81 (.sub 5 80) (by decide +kernel)
  have h80 := hg 80 (.mul 4 79) (by decide +kernel)
  have h79 := hg 79 (.const 4 1) (by decide +kernel)
  have h38 := hg 38 (.input 38) (by decide +kernel)
  have h5 := hg 5 (.input 5) (by decide +kernel)
  have h4 := hg 4 (.input 4) (by decide +kernel)
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h88 h87 h86 h85 h84 h83 h82 h81 h80 h79 h38 h5 h4 h0
  simp only [h88,h87,h86,h85,h84,h83,h82,h81,h80,h79,h38,h5,h4,h0]
  seven_norm_then_ring norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeRRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[4]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (4:Fin 9) := by
  change v 10 = _
  have h10 := hg 10 (.input 10) (by decide +kernel)
  simp only [graphOpReal] at h10
  simp only [h10]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeRRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[5]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (5:Fin 9) := by
  change v 4 = _
  have h4 := hg 4 (.input 4) (by decide +kernel)
  simp only [graphOpReal] at h4
  simp only [h4]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeRRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[6]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (6:Fin 9) := by
  change v 0 = _
  have h0 := hg 0 (.input 0) (by decide +kernel)
  simp only [graphOpReal] at h0
  simp only [h0]
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem sevenCubeRRow07 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[7]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (7:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeRRow08 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitR[8]! v = sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) (8:Fin 9) := by
  norm_num [sevenM,sevenR,sevenN,sevenK,sevenO,sevenP,sevenOld,sevenUpper,sevenLow,sevenH,sevenT,sevenHvec,sevenTvec,sevenW,sevenD,sevenE,padSlots,Matrix.vecHead,Matrix.vecTail,Function.comp_def,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sevenCubeLitR,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeRActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=9) sevenCubeLitR v =
      (fun i : Fin 9 => sevenR (fun j : Fin 37 => x j.val) (x 5) (x 38) i) := by
  funext i
  fin_cases i
  · exact sevenCubeRRow00 x v hg
  · exact sevenCubeRRow01 x v hg
  · exact sevenCubeRRow02 x v hg
  · exact sevenCubeRRow03 x v hg
  · exact sevenCubeRRow04 x v hg
  · exact sevenCubeRRow05 x v hg
  · exact sevenCubeRRow06 x v hg
  · exact sevenCubeRRow07 x v hg
  · exact sevenCubeRRow08 x v hg

#print axioms sevenCubeRActualVec
end
end ChapterSixVolume
end
