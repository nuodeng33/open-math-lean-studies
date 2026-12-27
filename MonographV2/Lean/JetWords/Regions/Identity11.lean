import SevenNormThenRingPilot
import JetWords.Regions.Identity04
import JetWords.Regions.Identity05
import JetWords.Regions.Identity01
import JetWords.Regions.Identity08

-- SevenDirectCuberesidualVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCuberesidualRow00 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[0]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (0:Fin 36))]! v - v ((0:ℕ)+39) := by
  change v 2071 = _
  have h2071 := hg 2071 (.sub 2048 39) (by decide +kernel)
  simp only [graphOpReal] at h2071
  simp only [h2071]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow01 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[1]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (1:Fin 36))]! v - v ((1:ℕ)+39) := by
  change v 2072 = _
  have h2072 := hg 2072 (.sub 2046 40) (by decide +kernel)
  simp only [graphOpReal] at h2072
  simp only [h2072]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow02 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[2]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (2:Fin 36))]! v - v ((2:ℕ)+39) := by
  change v 2073 = _
  have h2073 := hg 2073 (.sub 2045 41) (by decide +kernel)
  simp only [graphOpReal] at h2073
  simp only [h2073]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[3]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (3:Fin 36))]! v - v ((3:ℕ)+39) := by
  change v 2074 = _
  have h2074 := hg 2074 (.sub 2044 42) (by decide +kernel)
  simp only [graphOpReal] at h2074
  simp only [h2074]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow04 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[4]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (4:Fin 36))]! v - v ((4:ℕ)+39) := by
  change v 2075 = _
  have h2075 := hg 2075 (.sub 2043 43) (by decide +kernel)
  simp only [graphOpReal] at h2075
  simp only [h2075]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[5]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (5:Fin 36))]! v - v ((5:ℕ)+39) := by
  change v 2076 = _
  have h2076 := hg 2076 (.sub 2042 44) (by decide +kernel)
  simp only [graphOpReal] at h2076
  simp only [h2076]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[6]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (6:Fin 36))]! v - v ((6:ℕ)+39) := by
  change v 2077 = _
  have h2077 := hg 2077 (.sub 2041 45) (by decide +kernel)
  simp only [graphOpReal] at h2077
  simp only [h2077]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[7]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (7:Fin 36))]! v - v ((7:ℕ)+39) := by
  change v 2078 = _
  have h2078 := hg 2078 (.sub 2040 46) (by decide +kernel)
  simp only [graphOpReal] at h2078
  simp only [h2078]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[8]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (8:Fin 36))]! v - v ((8:ℕ)+39) := by
  change v 2079 = _
  have h2079 := hg 2079 (.sub 2039 47) (by decide +kernel)
  simp only [graphOpReal] at h2079
  simp only [h2079]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[9]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (9:Fin 36))]! v - v ((9:ℕ)+39) := by
  change v 2080 = _
  have h2080 := hg 2080 (.sub 2038 48) (by decide +kernel)
  simp only [graphOpReal] at h2080
  simp only [h2080]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[10]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (10:Fin 36))]! v - v ((10:ℕ)+39) := by
  change v 2081 = _
  have h2081 := hg 2081 (.sub 2037 49) (by decide +kernel)
  simp only [graphOpReal] at h2081
  simp only [h2081]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[11]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (11:Fin 36))]! v - v ((11:ℕ)+39) := by
  change v 2082 = _
  have h2082 := hg 2082 (.sub 2036 50) (by decide +kernel)
  simp only [graphOpReal] at h2082
  simp only [h2082]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[12]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (12:Fin 36))]! v - v ((12:ℕ)+39) := by
  change v 2083 = _
  have h2083 := hg 2083 (.sub 2035 51) (by decide +kernel)
  simp only [graphOpReal] at h2083
  simp only [h2083]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[13]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (13:Fin 36))]! v - v ((13:ℕ)+39) := by
  change v 2084 = _
  have h2084 := hg 2084 (.sub 2034 52) (by decide +kernel)
  simp only [graphOpReal] at h2084
  simp only [h2084]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[14]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (14:Fin 36))]! v - v ((14:ℕ)+39) := by
  change v 2085 = _
  have h2085 := hg 2085 (.sub 2033 53) (by decide +kernel)
  simp only [graphOpReal] at h2085
  simp only [h2085]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[15]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (15:Fin 36))]! v - v ((15:ℕ)+39) := by
  change v 2086 = _
  have h2086 := hg 2086 (.sub 2032 54) (by decide +kernel)
  simp only [graphOpReal] at h2086
  simp only [h2086]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[16]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (16:Fin 36))]! v - v ((16:ℕ)+39) := by
  change v 2087 = _
  have h2087 := hg 2087 (.sub 1997 55) (by decide +kernel)
  simp only [graphOpReal] at h2087
  simp only [h2087]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[17]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (17:Fin 36))]! v - v ((17:ℕ)+39) := by
  change v 2088 = _
  have h2088 := hg 2088 (.sub 1995 56) (by decide +kernel)
  simp only [graphOpReal] at h2088
  simp only [h2088]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[18]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (18:Fin 36))]! v - v ((18:ℕ)+39) := by
  change v 2089 = _
  have h2089 := hg 2089 (.sub 1939 57) (by decide +kernel)
  simp only [graphOpReal] at h2089
  simp only [h2089]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow19 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[19]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (19:Fin 36))]! v - v ((19:ℕ)+39) := by
  change v 2090 = _
  have h2090 := hg 2090 (.sub 1943 58) (by decide +kernel)
  simp only [graphOpReal] at h2090
  simp only [h2090]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow20 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[20]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (20:Fin 36))]! v - v ((20:ℕ)+39) := by
  change v 2091 = _
  have h2091 := hg 2091 (.sub 1845 59) (by decide +kernel)
  simp only [graphOpReal] at h2091
  simp only [h2091]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow21 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[21]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (21:Fin 36))]! v - v ((21:ℕ)+39) := by
  change v 2092 = _
  have h2092 := hg 2092 (.sub 1849 60) (by decide +kernel)
  simp only [graphOpReal] at h2092
  simp only [h2092]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow22 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[22]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (22:Fin 36))]! v - v ((22:ℕ)+39) := by
  change v 2093 = _
  have h2093 := hg 2093 (.sub 1751 61) (by decide +kernel)
  simp only [graphOpReal] at h2093
  simp only [h2093]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow23 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[23]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (23:Fin 36))]! v - v ((23:ℕ)+39) := by
  change v 2094 = _
  have h2094 := hg 2094 (.sub 1755 62) (by decide +kernel)
  simp only [graphOpReal] at h2094
  simp only [h2094]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow24 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[24]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (24:Fin 36))]! v - v ((24:ℕ)+39) := by
  change v 2095 = _
  have h2095 := hg 2095 (.sub 1657 63) (by decide +kernel)
  simp only [graphOpReal] at h2095
  simp only [h2095]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow25 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[25]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (25:Fin 36))]! v - v ((25:ℕ)+39) := by
  change v 2096 = _
  have h2096 := hg 2096 (.sub 1661 64) (by decide +kernel)
  simp only [graphOpReal] at h2096
  simp only [h2096]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow26 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[26]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (26:Fin 36))]! v - v ((26:ℕ)+39) := by
  change v 2097 = _
  have h2097 := hg 2097 (.sub 1563 65) (by decide +kernel)
  simp only [graphOpReal] at h2097
  simp only [h2097]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow27 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[27]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (27:Fin 36))]! v - v ((27:ℕ)+39) := by
  change v 2098 = _
  have h2098 := hg 2098 (.sub 2063 66) (by decide +kernel)
  simp only [graphOpReal] at h2098
  simp only [h2098]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow28 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[28]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (28:Fin 36))]! v - v ((28:ℕ)+39) := by
  change v 2099 = _
  have h2099 := hg 2099 (.sub 1469 67) (by decide +kernel)
  simp only [graphOpReal] at h2099
  simp only [h2099]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow29 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[29]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (29:Fin 36))]! v - v ((29:ℕ)+39) := by
  change v 2100 = _
  have h2100 := hg 2100 (.sub 2062 68) (by decide +kernel)
  simp only [graphOpReal] at h2100
  simp only [h2100]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow30 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[30]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (30:Fin 36))]! v - v ((30:ℕ)+39) := by
  change v 2101 = _
  have h2101 := hg 2101 (.sub 2060 69) (by decide +kernel)
  simp only [graphOpReal] at h2101
  simp only [h2101]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow31 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[31]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (31:Fin 36))]! v - v ((31:ℕ)+39) := by
  change v 2102 = _
  have h2102 := hg 2102 (.sub 2070 70) (by decide +kernel)
  simp only [graphOpReal] at h2102
  simp only [h2102]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow32 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[32]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (32:Fin 36))]! v - v ((32:ℕ)+39) := by
  change v 2103 = _
  have h2103 := hg 2103 (.sub 2058 71) (by decide +kernel)
  simp only [graphOpReal] at h2103
  simp only [h2103]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow33 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[33]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (33:Fin 36))]! v - v ((33:ℕ)+39) := by
  change v 2104 = _
  have h2104 := hg 2104 (.sub 2069 72) (by decide +kernel)
  simp only [graphOpReal] at h2104
  simp only [h2104]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow34 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[34]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (34:Fin 36))]! v - v ((34:ℕ)+39) := by
  change v 2105 = _
  have h2105 := hg 2105 (.sub 2067 73) (by decide +kernel)
  simp only [graphOpReal] at h2105
  simp only [h2105]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualRow35 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitresidual[35]! v = sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex (35:Fin 36))]! v - v ((35:ℕ)+39) := by
  change v 2106 = _
  have h2106 := hg 2106 (.sub 2065 74) (by decide +kernel)
  simp only [graphOpReal] at h2106
  simp only [h2106]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitY,sevenGraphActiveIndex]

theorem sevenCuberesidualActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=36) sevenCubeLitresidual v =
      (fun i : Fin 36 => sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex i)]! v - v (i.val+39)) := by
  funext i
  fin_cases i
  · exact sevenCuberesidualRow00 x v hg
  · exact sevenCuberesidualRow01 x v hg
  · exact sevenCuberesidualRow02 x v hg
  · exact sevenCuberesidualRow03 x v hg
  · exact sevenCuberesidualRow04 x v hg
  · exact sevenCuberesidualRow05 x v hg
  · exact sevenCuberesidualRow06 x v hg
  · exact sevenCuberesidualRow07 x v hg
  · exact sevenCuberesidualRow08 x v hg
  · exact sevenCuberesidualRow09 x v hg
  · exact sevenCuberesidualRow10 x v hg
  · exact sevenCuberesidualRow11 x v hg
  · exact sevenCuberesidualRow12 x v hg
  · exact sevenCuberesidualRow13 x v hg
  · exact sevenCuberesidualRow14 x v hg
  · exact sevenCuberesidualRow15 x v hg
  · exact sevenCuberesidualRow16 x v hg
  · exact sevenCuberesidualRow17 x v hg
  · exact sevenCuberesidualRow18 x v hg
  · exact sevenCuberesidualRow19 x v hg
  · exact sevenCuberesidualRow20 x v hg
  · exact sevenCuberesidualRow21 x v hg
  · exact sevenCuberesidualRow22 x v hg
  · exact sevenCuberesidualRow23 x v hg
  · exact sevenCuberesidualRow24 x v hg
  · exact sevenCuberesidualRow25 x v hg
  · exact sevenCuberesidualRow26 x v hg
  · exact sevenCuberesidualRow27 x v hg
  · exact sevenCuberesidualRow28 x v hg
  · exact sevenCuberesidualRow29 x v hg
  · exact sevenCuberesidualRow30 x v hg
  · exact sevenCuberesidualRow31 x v hg
  · exact sevenCuberesidualRow32 x v hg
  · exact sevenCuberesidualRow33 x v hg
  · exact sevenCuberesidualRow34 x v hg
  · exact sevenCuberesidualRow35 x v hg

#print axioms sevenCuberesidualActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeBVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeBRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[9]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (9:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (9:ℕ) := by
  change v 941 = _
  have h941 := hg 941 (.add 767 940) (by decide +kernel)
  have h940 := hg 940 (.mul 75 912) (by decide +kernel)
  have h912 := hg 912 (.add 903 911) (by decide +kernel)
  have h911 := hg 911 (.mul 13 20) (by decide +kernel)
  have h903 := hg 903 (.add 889 902) (by decide +kernel)
  have h902 := hg 902 (.mul 110 111) (by decide +kernel)
  have h889 := hg 889 (.add 872 888) (by decide +kernel)
  have h888 := hg 888 (.mul 18 109) (by decide +kernel)
  have h872 := hg 872 (.add 861 871) (by decide +kernel)
  have h871 := hg 871 (.mul 14 112) (by decide +kernel)
  have h861 := hg 861 (.add 828 860) (by decide +kernel)
  have h860 := hg 860 (.mul 108 113) (by decide +kernel)
  have h828 := hg 828 (.mul 16 17) (by decide +kernel)
  have h767 := hg 767 (.add 751 766) (by decide +kernel)
  have h766 := hg 766 (.mul 6 12) (by decide +kernel)
  have h751 := hg 751 (.add 738 750) (by decide +kernel)
  have h750 := hg 750 (.mul 11 93) (by decide +kernel)
  have h738 := hg 738 (.add 725 737) (by decide +kernel)
  have h737 := hg 737 (.mul 89 107) (by decide +kernel)
  have h725 := hg 725 (.add 709 724) (by decide +kernel)
  have h724 := hg 724 (.mul 10 106) (by decide +kernel)
  have h709 := hg 709 (.add 699 708) (by decide +kernel)
  have h708 := hg 708 (.mul 4 7) (by decide +kernel)
  have h699 := hg 699 (.add 9 698) (by decide +kernel)
  have h698 := hg 698 (.mul 0 105) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h941 h940 h912 h911 h903 h902 h889 h888 h872 h871 h861 h860 h828 h767 h766 h751 h750 h738 h737 h725 h724 h709 h708 h699 h698 h75
  simp only [h941,h940,h912,h911,h903,h902,h889,h888,h872,h871,h861,h860,h828,h767,h766,h751,h750,h738,h737,h725,h724,h709,h708,h699,h698,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[10]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (10:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (10:ℕ) := by
  change v 943 = _
  have h943 := hg 943 (.add 786 942) (by decide +kernel)
  have h942 := hg 942 (.mul 75 914) (by decide +kernel)
  have h914 := hg 914 (.add 905 913) (by decide +kernel)
  have h913 := hg 913 (.mul 13 19) (by decide +kernel)
  have h905 := hg 905 (.add 892 904) (by decide +kernel)
  have h904 := hg 904 (.mul 18 110) (by decide +kernel)
  have h892 := hg 892 (.add 874 891) (by decide +kernel)
  have h891 := hg 891 (.mul 73 890) (by decide +kernel)
  have h890 := hg 890 (.mul 109 112) (by decide +kernel)
  have h874 := hg 874 (.add 840 873) (by decide +kernel)
  have h873 := hg 873 (.mul 14 113) (by decide +kernel)
  have h840 := hg 840 (.mul 15 17) (by decide +kernel)
  have h786 := hg 786 (.add 777 785) (by decide +kernel)
  have h785 := hg 785 (.mul 74 782) (by decide +kernel)
  have h782 := hg 782 (.mul 89 94) (by decide +kernel)
  have h777 := hg 777 (.add 769 776) (by decide +kernel)
  have h776 := hg 776 (.mul 73 775) (by decide +kernel)
  have h775 := hg 775 (.mul 12 94) (by decide +kernel)
  have h769 := hg 769 (.add 763 768) (by decide +kernel)
  have h768 := hg 768 (.mul 6 11) (by decide +kernel)
  have h763 := hg 763 (.add 754 762) (by decide +kernel)
  have h762 := hg 762 (.mul 74 759) (by decide +kernel)
  have h759 := hg 759 (.mul 4 93) (by decide +kernel)
  have h754 := hg 754 (.add 740 753) (by decide +kernel)
  have h753 := hg 753 (.mul 73 752) (by decide +kernel)
  have h752 := hg 752 (.mul 89 93) (by decide +kernel)
  have h740 := hg 740 (.add 728 739) (by decide +kernel)
  have h739 := hg 739 (.mul 10 107) (by decide +kernel)
  have h728 := hg 728 (.add 711 727) (by decide +kernel)
  have h727 := hg 727 (.mul 73 726) (by decide +kernel)
  have h726 := hg 726 (.mul 4 106) (by decide +kernel)
  have h711 := hg 711 (.add 8 710) (by decide +kernel)
  have h710 := hg 710 (.mul 0 7) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h943 h942 h914 h913 h905 h904 h892 h891 h890 h874 h873 h840 h786 h785 h782 h777 h776 h775 h769 h768 h763 h762 h759 h754 h753 h752 h740 h739 h728 h727 h726 h711 h710 h75
  simp only [h943,h942,h914,h913,h905,h904,h892,h891,h890,h874,h873,h840,h786,h785,h782,h777,h776,h775,h769,h768,h763,h762,h759,h754,h753,h752,h740,h739,h728,h727,h726,h711,h710,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[11]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (11:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (11:ℕ) := by
  change v 945 = _
  have h945 := hg 945 (.add 797 944) (by decide +kernel)
  have h944 := hg 944 (.mul 75 916) (by decide +kernel)
  have h916 := hg 916 (.add 907 915) (by decide +kernel)
  have h915 := hg 915 (.mul 13 111) (by decide +kernel)
  have h907 := hg 907 (.add 896 906) (by decide +kernel)
  have h906 := hg 906 (.mul 110 112) (by decide +kernel)
  have h896 := hg 896 (.add 862 895) (by decide +kernel)
  have h895 := hg 895 (.mul 109 113) (by decide +kernel)
  have h862 := hg 862 (.mul 17 108) (by decide +kernel)
  have h797 := hg 797 (.add 781 796) (by decide +kernel)
  have h796 := hg 796 (.mul 12 95) (by decide +kernel)
  have h781 := hg 781 (.add 770 780) (by decide +kernel)
  have h780 := hg 780 (.mul 11 94) (by decide +kernel)
  have h770 := hg 770 (.add 102 758) (by decide +kernel)
  have h758 := hg 758 (.add 742 757) (by decide +kernel)
  have h757 := hg 757 (.mul 10 93) (by decide +kernel)
  have h742 := hg 742 (.add 732 741) (by decide +kernel)
  have h741 := hg 741 (.mul 4 107) (by decide +kernel)
  have h732 := hg 732 (.add 105 731) (by decide +kernel)
  have h731 := hg 731 (.mul 0 106) (by decide +kernel)
  have h102 := hg 102 (.mul 6 89) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h945 h944 h916 h915 h907 h906 h896 h895 h862 h797 h796 h781 h780 h770 h758 h757 h742 h741 h732 h731 h102 h75
  simp only [h945,h944,h916,h915,h907,h906,h896,h895,h862,h797,h796,h781,h780,h770,h758,h757,h742,h741,h732,h731,h102,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[12]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (12:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (12:ℕ) := by
  change v 947 = _
  have h947 := hg 947 (.add 799 946) (by decide +kernel)
  have h946 := hg 946 (.mul 75 918) (by decide +kernel)
  have h918 := hg 918 (.add 909 917) (by decide +kernel)
  have h917 := hg 917 (.mul 13 18) (by decide +kernel)
  have h909 := hg 909 (.add 875 908) (by decide +kernel)
  have h908 := hg 908 (.mul 110 113) (by decide +kernel)
  have h875 := hg 875 (.mul 14 17) (by decide +kernel)
  have h799 := hg 799 (.add 793 798) (by decide +kernel)
  have h798 := hg 798 (.mul 11 95) (by decide +kernel)
  have h793 := hg 793 (.add 784 792) (by decide +kernel)
  have h792 := hg 792 (.mul 74 789) (by decide +kernel)
  have h789 := hg 789 (.mul 4 94) (by decide +kernel)
  have h784 := hg 784 (.add 772 783) (by decide +kernel)
  have h783 := hg 783 (.mul 73 782) (by decide +kernel)
  have h782 := hg 782 (.mul 89 94) (by decide +kernel)
  have h772 := hg 772 (.add 761 771) (by decide +kernel)
  have h771 := hg 771 (.mul 6 10) (by decide +kernel)
  have h761 := hg 761 (.add 744 760) (by decide +kernel)
  have h760 := hg 760 (.mul 73 759) (by decide +kernel)
  have h759 := hg 759 (.mul 4 93) (by decide +kernel)
  have h744 := hg 744 (.add 7 743) (by decide +kernel)
  have h743 := hg 743 (.mul 0 107) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h947 h946 h918 h917 h909 h908 h875 h799 h798 h793 h792 h789 h784 h783 h782 h772 h771 h761 h760 h759 h744 h743 h75
  simp only [h947,h946,h918,h917,h909,h908,h875,h799,h798,h793,h792,h789,h784,h783,h782,h772,h771,h761,h760,h759,h744,h743,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[13]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (13:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (13:ℕ) := by
  change v 949 = _
  have h949 := hg 949 (.add 808 948) (by decide +kernel)
  have h948 := hg 948 (.mul 75 920) (by decide +kernel)
  have h920 := hg 920 (.add 897 919) (by decide +kernel)
  have h919 := hg 919 (.mul 13 112) (by decide +kernel)
  have h897 := hg 897 (.mul 17 109) (by decide +kernel)
  have h808 := hg 808 (.add 12 801) (by decide +kernel)
  have h801 := hg 801 (.add 788 800) (by decide +kernel)
  have h800 := hg 800 (.mul 89 95) (by decide +kernel)
  have h788 := hg 788 (.add 773 787) (by decide +kernel)
  have h787 := hg 787 (.mul 10 94) (by decide +kernel)
  have h773 := hg 773 (.add 103 765) (by decide +kernel)
  have h765 := hg 765 (.add 106 764) (by decide +kernel)
  have h764 := hg 764 (.mul 0 93) (by decide +kernel)
  have h103 := hg 103 (.mul 4 6) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h949 h948 h920 h919 h897 h808 h801 h800 h788 h787 h773 h765 h764 h103 h75
  simp only [h949,h948,h920,h919,h897,h808,h801,h800,h788,h787,h773,h765,h764,h103,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[14]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (14:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (14:ℕ) := by
  change v 951 = _
  have h951 := hg 951 (.add 809 950) (by decide +kernel)
  have h950 := hg 950 (.mul 75 922) (by decide +kernel)
  have h922 := hg 922 (.add 910 921) (by decide +kernel)
  have h921 := hg 921 (.mul 13 113) (by decide +kernel)
  have h910 := hg 910 (.mul 17 110) (by decide +kernel)
  have h809 := hg 809 (.add 11 803) (by decide +kernel)
  have h803 := hg 803 (.add 791 802) (by decide +kernel)
  have h802 := hg 802 (.mul 10 95) (by decide +kernel)
  have h791 := hg 791 (.add 774 790) (by decide +kernel)
  have h790 := hg 790 (.mul 73 789) (by decide +kernel)
  have h789 := hg 789 (.mul 4 94) (by decide +kernel)
  have h774 := hg 774 (.add 104 107) (by decide +kernel)
  have h104 := hg 104 (.mul 0 6) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h951 h950 h922 h921 h910 h809 h803 h802 h791 h790 h789 h774 h104 h75
  simp only [h951,h950,h922,h921,h910,h809,h803,h802,h791,h790,h789,h774,h104,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[15]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (15:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (15:ℕ) := by
  change v 810 = _
  have h810 := hg 810 (.add 89 805) (by decide +kernel)
  have h805 := hg 805 (.add 795 804) (by decide +kernel)
  have h804 := hg 804 (.mul 4 95) (by decide +kernel)
  have h795 := hg 795 (.add 93 794) (by decide +kernel)
  have h794 := hg 794 (.mul 0 94) (by decide +kernel)
  simp only [graphOpReal] at h810 h805 h804 h795 h794
  simp only [h810,h805,h804,h795,h794]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[16]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (16:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (16:ℕ) := by
  change v 953 = _
  have h953 := hg 953 (.add 811 952) (by decide +kernel)
  have h952 := hg 952 (.mul 75 923) (by decide +kernel)
  have h923 := hg 923 (.mul 13 17) (by decide +kernel)
  have h811 := hg 811 (.add 10 807) (by decide +kernel)
  have h807 := hg 807 (.add 6 806) (by decide +kernel)
  have h806 := hg 806 (.mul 0 95) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h953 h952 h923 h811 h807 h806 h75
  simp only [h953,h952,h923,h811,h807,h806,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[17]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (17:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (17:ℕ) := by
  change v 812 = _
  have h812 := hg 812 (.add 4 94) (by decide +kernel)
  simp only [graphOpReal] at h812
  simp only [h812]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[18]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (18:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (18:ℕ) := by
  change v 813 = _
  have h813 := hg 813 (.add 0 95) (by decide +kernel)
  simp only [graphOpReal] at h813
  simp only [h813]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeBRow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[19]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (19:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (19:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitB,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeBRow20 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitB[20]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) (20:ℕ) - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) (20:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitM,sevenConeLitR,sevenConeLitN,sevenConeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitB,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeBActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=21) sevenConeLitB v =
      (fun i : Fin 21 => convCoeff (v 73) (v 74) (sevenLiteralVec (n:=13) sevenConeLitM v) (sevenLiteralVec (n:=9) sevenConeLitR v) i.val - convCoeff (v 73) (v 74) (sevenLiteralVec (n:=9) sevenConeLitN v) (sevenLiteralVec (n:=9) sevenConeLitK v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeBRow00 x v hg
  · exact sevenConeBRow01 x v hg
  · exact sevenConeBRow02 x v hg
  · exact sevenConeBRow03 x v hg
  · exact sevenConeBRow04 x v hg
  · exact sevenConeBRow05 x v hg
  · exact sevenConeBRow06 x v hg
  · exact sevenConeBRow07 x v hg
  · exact sevenConeBRow08 x v hg
  · exact sevenConeBRow09 x v hg
  · exact sevenConeBRow10 x v hg
  · exact sevenConeBRow11 x v hg
  · exact sevenConeBRow12 x v hg
  · exact sevenConeBRow13 x v hg
  · exact sevenConeBRow14 x v hg
  · exact sevenConeBRow15 x v hg
  · exact sevenConeBRow16 x v hg
  · exact sevenConeBRow17 x v hg
  · exact sevenConeBRow18 x v hg
  · exact sevenConeBRow19 x v hg
  · exact sevenConeBRow20 x v hg

#print axioms sevenConeBActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeFGVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenConeFGRow34 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[34]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (34:ℕ) := by
  change v 2198 = _
  have h2198 := hg 2198 (.add 1035 2175) (by decide +kernel)
  have h2175 := hg 2175 (.add 2140 2174) (by decide +kernel)
  have h2174 := hg 2174 (.mul 321 1036) (by decide +kernel)
  have h2140 := hg 2140 (.add 2131 2139) (by decide +kernel)
  have h2139 := hg 2139 (.mul 74 2136) (by decide +kernel)
  have h2136 := hg 2136 (.mul 320 810) (by decide +kernel)
  have h2131 := hg 2131 (.add 2076 2130) (by decide +kernel)
  have h2130 := hg 2130 (.mul 73 2129) (by decide +kernel)
  have h2129 := hg 2129 (.mul 320 949) (by decide +kernel)
  have h2076 := hg 2076 (.add 2044 2075) (by decide +kernel)
  have h2075 := hg 2075 (.mul 951 1002) (by decide +kernel)
  have h2044 := hg 2044 (.add 2035 2043) (by decide +kernel)
  have h2043 := hg 2043 (.mul 74 2040) (by decide +kernel)
  have h2040 := hg 2040 (.mul 318 812) (by decide +kernel)
  have h2035 := hg 2035 (.add 1977 2034) (by decide +kernel)
  have h2034 := hg 2034 (.mul 73 2033) (by decide +kernel)
  have h2033 := hg 2033 (.mul 318 810) (by decide +kernel)
  have h1977 := hg 1977 (.add 1939 1976) (by decide +kernel)
  have h1976 := hg 1976 (.mul 953 1001) (by decide +kernel)
  have h1939 := hg 1939 (.add 1878 1938) (by decide +kernel)
  have h1938 := hg 1938 (.mul 73 1937) (by decide +kernel)
  have h1937 := hg 1937 (.mul 812 999) (by decide +kernel)
  have h1878 := hg 1878 (.add 993 1877) (by decide +kernel)
  have h1877 := hg 1877 (.mul 813 997) (by decide +kernel)
  simp only [graphOpReal] at h2198 h2175 h2174 h2140 h2139 h2136 h2131 h2130 h2129 h2076 h2075 h2044 h2043 h2040 h2035 h2034 h2033 h1977 h1976 h1939 h1938 h1937 h1878 h1877
  simp only [h2198,h2175,h2174,h2140,h2139,h2136,h2131,h2130,h2129,h2076,h2075,h2044,h2043,h2040,h2035,h2034,h2033,h1977,h1976,h1939,h1938,h1937,h1878,h1877]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow35 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[35]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (35:ℕ) := by
  change v 2199 = _
  have h2199 := hg 2199 (.add 945 2177) (by decide +kernel)
  have h2177 := hg 2177 (.add 2135 2176) (by decide +kernel)
  have h2176 := hg 2176 (.mul 321 949) (by decide +kernel)
  have h2135 := hg 2135 (.add 2078 2134) (by decide +kernel)
  have h2134 := hg 2134 (.mul 320 951) (by decide +kernel)
  have h2078 := hg 2078 (.add 2039 2077) (by decide +kernel)
  have h2077 := hg 2077 (.mul 810 1002) (by decide +kernel)
  have h2039 := hg 2039 (.add 1979 2038) (by decide +kernel)
  have h2038 := hg 2038 (.mul 318 953) (by decide +kernel)
  have h1979 := hg 1979 (.add 1943 1978) (by decide +kernel)
  have h1978 := hg 1978 (.mul 812 1001) (by decide +kernel)
  have h1943 := hg 1943 (.add 995 1942) (by decide +kernel)
  have h1942 := hg 1942 (.mul 813 999) (by decide +kernel)
  simp only [graphOpReal] at h2199 h2177 h2176 h2135 h2134 h2078 h2077 h2039 h2038 h1979 h1978 h1943 h1942
  simp only [h2199,h2177,h2176,h2135,h2134,h2078,h2077,h2039,h2038,h1979,h1978,h1943,h1942]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow36 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[36]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (36:ℕ) := by
  change v 2200 = _
  have h2200 := hg 2200 (.add 1036 2179) (by decide +kernel)
  have h2179 := hg 2179 (.add 2147 2178) (by decide +kernel)
  have h2178 := hg 2178 (.mul 321 951) (by decide +kernel)
  have h2147 := hg 2147 (.add 2138 2146) (by decide +kernel)
  have h2146 := hg 2146 (.mul 74 2143) (by decide +kernel)
  have h2143 := hg 2143 (.mul 320 812) (by decide +kernel)
  have h2138 := hg 2138 (.add 2080 2137) (by decide +kernel)
  have h2137 := hg 2137 (.mul 73 2136) (by decide +kernel)
  have h2136 := hg 2136 (.mul 320 810) (by decide +kernel)
  have h2080 := hg 2080 (.add 2042 2079) (by decide +kernel)
  have h2079 := hg 2079 (.mul 953 1002) (by decide +kernel)
  have h2042 := hg 2042 (.add 1981 2041) (by decide +kernel)
  have h2041 := hg 2041 (.mul 73 2040) (by decide +kernel)
  have h2040 := hg 2040 (.mul 318 812) (by decide +kernel)
  have h1981 := hg 1981 (.add 997 1980) (by decide +kernel)
  have h1980 := hg 1980 (.mul 813 1001) (by decide +kernel)
  simp only [graphOpReal] at h2200 h2179 h2178 h2147 h2146 h2143 h2138 h2137 h2136 h2080 h2079 h2042 h2041 h2040 h1981 h1980
  simp only [h2200,h2179,h2178,h2147,h2146,h2143,h2138,h2137,h2136,h2080,h2079,h2042,h2041,h2040,h1981,h1980]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow37 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[37]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (37:ℕ) := by
  change v 2201 = _
  have h2201 := hg 2201 (.add 949 2181) (by decide +kernel)
  have h2181 := hg 2181 (.add 2142 2180) (by decide +kernel)
  have h2180 := hg 2180 (.mul 321 810) (by decide +kernel)
  have h2142 := hg 2142 (.add 2082 2141) (by decide +kernel)
  have h2141 := hg 2141 (.mul 320 953) (by decide +kernel)
  have h2082 := hg 2082 (.add 2046 2081) (by decide +kernel)
  have h2081 := hg 2081 (.mul 812 1002) (by decide +kernel)
  have h2046 := hg 2046 (.add 999 2045) (by decide +kernel)
  have h2045 := hg 2045 (.mul 318 813) (by decide +kernel)
  simp only [graphOpReal] at h2201 h2181 h2180 h2142 h2141 h2082 h2081 h2046 h2045
  simp only [h2201,h2181,h2180,h2142,h2141,h2082,h2081,h2046,h2045]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow38 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[38]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (38:ℕ) := by
  change v 2202 = _
  have h2202 := hg 2202 (.add 951 2183) (by decide +kernel)
  have h2183 := hg 2183 (.add 2145 2182) (by decide +kernel)
  have h2182 := hg 2182 (.mul 321 953) (by decide +kernel)
  have h2145 := hg 2145 (.add 2084 2144) (by decide +kernel)
  have h2144 := hg 2144 (.mul 73 2143) (by decide +kernel)
  have h2143 := hg 2143 (.mul 320 812) (by decide +kernel)
  have h2084 := hg 2084 (.add 1001 2083) (by decide +kernel)
  have h2083 := hg 2083 (.mul 813 1002) (by decide +kernel)
  simp only [graphOpReal] at h2202 h2183 h2182 h2145 h2144 h2143 h2084 h2083
  simp only [h2202,h2183,h2182,h2145,h2144,h2143,h2084,h2083]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow39 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[39]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (39:ℕ) := by
  change v 2203 = _
  have h2203 := hg 2203 (.add 810 2185) (by decide +kernel)
  have h2185 := hg 2185 (.add 2149 2184) (by decide +kernel)
  have h2184 := hg 2184 (.mul 321 812) (by decide +kernel)
  have h2149 := hg 2149 (.add 318 2148) (by decide +kernel)
  have h2148 := hg 2148 (.mul 320 813) (by decide +kernel)
  simp only [graphOpReal] at h2203 h2185 h2184 h2149 h2148
  simp only [h2203,h2185,h2184,h2149,h2148]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow40 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[40]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (40:ℕ) := by
  change v 2204 = _
  have h2204 := hg 2204 (.add 953 2187) (by decide +kernel)
  have h2187 := hg 2187 (.add 1002 2186) (by decide +kernel)
  have h2186 := hg 2186 (.mul 321 813) (by decide +kernel)
  simp only [graphOpReal] at h2204 h2187 h2186
  simp only [h2204,h2187,h2186]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow41 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[41]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (41:ℕ) := by
  change v 2205 = _
  have h2205 := hg 2205 (.add 320 812) (by decide +kernel)
  simp only [graphOpReal] at h2205
  simp only [h2205]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow42 (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[42]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (42:ℕ) := by
  change v 2206 = _
  have h2206 := hg 2206 (.add 321 813) (by decide +kernel)
  simp only [graphOpReal] at h2206
  simp only [h2206]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenConeFGRow43 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[43]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (43:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitFG,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeFGRow44 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenConeOps x v) :
    sevenRawValue sevenConeLitFG[44]! v = convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) (44:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenConeLitF,sevenConeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenConeLitFG,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenConeFGActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=45) sevenConeLitFG v =
      (fun i : Fin 45 => convCoeff (v 73) (v 74) (sevenLiteralVec (n:=25) sevenConeLitF v) (sevenLiteralVec (n:=21) sevenConeLitG v) i.val) := by
  funext i
  fin_cases i
  · exact sevenConeFGRow00 x v hg
  · exact sevenConeFGRow01 x v hg
  · exact sevenConeFGRow02 x v hg
  · exact sevenConeFGRow03 x v hg
  · exact sevenConeFGRow04 x v hg
  · exact sevenConeFGRow05 x v hg
  · exact sevenConeFGRow06 x v hg
  · exact sevenConeFGRow07 x v hg
  · exact sevenConeFGRow08 x v hg
  · exact sevenConeFGRow09 x v hg
  · exact sevenConeFGRow10 x v hg
  · exact sevenConeFGRow11 x v hg
  · exact sevenConeFGRow12 x v hg
  · exact sevenConeFGRow13 x v hg
  · exact sevenConeFGRow14 x v hg
  · exact sevenConeFGRow15 x v hg
  · exact sevenConeFGRow16 x v hg
  · exact sevenConeFGRow17 x v hg
  · exact sevenConeFGRow18 x v hg
  · exact sevenConeFGRow19 x v hg
  · exact sevenConeFGRow20 x v hg
  · exact sevenConeFGRow21 x v hg
  · exact sevenConeFGRow22 x v hg
  · exact sevenConeFGRow23 x v hg
  · exact sevenConeFGRow24 x v hg
  · exact sevenConeFGRow25 x v hg
  · exact sevenConeFGRow26 x v hg
  · exact sevenConeFGRow27 x v hg
  · exact sevenConeFGRow28 x v hg
  · exact sevenConeFGRow29 x v hg
  · exact sevenConeFGRow30 x v hg
  · exact sevenConeFGRow31 x v hg
  · exact sevenConeFGRow32 x v hg
  · exact sevenConeFGRow33 x v hg
  · exact sevenConeFGRow34 x v hg
  · exact sevenConeFGRow35 x v hg
  · exact sevenConeFGRow36 x v hg
  · exact sevenConeFGRow37 x v hg
  · exact sevenConeFGRow38 x v hg
  · exact sevenConeFGRow39 x v hg
  · exact sevenConeFGRow40 x v hg
  · exact sevenConeFGRow41 x v hg
  · exact sevenConeFGRow42 x v hg
  · exact sevenConeFGRow43 x v hg
  · exact sevenConeFGRow44 x v hg

#print axioms sevenConeFGActualVec
end
end ChapterSixVolume
end

-- SevenDirectCubeBVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeBRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[9]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (9:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (9:ℕ) := by
  change v 884 = _
  have h884 := hg 884 (.add 722 883) (by decide +kernel)
  have h883 := hg 883 (.mul 75 855) (by decide +kernel)
  have h855 := hg 855 (.add 846 854) (by decide +kernel)
  have h854 := hg 854 (.mul 13 20) (by decide +kernel)
  have h846 := hg 846 (.add 833 845) (by decide +kernel)
  have h845 := hg 845 (.mul 109 110) (by decide +kernel)
  have h833 := hg 833 (.add 818 832) (by decide +kernel)
  have h832 := hg 832 (.mul 18 108) (by decide +kernel)
  have h818 := hg 818 (.add 807 817) (by decide +kernel)
  have h817 := hg 817 (.mul 14 111) (by decide +kernel)
  have h807 := hg 807 (.add 777 806) (by decide +kernel)
  have h806 := hg 806 (.mul 107 112) (by decide +kernel)
  have h777 := hg 777 (.mul 16 17) (by decide +kernel)
  have h722 := hg 722 (.add 708 721) (by decide +kernel)
  have h721 := hg 721 (.mul 6 12) (by decide +kernel)
  have h708 := hg 708 (.add 696 707) (by decide +kernel)
  have h707 := hg 707 (.mul 11 92) (by decide +kernel)
  have h696 := hg 696 (.add 684 695) (by decide +kernel)
  have h695 := hg 695 (.mul 88 106) (by decide +kernel)
  have h684 := hg 684 (.add 670 683) (by decide +kernel)
  have h683 := hg 683 (.mul 10 105) (by decide +kernel)
  have h670 := hg 670 (.add 660 669) (by decide +kernel)
  have h669 := hg 669 (.mul 4 7) (by decide +kernel)
  have h660 := hg 660 (.add 9 659) (by decide +kernel)
  have h659 := hg 659 (.mul 0 104) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h884 h883 h855 h854 h846 h845 h833 h832 h818 h817 h807 h806 h777 h722 h721 h708 h707 h696 h695 h684 h683 h670 h669 h660 h659 h75
  simp only [h884,h883,h855,h854,h846,h845,h833,h832,h818,h817,h807,h806,h777,h722,h721,h708,h707,h696,h695,h684,h683,h670,h669,h660,h659,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[10]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (10:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (10:ℕ) := by
  change v 886 = _
  have h886 := hg 886 (.add 739 885) (by decide +kernel)
  have h885 := hg 885 (.mul 75 857) (by decide +kernel)
  have h857 := hg 857 (.add 848 856) (by decide +kernel)
  have h856 := hg 856 (.mul 13 19) (by decide +kernel)
  have h848 := hg 848 (.add 835 847) (by decide +kernel)
  have h847 := hg 847 (.mul 18 109) (by decide +kernel)
  have h835 := hg 835 (.add 820 834) (by decide +kernel)
  have h834 := hg 834 (.mul 108 111) (by decide +kernel)
  have h820 := hg 820 (.add 789 819) (by decide +kernel)
  have h819 := hg 819 (.mul 14 112) (by decide +kernel)
  have h789 := hg 789 (.mul 15 17) (by decide +kernel)
  have h739 := hg 739 (.add 731 738) (by decide +kernel)
  have h738 := hg 738 (.mul 37 736) (by decide +kernel)
  have h736 := hg 736 (.mul 88 93) (by decide +kernel)
  have h731 := hg 731 (.add 724 730) (by decide +kernel)
  have h730 := hg 730 (.mul 12 93) (by decide +kernel)
  have h724 := hg 724 (.add 718 723) (by decide +kernel)
  have h723 := hg 723 (.mul 6 11) (by decide +kernel)
  have h718 := hg 718 (.add 710 717) (by decide +kernel)
  have h717 := hg 717 (.mul 37 715) (by decide +kernel)
  have h715 := hg 715 (.mul 4 92) (by decide +kernel)
  have h710 := hg 710 (.add 698 709) (by decide +kernel)
  have h709 := hg 709 (.mul 88 92) (by decide +kernel)
  have h698 := hg 698 (.add 686 697) (by decide +kernel)
  have h697 := hg 697 (.mul 10 106) (by decide +kernel)
  have h686 := hg 686 (.add 672 685) (by decide +kernel)
  have h685 := hg 685 (.mul 4 105) (by decide +kernel)
  have h672 := hg 672 (.add 8 671) (by decide +kernel)
  have h671 := hg 671 (.mul 0 7) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h886 h885 h857 h856 h848 h847 h835 h834 h820 h819 h789 h739 h738 h736 h731 h730 h724 h723 h718 h717 h715 h710 h709 h698 h697 h686 h685 h672 h671 h75
  simp only [h886,h885,h857,h856,h848,h847,h835,h834,h820,h819,h789,h739,h738,h736,h731,h730,h724,h723,h718,h717,h715,h710,h709,h698,h697,h686,h685,h672,h671,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow11 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[11]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (11:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (11:ℕ) := by
  change v 888 = _
  have h888 := hg 888 (.add 749 887) (by decide +kernel)
  have h887 := hg 887 (.mul 75 859) (by decide +kernel)
  have h859 := hg 859 (.add 850 858) (by decide +kernel)
  have h858 := hg 858 (.mul 13 110) (by decide +kernel)
  have h850 := hg 850 (.add 839 849) (by decide +kernel)
  have h849 := hg 849 (.mul 109 111) (by decide +kernel)
  have h839 := hg 839 (.add 808 838) (by decide +kernel)
  have h838 := hg 838 (.mul 108 112) (by decide +kernel)
  have h808 := hg 808 (.mul 17 107) (by decide +kernel)
  have h749 := hg 749 (.add 735 748) (by decide +kernel)
  have h748 := hg 748 (.mul 12 94) (by decide +kernel)
  have h735 := hg 735 (.add 725 734) (by decide +kernel)
  have h734 := hg 734 (.mul 11 93) (by decide +kernel)
  have h725 := hg 725 (.add 101 714) (by decide +kernel)
  have h714 := hg 714 (.add 700 713) (by decide +kernel)
  have h713 := hg 713 (.mul 10 92) (by decide +kernel)
  have h700 := hg 700 (.add 690 699) (by decide +kernel)
  have h699 := hg 699 (.mul 4 106) (by decide +kernel)
  have h690 := hg 690 (.add 104 689) (by decide +kernel)
  have h689 := hg 689 (.mul 0 105) (by decide +kernel)
  have h101 := hg 101 (.mul 6 88) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h888 h887 h859 h858 h850 h849 h839 h838 h808 h749 h748 h735 h734 h725 h714 h713 h700 h699 h690 h689 h101 h75
  simp only [h888,h887,h859,h858,h850,h849,h839,h838,h808,h749,h748,h735,h734,h725,h714,h713,h700,h699,h690,h689,h101,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[12]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (12:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (12:ℕ) := by
  change v 890 = _
  have h890 := hg 890 (.add 751 889) (by decide +kernel)
  have h889 := hg 889 (.mul 75 861) (by decide +kernel)
  have h861 := hg 861 (.add 852 860) (by decide +kernel)
  have h860 := hg 860 (.mul 13 18) (by decide +kernel)
  have h852 := hg 852 (.add 821 851) (by decide +kernel)
  have h851 := hg 851 (.mul 109 112) (by decide +kernel)
  have h821 := hg 821 (.mul 14 17) (by decide +kernel)
  have h751 := hg 751 (.add 745 750) (by decide +kernel)
  have h750 := hg 750 (.mul 11 94) (by decide +kernel)
  have h745 := hg 745 (.add 737 744) (by decide +kernel)
  have h744 := hg 744 (.mul 37 742) (by decide +kernel)
  have h742 := hg 742 (.mul 4 93) (by decide +kernel)
  have h737 := hg 737 (.add 727 736) (by decide +kernel)
  have h736 := hg 736 (.mul 88 93) (by decide +kernel)
  have h727 := hg 727 (.add 716 726) (by decide +kernel)
  have h726 := hg 726 (.mul 6 10) (by decide +kernel)
  have h716 := hg 716 (.add 702 715) (by decide +kernel)
  have h715 := hg 715 (.mul 4 92) (by decide +kernel)
  have h702 := hg 702 (.add 7 701) (by decide +kernel)
  have h701 := hg 701 (.mul 0 106) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h890 h889 h861 h860 h852 h851 h821 h751 h750 h745 h744 h742 h737 h736 h727 h726 h716 h715 h702 h701 h75
  simp only [h890,h889,h861,h860,h852,h851,h821,h751,h750,h745,h744,h742,h737,h736,h727,h726,h716,h715,h702,h701,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow13 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[13]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (13:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (13:ℕ) := by
  change v 892 = _
  have h892 := hg 892 (.add 760 891) (by decide +kernel)
  have h891 := hg 891 (.mul 75 863) (by decide +kernel)
  have h863 := hg 863 (.add 840 862) (by decide +kernel)
  have h862 := hg 862 (.mul 13 111) (by decide +kernel)
  have h840 := hg 840 (.mul 17 108) (by decide +kernel)
  have h760 := hg 760 (.add 12 753) (by decide +kernel)
  have h753 := hg 753 (.add 741 752) (by decide +kernel)
  have h752 := hg 752 (.mul 88 94) (by decide +kernel)
  have h741 := hg 741 (.add 728 740) (by decide +kernel)
  have h740 := hg 740 (.mul 10 93) (by decide +kernel)
  have h728 := hg 728 (.add 102 720) (by decide +kernel)
  have h720 := hg 720 (.add 105 719) (by decide +kernel)
  have h719 := hg 719 (.mul 0 92) (by decide +kernel)
  have h102 := hg 102 (.mul 4 6) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h892 h891 h863 h862 h840 h760 h753 h752 h741 h740 h728 h720 h719 h102 h75
  simp only [h892,h891,h863,h862,h840,h760,h753,h752,h741,h740,h728,h720,h719,h102,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow14 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[14]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (14:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (14:ℕ) := by
  change v 894 = _
  have h894 := hg 894 (.add 761 893) (by decide +kernel)
  have h893 := hg 893 (.mul 75 865) (by decide +kernel)
  have h865 := hg 865 (.add 853 864) (by decide +kernel)
  have h864 := hg 864 (.mul 13 112) (by decide +kernel)
  have h853 := hg 853 (.mul 17 109) (by decide +kernel)
  have h761 := hg 761 (.add 11 755) (by decide +kernel)
  have h755 := hg 755 (.add 743 754) (by decide +kernel)
  have h754 := hg 754 (.mul 10 94) (by decide +kernel)
  have h743 := hg 743 (.add 729 742) (by decide +kernel)
  have h742 := hg 742 (.mul 4 93) (by decide +kernel)
  have h729 := hg 729 (.add 103 106) (by decide +kernel)
  have h103 := hg 103 (.mul 0 6) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h894 h893 h865 h864 h853 h761 h755 h754 h743 h742 h729 h103 h75
  simp only [h894,h893,h865,h864,h853,h761,h755,h754,h743,h742,h729,h103,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow15 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[15]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (15:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (15:ℕ) := by
  change v 762 = _
  have h762 := hg 762 (.add 88 757) (by decide +kernel)
  have h757 := hg 757 (.add 747 756) (by decide +kernel)
  have h756 := hg 756 (.mul 4 94) (by decide +kernel)
  have h747 := hg 747 (.add 92 746) (by decide +kernel)
  have h746 := hg 746 (.mul 0 93) (by decide +kernel)
  simp only [graphOpReal] at h762 h757 h756 h747 h746
  simp only [h762,h757,h756,h747,h746]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow16 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[16]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (16:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (16:ℕ) := by
  change v 896 = _
  have h896 := hg 896 (.add 763 895) (by decide +kernel)
  have h895 := hg 895 (.mul 75 866) (by decide +kernel)
  have h866 := hg 866 (.mul 13 17) (by decide +kernel)
  have h763 := hg 763 (.add 10 759) (by decide +kernel)
  have h759 := hg 759 (.add 6 758) (by decide +kernel)
  have h758 := hg 758 (.mul 0 94) (by decide +kernel)
  have h75 := hg 75 (.const (-1) 1) (by decide +kernel)
  simp only [graphOpReal] at h896 h895 h866 h763 h759 h758 h75
  simp only [h896,h895,h866,h763,h759,h758,h75]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow17 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[17]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (17:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (17:ℕ) := by
  change v 764 = _
  have h764 := hg 764 (.add 4 93) (by decide +kernel)
  simp only [graphOpReal] at h764
  simp only [h764]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow18 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[18]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (18:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (18:ℕ) := by
  change v 765 = _
  have h765 := hg 765 (.add 0 94) (by decide +kernel)
  simp only [graphOpReal] at h765
  simp only [h765]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeBRow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[19]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (19:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (19:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitB,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeBRow20 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitB[20]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) (20:ℕ) - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) (20:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitM,sevenCubeLitR,sevenCubeLitN,sevenCubeLitK,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitB,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeBActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=21) sevenCubeLitB v =
      (fun i : Fin 21 => convCoeff 1 (v 37) (sevenLiteralVec (n:=13) sevenCubeLitM v) (sevenLiteralVec (n:=9) sevenCubeLitR v) i.val - convCoeff 1 (v 37) (sevenLiteralVec (n:=9) sevenCubeLitN v) (sevenLiteralVec (n:=9) sevenCubeLitK v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeBRow00 x v hg
  · exact sevenCubeBRow01 x v hg
  · exact sevenCubeBRow02 x v hg
  · exact sevenCubeBRow03 x v hg
  · exact sevenCubeBRow04 x v hg
  · exact sevenCubeBRow05 x v hg
  · exact sevenCubeBRow06 x v hg
  · exact sevenCubeBRow07 x v hg
  · exact sevenCubeBRow08 x v hg
  · exact sevenCubeBRow09 x v hg
  · exact sevenCubeBRow10 x v hg
  · exact sevenCubeBRow11 x v hg
  · exact sevenCubeBRow12 x v hg
  · exact sevenCubeBRow13 x v hg
  · exact sevenCubeBRow14 x v hg
  · exact sevenCubeBRow15 x v hg
  · exact sevenCubeBRow16 x v hg
  · exact sevenCubeBRow17 x v hg
  · exact sevenCubeBRow18 x v hg
  · exact sevenCubeBRow19 x v hg
  · exact sevenCubeBRow20 x v hg

#print axioms sevenCubeBActualVec
end
end ChapterSixVolume
end
