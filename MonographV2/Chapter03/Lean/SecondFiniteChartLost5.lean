import SecondFiniteChart22Checks0
import SecondFiniteChartBatch000
import SecondFiniteChartPacked012
import SecondFiniteChartPacked031
import SecondFiniteChartPacked032
import SecondFiniteChartPacked033
import SecondFinitePivotCertificate
import SecondFiniteChartResidual
import SecondFiniteBiChartScalarModel
namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def chartLost5Extra274:RP:=decodeRatChunks [(16,0x2000000060000000000000000000000000000000000000000000000400000000400000000800000000001000000180000000000000000000000000000000000000000000000400000000000000000800000400003000000040000000000000000000000000000000000000000000000000010c0000000000040000000000300000005000000000000000000000000000000000000000000000000001080000000040000000000000100000002000000000000000000000000000000000000000000000000001040000000000080000000000c0000000f000000000000000000000000000000000000000000000000000100040000000040000000000100000004000000000000000000000000000000000000000000000000000100000000000040000040000c0000000e0000000000000000000000000000000000000000000000000000c00400000400000000000001000000050000000000000000000000000000000000000000000000000000c00000000400000000400003000000040000000000000000000000000000000000000000000000000000c000000000004004000000080000000f0000000000000000000000000000000000000000000000000000800400000000800000000003000000050000000000000000000000000000000000000000000000000000800000000400000400000001000000060000000000000000000000000000000000000000000000000000800000000000800000400001000000060000000000000000000000000000000000000000000000000000400000000000800400000001000000050000000000000000000000000000000000000000000000000000000000000400400400000001000000210000000000000000000000000000000000000000000000000000000000000000c0000040),
  (16,0x30000001500000000000000000000000000000000000100000000000000008000000000004004000000040000000f000000000000000000000000000000000001000000000000000040040000000080000000000300000010000000000000000000000000000000000001000000000000000040000000040000040000000100000055000000000000000000000000000000000001000000000000000040000000000080000040000100000011000000000000000000000000000000000001000000000000000000000000000080040000000100000002000000000000000000000000000000000000000000040040000000000000000040000000000100000003000000000000000000000000000000000000000000040000000080000000000040000000000100000002000000000000000000000000000000000000000000040000000040000000040000000000000100000005000000000000000000000000000000000000000000040000000000000000000080000000000400000007000000000000000000000000000000000000000000000080000000040000000040000000000100000005000000000000000000000000000000000000000000000080000000000000000040000040000300000005000000000000000000000000000000000000000000000040001040000000000040000000000300000008000000000000000000000000000000000000000000000040000080040000000040000000000400000007000000000000000000000000000000000000000000000040000040040000040000000000000100000005000000000000000000000000000000000000000000000040000040000000040000000040000300000005000000000000000000000000000000000000000000000040000040000000000040040000),
  (16,0x10000009000000000000000000000000000000000000200000000000000000000000000008000004000010000000600000000000000000000000000000000000100000004000000004000000000004000000000010000000500000000000000000000000000000000000100000004000000000000000004000000000000030000000500000000000000000000000000000000000100000000004000100000000000004000000000030000000b00000000000000000000000000000000000100000000004000004004000000004000000000010000001000000000000000000000000000000000000100000000004000004000000000004000004000020000000600000000000000000000000000000000000100000000004000000004000004000000000000010000000800000000000000000000000000000000000100000000004000000000000004000000004000030000000800000000000000000000000000000000000100000000004000000000000000004004000000030000000900000000000000000000000000000000000100000000000000108000000000004000000000030000000400000000000000000000000000000000000100000000000000104000000004000000000000010000000400000000000000000000000000000000000100000000000000100000000000008000000000060000000e0000000000000000000000000000000000010000000000000000c00400000000400000000001000000290000000000000000000000000000000000010000000000000000c0000000000040000040000c0000000f000000000000000000000000000000000001000000000000000080040000040000000000000100000024000000000000000000000000000000000001000000000000000080000000040000000040),
  (16,0x10000000500000000000000000000000000000100000000000000000000000000000000000000004000010000009000000000000000000000000000000000000400000000000000000000000000004000004000010000000400000000000000000000000000000000000300000000000000100000000000004000000000040000000f0000000000000000000000000000000000030000000000000000400400000000400000000001000000e500000000000000000000000000000000000300000000000000004000000000004000004000010000006000000000000000000000000000000000000300000000000000000000000004000000004000010000000900000000000000000000000000000000000300000000000000000000000000004004000000010000000700000000000000000000000000000000000200000004000000000000000000004000000000040000001200000000000000000000000000000000000200000000004000000004000000004000000000010000002500000000000000000000000000000000000200000000004000000000000000004000004000030000000800000000000000000000000000000000000200000000000000100000000004000000000000010000009000000000000000000000000000000000000200000000000000008000000000004000004000060000000f00000000000000000000000000000000000200000000000000004004000004000000000000010000006900000000000000000000000000000000000200000000000000004000000004000000004000010000000c000000000000000000000000000000000002000000000000000040000000000040040000000300000011000000000000000000000000000000000002000000000000000000000000040000040000),
  (5,0x30000000200000000000000000000000100000000000000000000000000100000000000000000000000180000000f000000000000000000000001000000000000000000000000000040040000000000000000000100000002000000000000000000000001000000000000000000000000000040000000000000000040000300000002000000000000000000000001000000000000000000000000000000000000000000040000000400000002000000000000000000000000000001000000000000000000000000040000000000000000)]
private theorem chartLost5LiteralEq0:chart22Val12=chartPacked031Value12:=by decide +kernel
private theorem chartLost5LiteralEq1:chart22Val13=chartPacked031Value13:=by decide +kernel
private theorem chartLost5LiteralEq2:chartBatch000Value13=chartPacked031Value13:=by decide +kernel
private theorem chartLost5LiteralEq3:chartBatch000Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost5LiteralEq4:chartPacked032Value13=chartPacked031Value13:=by decide +kernel
private theorem chartLost5LiteralEq5:chartPacked032Value210=chartPacked031Value210:=by decide +kernel
private theorem chartLost5LiteralEq6:chartPacked032Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost5LiteralEq7:chartPacked032Value211=chartPacked031Value211:=by decide +kernel
private theorem chartLost5LiteralEq8:chartPacked032Value213=chartPacked031Value213:=by decide +kernel
private theorem chartLost5LiteralEq9:chartPacked012Value5=chartBatch000Value5:=by decide +kernel
private theorem chartLost5LiteralEq10:chartPacked012Value106=chartPacked032Value106:=by decide +kernel
private theorem chartLost5LiteralEq11:chartPacked012Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost5LiteralEq12:chartPacked032Value214=chartPacked031Value214:=by decide +kernel
private theorem chartLost5LiteralEq13:chartPacked032Value216=chartPacked031Value216:=by decide +kernel
private theorem chartLost5LiteralEq14:chartPacked012Value8=chartBatch000Value8:=by decide +kernel
private theorem chartLost5LiteralEq15:chartPacked032Value5=chartBatch000Value5:=by decide +kernel
private theorem chartLost5LiteralEq16:chartPacked032Value8=chartBatch000Value8:=by decide +kernel
private theorem chartLost5LiteralEq17:chartPacked033Value253=chartPacked032Value253:=by decide +kernel
private theorem chartLost5LiteralEq18:chartPacked033Value257=chartPacked032Value257:=by decide +kernel
private theorem chartLost5LiteralEq19:chartPacked033Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost5LiteralEq20:chartPacked033Value255=chartPacked032Value255:=by decide +kernel
private theorem chartLost5LiteralEq21:chartPacked033Value251=chartPacked032Value251:=by decide +kernel
private theorem chartLost5LiteralEq22:chartPacked033Value259=chartPacked032Value259:=by decide +kernel
private theorem chartLost5LiteralEq23:chartPacked033Value93=chartPacked032Value93:=by decide +kernel
private theorem chartLost5LiteralEq24:chartPacked033Value244=chartPacked032Value244:=by decide +kernel
private theorem chartLost5LiteralEq25:chartPacked033Value250=chartPacked032Value250:=by decide +kernel
private theorem chartLost5Edge202_210_13_14 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value202=evalR 41 x chartPacked031Value210:=by
  let e:=chartPacked031Edges.get ⟨11,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value202-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value14 at H
  have hH:evalR 41 x chartPacked031Value202-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value14:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge203_12_13_16 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value203=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked031Edges.get ⟨12,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value203-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value16 at H
  have hH:evalR 41 x chartPacked031Value203-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value16:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge204_12_13_18 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chart22Val204=evalR 41 x chartPacked031Value12:=by
  have H:=chart22Edge4_sound x
  change evalR 41 x chart22Val204-evalR 41 x chart22Val12=evalR 41 x chart22Val13*evalR 41 x chart22Val18 at H
  have hH:evalR 41 x chart22Val204-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value13*evalR 41 x chart22Val18:=by simpa only [chartLost5LiteralEq0, chartLost5LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge205_211_13_212 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value205=evalR 41 x chartPacked031Value211:=by
  let e:=chartPacked031Edges.get ⟨13,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value205-evalR 41 x chartPacked031Value211=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value212 at H
  have hH:evalR 41 x chartPacked031Value205-evalR 41 x chartPacked031Value211=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value212:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge206_213_13_22 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value206=evalR 41 x chartPacked031Value213:=by
  let e:=chartPacked031Edges.get ⟨14,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value206-evalR 41 x chartPacked031Value213=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value22 at H
  have hH:evalR 41 x chartPacked031Value206-evalR 41 x chartPacked031Value213=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value22:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge5_5_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartBatch000Value5=evalR 41 x chartBatch000Value5:=by
  let e:=chartBatch000Edges.get ⟨5,by decide⟩
  have H:=chartBatch000_sound e (List.get_mem _ _) x
  change evalR 41 x chartBatch000Value5-evalR 41 x chartBatch000Value5=evalR 41 x chartBatch000Value13*evalR 41 x chartBatch000Value12 at H
  have hH:evalR 41 x chartBatch000Value5-evalR 41 x chartBatch000Value5=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq2, chartLost5LiteralEq3] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge207_214_13_215 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value207=evalR 41 x chartPacked031Value214:=by
  let e:=chartPacked031Edges.get ⟨15,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value207-evalR 41 x chartPacked031Value214=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value215 at H
  have hH:evalR 41 x chartPacked031Value207-evalR 41 x chartPacked031Value214=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value215:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge208_216_13_26 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value208=evalR 41 x chartPacked031Value216:=by
  let e:=chartPacked031Edges.get ⟨16,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value208-evalR 41 x chartPacked031Value216=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value26 at H
  have hH:evalR 41 x chartPacked031Value208-evalR 41 x chartPacked031Value216=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value26:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge8_8_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartBatch000Value8=evalR 41 x chartBatch000Value8:=by
  let e:=chartBatch000Edges.get ⟨8,by decide⟩
  have H:=chartBatch000_sound e (List.get_mem _ _) x
  change evalR 41 x chartBatch000Value8-evalR 41 x chartBatch000Value8=evalR 41 x chartBatch000Value13*evalR 41 x chartBatch000Value12 at H
  have hH:evalR 41 x chartBatch000Value8-evalR 41 x chartBatch000Value8=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq2, chartLost5LiteralEq3] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge209_217_13_218 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked032Value209=evalR 41 x chartPacked032Value217:=by
  let e:=chartPacked032Edges.get ⟨0,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value209-evalR 41 x chartPacked032Value217=evalR 41 x chartPacked032Value13*evalR 41 x chartPacked032Value218 at H
  have hH:evalR 41 x chartPacked032Value209-evalR 41 x chartPacked032Value217=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked032Value218:=by simpa only [chartLost5LiteralEq4] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge210_12_106_107 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨1,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value210-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value107 at H
  have hH:evalR 41 x chartPacked031Value210-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value107:=by simpa only [chartLost5LiteralEq5, chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_106_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨2,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value12-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge211_219_106_109 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartPacked031Value211=evalR 41 x chartPacked032Value219:=by
  let e:=chartPacked032Edges.get ⟨3,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value211-evalR 41 x chartPacked032Value219=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value109 at H
  have hH:evalR 41 x chartPacked031Value211-evalR 41 x chartPacked032Value219=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value109:=by simpa only [chartLost5LiteralEq7] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge213_220_106_111 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartPacked031Value213=evalR 41 x chartPacked032Value220:=by
  let e:=chartPacked032Edges.get ⟨4,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value213-evalR 41 x chartPacked032Value220=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value111 at H
  have hH:evalR 41 x chartPacked031Value213-evalR 41 x chartPacked032Value220=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value111:=by simpa only [chartLost5LiteralEq8] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge5_5_106_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartBatch000Value5=evalR 41 x chartBatch000Value5:=by
  let e:=chartPacked012Edges.get ⟨24,by decide⟩
  have H:=chartPacked012_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked012Value5-evalR 41 x chartPacked012Value5=evalR 41 x chartPacked012Value106*evalR 41 x chartPacked012Value12 at H
  have hH:evalR 41 x chartBatch000Value5-evalR 41 x chartBatch000Value5=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq9, chartLost5LiteralEq10, chartLost5LiteralEq11] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge214_221_106_113 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartPacked031Value214=evalR 41 x chartPacked032Value221:=by
  let e:=chartPacked032Edges.get ⟨5,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value214-evalR 41 x chartPacked032Value221=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value113 at H
  have hH:evalR 41 x chartPacked031Value214-evalR 41 x chartPacked032Value221=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value113:=by simpa only [chartLost5LiteralEq12] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge216_222_106_115 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartPacked031Value216=evalR 41 x chartPacked032Value222:=by
  let e:=chartPacked032Edges.get ⟨6,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value216-evalR 41 x chartPacked032Value222=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value115 at H
  have hH:evalR 41 x chartPacked031Value216-evalR 41 x chartPacked032Value222=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value115:=by simpa only [chartLost5LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge8_8_106_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartBatch000Value8=evalR 41 x chartBatch000Value8:=by
  let e:=chartPacked012Edges.get ⟨27,by decide⟩
  have H:=chartPacked012_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked012Value8-evalR 41 x chartPacked012Value8=evalR 41 x chartPacked012Value106*evalR 41 x chartPacked012Value12 at H
  have hH:evalR 41 x chartBatch000Value8-evalR 41 x chartBatch000Value8=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq14, chartLost5LiteralEq10, chartLost5LiteralEq11] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge217_223_106_117 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):evalR 41 x chartPacked032Value217=evalR 41 x chartPacked032Value223:=by
  let e:=chartPacked032Edges.get ⟨7,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value217-evalR 41 x chartPacked032Value223=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value117 at H
  have hH:evalR 41 x chartPacked032Value217-evalR 41 x chartPacked032Value223=evalR 41 x chartPacked032Value106*evalR 41 x chartPacked032Value117:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_224_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨8,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value12-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge219_225_224_226 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):evalR 41 x chartPacked032Value219=evalR 41 x chartPacked032Value225:=by
  let e:=chartPacked032Edges.get ⟨9,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value219-evalR 41 x chartPacked032Value225=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value226 at H
  have hH:evalR 41 x chartPacked032Value219-evalR 41 x chartPacked032Value225=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value226:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge220_227_224_227 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):evalR 41 x chartPacked032Value220=evalR 41 x chartPacked032Value227:=by
  let e:=chartPacked032Edges.get ⟨10,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value220-evalR 41 x chartPacked032Value227=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value227 at H
  have hH:evalR 41 x chartPacked032Value220-evalR 41 x chartPacked032Value227=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value227:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge5_5_224_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):evalR 41 x chartBatch000Value5=evalR 41 x chartBatch000Value5:=by
  let e:=chartPacked032Edges.get ⟨11,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value5-evalR 41 x chartPacked032Value5=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartBatch000Value5-evalR 41 x chartBatch000Value5=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq15, chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge221_228_224_229 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):evalR 41 x chartPacked032Value221=evalR 41 x chartPacked032Value228:=by
  let e:=chartPacked032Edges.get ⟨12,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value221-evalR 41 x chartPacked032Value228=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value229 at H
  have hH:evalR 41 x chartPacked032Value221-evalR 41 x chartPacked032Value228=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value229:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge222_230_224_230 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):evalR 41 x chartPacked032Value222=evalR 41 x chartPacked032Value230:=by
  let e:=chartPacked032Edges.get ⟨13,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value222-evalR 41 x chartPacked032Value230=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value230 at H
  have hH:evalR 41 x chartPacked032Value222-evalR 41 x chartPacked032Value230=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value230:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge8_8_224_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):evalR 41 x chartBatch000Value8=evalR 41 x chartBatch000Value8:=by
  let e:=chartPacked032Edges.get ⟨14,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value8-evalR 41 x chartPacked032Value8=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartBatch000Value8-evalR 41 x chartBatch000Value8=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq16, chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge223_231_224_232 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):evalR 41 x chartPacked032Value223=evalR 41 x chartPacked032Value231:=by
  let e:=chartPacked032Edges.get ⟨15,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value223-evalR 41 x chartPacked032Value231=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value232 at H
  have hH:evalR 41 x chartPacked032Value223-evalR 41 x chartPacked032Value231=evalR 41 x chartPacked032Value224*evalR 41 x chartPacked032Value232:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨16,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value12-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge225_226_233_234 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):evalR 41 x chartPacked032Value225=evalR 41 x chartPacked032Value226:=by
  let e:=chartPacked032Edges.get ⟨17,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value225-evalR 41 x chartPacked032Value226=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value234 at H
  have hH:evalR 41 x chartPacked032Value225-evalR 41 x chartPacked032Value226=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value234:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge227_227_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):evalR 41 x chartPacked032Value227=evalR 41 x chartPacked032Value227:=by
  let e:=chartPacked032Edges.get ⟨18,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value227-evalR 41 x chartPacked032Value227=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked032Value227-evalR 41 x chartPacked032Value227=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge5_5_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):evalR 41 x chartBatch000Value5=evalR 41 x chartBatch000Value5:=by
  let e:=chartPacked032Edges.get ⟨19,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value5-evalR 41 x chartPacked032Value5=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartBatch000Value5-evalR 41 x chartBatch000Value5=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq15, chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge228_229_233_235 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):evalR 41 x chartPacked032Value228=evalR 41 x chartPacked032Value229:=by
  let e:=chartPacked032Edges.get ⟨20,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value228-evalR 41 x chartPacked032Value229=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value235 at H
  have hH:evalR 41 x chartPacked032Value228-evalR 41 x chartPacked032Value229=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value235:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge230_230_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):evalR 41 x chartPacked032Value230=evalR 41 x chartPacked032Value230:=by
  let e:=chartPacked032Edges.get ⟨21,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value230-evalR 41 x chartPacked032Value230=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked032Value230-evalR 41 x chartPacked032Value230=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge8_8_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):evalR 41 x chartBatch000Value8=evalR 41 x chartBatch000Value8:=by
  let e:=chartPacked032Edges.get ⟨22,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value8-evalR 41 x chartPacked032Value8=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartBatch000Value8-evalR 41 x chartBatch000Value8=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq16, chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge231_232_233_236 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):evalR 41 x chartPacked032Value231=evalR 41 x chartPacked032Value232:=by
  let e:=chartPacked032Edges.get ⟨23,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value231-evalR 41 x chartPacked032Value232=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value236 at H
  have hH:evalR 41 x chartPacked032Value231-evalR 41 x chartPacked032Value232=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value236:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_238_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨24,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value12-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge226_226_238_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):evalR 41 x chartPacked032Value226=evalR 41 x chartPacked032Value226:=by
  let e:=chartPacked032Edges.get ⟨25,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value226-evalR 41 x chartPacked032Value226=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked032Value226-evalR 41 x chartPacked032Value226=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge227_12_238_93 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):evalR 41 x chartPacked032Value227=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨26,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value227-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value93 at H
  have hH:evalR 41 x chartPacked032Value227-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value93:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge5_239_238_240 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):evalR 41 x chartBatch000Value5=evalR 41 x chartPacked032Value239:=by
  let e:=chartPacked032Edges.get ⟨27,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value5-evalR 41 x chartPacked032Value239=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value240 at H
  have hH:evalR 41 x chartBatch000Value5-evalR 41 x chartPacked032Value239=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value240:=by simpa only [chartLost5LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge229_241_238_242 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):evalR 41 x chartPacked032Value229=evalR 41 x chartPacked032Value241:=by
  let e:=chartPacked032Edges.get ⟨28,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value229-evalR 41 x chartPacked032Value241=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value242 at H
  have hH:evalR 41 x chartPacked032Value229-evalR 41 x chartPacked032Value241=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value242:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge230_243_238_244 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):evalR 41 x chartPacked032Value230=evalR 41 x chartPacked032Value243:=by
  let e:=chartPacked032Edges.get ⟨29,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value230-evalR 41 x chartPacked032Value243=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value244 at H
  have hH:evalR 41 x chartPacked032Value230-evalR 41 x chartPacked032Value243=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value244:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge8_245_238_246 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):evalR 41 x chartBatch000Value8=evalR 41 x chartPacked032Value245:=by
  let e:=chartPacked032Edges.get ⟨30,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value8-evalR 41 x chartPacked032Value245=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value246 at H
  have hH:evalR 41 x chartBatch000Value8-evalR 41 x chartPacked032Value245=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value246:=by simpa only [chartLost5LiteralEq16] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge232_247_238_248 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):evalR 41 x chartPacked032Value232=evalR 41 x chartPacked032Value247:=by
  let e:=chartPacked032Edges.get ⟨31,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value232-evalR 41 x chartPacked032Value247=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value248 at H
  have hH:evalR 41 x chartPacked032Value232-evalR 41 x chartPacked032Value247=evalR 41 x chartPacked032Value238*evalR 41 x chartPacked032Value248:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_250_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨32,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value12-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge226_226_250_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):evalR 41 x chartPacked032Value226=evalR 41 x chartPacked032Value226:=by
  let e:=chartPacked032Edges.get ⟨33,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value226-evalR 41 x chartPacked032Value226=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked032Value226-evalR 41 x chartPacked032Value226=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge239_251_250_252 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):evalR 41 x chartPacked032Value239=evalR 41 x chartPacked032Value251:=by
  let e:=chartPacked032Edges.get ⟨34,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value239-evalR 41 x chartPacked032Value251=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value252 at H
  have hH:evalR 41 x chartPacked032Value239-evalR 41 x chartPacked032Value251=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value252:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge241_241_250_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):evalR 41 x chartPacked032Value241=evalR 41 x chartPacked032Value241:=by
  let e:=chartPacked032Edges.get ⟨35,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value241-evalR 41 x chartPacked032Value241=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked032Value241-evalR 41 x chartPacked032Value241=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge243_12_250_93 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):evalR 41 x chartPacked032Value243=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨36,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value243-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value93 at H
  have hH:evalR 41 x chartPacked032Value243-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value93:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge245_253_250_254 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):evalR 41 x chartPacked032Value245=evalR 41 x chartPacked032Value253:=by
  let e:=chartPacked032Edges.get ⟨37,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value245-evalR 41 x chartPacked032Value253=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value254 at H
  have hH:evalR 41 x chartPacked032Value245-evalR 41 x chartPacked032Value253=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value254:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge247_255_250_256 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):evalR 41 x chartPacked032Value247=evalR 41 x chartPacked032Value255:=by
  let e:=chartPacked032Edges.get ⟨38,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value247-evalR 41 x chartPacked032Value255=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value256 at H
  have hH:evalR 41 x chartPacked032Value247-evalR 41 x chartPacked032Value255=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked032Value256:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_257_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨39,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value12-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge226_12_257_258 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):evalR 41 x chartPacked032Value226=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨40,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value226-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked032Value258 at H
  have hH:evalR 41 x chartPacked032Value226-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked032Value258:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge251_251_257_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):evalR 41 x chartPacked032Value251=evalR 41 x chartPacked032Value251:=by
  let e:=chartPacked032Edges.get ⟨41,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value251-evalR 41 x chartPacked032Value251=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked032Value251-evalR 41 x chartPacked032Value251=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge241_259_257_260 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):evalR 41 x chartPacked032Value241=evalR 41 x chartPacked032Value259:=by
  let e:=chartPacked032Edges.get ⟨42,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value241-evalR 41 x chartPacked032Value259=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked032Value260 at H
  have hH:evalR 41 x chartPacked032Value241-evalR 41 x chartPacked032Value259=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked032Value260:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge253_253_257_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):evalR 41 x chartPacked032Value253=evalR 41 x chartPacked032Value253:=by
  let e:=chartPacked033Edges.get ⟨0,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value253-evalR 41 x chartPacked033Value253=evalR 41 x chartPacked033Value257*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked032Value253-evalR 41 x chartPacked032Value253=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq17, chartLost5LiteralEq18, chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge255_261_257_262 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):evalR 41 x chartPacked032Value255=evalR 41 x chartPacked033Value261:=by
  let e:=chartPacked033Edges.get ⟨1,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value255-evalR 41 x chartPacked033Value261=evalR 41 x chartPacked033Value257*evalR 41 x chartPacked033Value262 at H
  have hH:evalR 41 x chartPacked032Value255-evalR 41 x chartPacked033Value261=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked033Value262:=by simpa only [chartLost5LiteralEq20, chartLost5LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_264_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value264=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨2,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value12-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge251_265_264_180 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value264=0):evalR 41 x chartPacked032Value251=evalR 41 x chartPacked033Value265:=by
  let e:=chartPacked033Edges.get ⟨3,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value251-evalR 41 x chartPacked033Value265=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value180 at H
  have hH:evalR 41 x chartPacked032Value251-evalR 41 x chartPacked033Value265=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value180:=by simpa only [chartLost5LiteralEq21] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge259_12_264_93 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value264=0):evalR 41 x chartPacked032Value259=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨4,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value259-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value93 at H
  have hH:evalR 41 x chartPacked032Value259-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked032Value93:=by simpa only [chartLost5LiteralEq22, chartLost5LiteralEq19, chartLost5LiteralEq23] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge253_266_264_182 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value264=0):evalR 41 x chartPacked032Value253=evalR 41 x chartPacked033Value266:=by
  let e:=chartPacked033Edges.get ⟨5,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value253-evalR 41 x chartPacked033Value266=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value182 at H
  have hH:evalR 41 x chartPacked032Value253-evalR 41 x chartPacked033Value266=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value182:=by simpa only [chartLost5LiteralEq17] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge261_267_264_244 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value264=0):evalR 41 x chartPacked033Value261=evalR 41 x chartPacked033Value267:=by
  let e:=chartPacked033Edges.get ⟨6,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value261-evalR 41 x chartPacked033Value267=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value244 at H
  have hH:evalR 41 x chartPacked033Value261-evalR 41 x chartPacked033Value267=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked032Value244:=by simpa only [chartLost5LiteralEq24] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_269_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value269=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨7,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value12-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge265_270_269_49 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value269=0):evalR 41 x chartPacked033Value265=evalR 41 x chartPacked033Value270:=by
  let e:=chartPacked033Edges.get ⟨8,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value265-evalR 41 x chartPacked033Value270=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value49 at H
  have hH:evalR 41 x chartPacked033Value265-evalR 41 x chartPacked033Value270=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value49:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge266_271_269_272 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value269=0):evalR 41 x chartPacked033Value266=evalR 41 x chartPacked033Value271:=by
  let e:=chartPacked033Edges.get ⟨9,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value266-evalR 41 x chartPacked033Value271=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value272 at H
  have hH:evalR 41 x chartPacked033Value266-evalR 41 x chartPacked033Value271=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value272:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge267_12_269_93 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value269=0):evalR 41 x chartPacked033Value267=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨10,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value267-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value93 at H
  have hH:evalR 41 x chartPacked033Value267-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked032Value93:=by simpa only [chartLost5LiteralEq19, chartLost5LiteralEq23] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_270_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value270=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨11,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value12-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge270_12_270_50 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value270=0):evalR 41 x chartPacked033Value270=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨12,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value270-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked033Value50 at H
  have hH:evalR 41 x chartPacked033Value270-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked033Value50:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge271_271_270_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value270=0):evalR 41 x chartPacked033Value271=evalR 41 x chartPacked033Value271:=by
  let e:=chartPacked033Edges.get ⟨13,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value271-evalR 41 x chartPacked033Value271=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value271-evalR 41 x chartPacked033Value271=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge12_12_271_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value271=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨14,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value12-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge271_12_271_50 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value271=0):evalR 41 x chartPacked033Value271=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨15,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value271-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked033Value50 at H
  have hH:evalR 41 x chartPacked033Value271-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked033Value50:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge273_273_271_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value271=0):evalR 41 x chartPacked033Value273=evalR 41 x chartPacked033Value273:=by
  let e:=chartPacked033Edges.get ⟨16,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value273-evalR 41 x chartPacked033Value273=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value273-evalR 41 x chartPacked033Value273=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge268_268_271_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value271=0):evalR 41 x chartPacked033Value268=evalR 41 x chartPacked033Value268:=by
  let e:=chartPacked033Edges.get ⟨17,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value268-evalR 41 x chartPacked033Value268=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value268-evalR 41 x chartPacked033Value268=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge268_268_270_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value270=0):evalR 41 x chartPacked033Value268=evalR 41 x chartPacked033Value268:=by
  let e:=chartPacked033Edges.get ⟨18,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value268-evalR 41 x chartPacked033Value268=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value268-evalR 41 x chartPacked033Value268=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge263_263_271_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value271=0):evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value263:=by
  let e:=chartPacked033Edges.get ⟨19,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value263-evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value263-evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge263_263_270_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value270=0):evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value263:=by
  let e:=chartPacked033Edges.get ⟨20,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value263-evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value263-evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge263_263_269_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value269=0):evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value263:=by
  let e:=chartPacked033Edges.get ⟨21,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value263-evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value263-evalR 41 x chartPacked033Value263=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge249_249_271_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value271=0):evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value249:=by
  let e:=chartPacked033Edges.get ⟨22,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge249_249_270_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value270=0):evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value249:=by
  let e:=chartPacked033Edges.get ⟨23,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge249_249_269_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value269=0):evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value249:=by
  let e:=chartPacked033Edges.get ⟨24,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge249_249_264_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value264=0):evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value249:=by
  let e:=chartPacked033Edges.get ⟨25,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge249_249_257_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value249:=by
  let e:=chartPacked033Edges.get ⟨26,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked033Value257*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value249-evalR 41 x chartPacked033Value249=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq18, chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge237_237_271_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value271=0):evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value237:=by
  let e:=chartPacked033Edges.get ⟨27,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value271*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge237_237_270_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value270=0):evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value237:=by
  let e:=chartPacked033Edges.get ⟨28,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value270*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge237_237_269_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value269=0):evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value237:=by
  let e:=chartPacked033Edges.get ⟨29,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value269*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge237_237_264_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value264=0):evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value237:=by
  let e:=chartPacked033Edges.get ⟨30,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value264*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge237_237_257_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value237:=by
  let e:=chartPacked033Edges.get ⟨31,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value257*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked032Value257*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq18, chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost5Edge237_237_250_12 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value237:=by
  let e:=chartPacked033Edges.get ⟨32,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked033Value250*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value237-evalR 41 x chartPacked033Value237=evalR 41 x chartPacked032Value250*evalR 41 x chartPacked031Value12:=by simpa only [chartLost5LiteralEq25, chartLost5LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
def chartLost5Rows0:List RP:=[chartPacked031Value202,chartPacked031Value203,chart22Val204,chartPacked031Value205,chartPacked031Value206,chartBatch000Value5,chartPacked031Value207,chartPacked031Value208,chartBatch000Value8,chartPacked032Value209]
def chartLost5Rows1:List RP:=[chartPacked031Value210,chartPacked031Value12,chartPacked031Value12,chartPacked031Value211,chartPacked031Value213,chartBatch000Value5,chartPacked031Value214,chartPacked031Value216,chartBatch000Value8,chartPacked032Value217]
private theorem chartLost5Step0 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):chartLost5Rows0.map (evalR 41 x)=chartLost5Rows1.map (evalR 41 x):=by
  simp only [chartLost5Rows0,chartLost5Rows1,List.map_cons,List.map_nil]
  rw [chartLost5Edge202_210_13_14 x hd]
  rw [chartLost5Edge203_12_13_16 x hd]
  rw [chartLost5Edge204_12_13_18 x hd]
  rw [chartLost5Edge205_211_13_212 x hd]
  rw [chartLost5Edge206_213_13_22 x hd]
  rw [chartLost5Edge207_214_13_215 x hd]
  rw [chartLost5Edge208_216_13_26 x hd]
  rw [chartLost5Edge209_217_13_218 x hd]
def chartLost5Rows2:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked032Value219,chartPacked032Value220,chartBatch000Value5,chartPacked032Value221,chartPacked032Value222,chartBatch000Value8,chartPacked032Value223]
private theorem chartLost5Step1 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value106=0):chartLost5Rows1.map (evalR 41 x)=chartLost5Rows2.map (evalR 41 x):=by
  simp only [chartLost5Rows1,chartLost5Rows2,List.map_cons,List.map_nil]
  rw [chartLost5Edge210_12_106_107 x hd]
  rw [chartLost5Edge211_219_106_109 x hd]
  rw [chartLost5Edge213_220_106_111 x hd]
  rw [chartLost5Edge214_221_106_113 x hd]
  rw [chartLost5Edge216_222_106_115 x hd]
  rw [chartLost5Edge217_223_106_117 x hd]
def chartLost5Rows3:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked032Value225,chartPacked032Value227,chartBatch000Value5,chartPacked032Value228,chartPacked032Value230,chartBatch000Value8,chartPacked032Value231]
private theorem chartLost5Step2 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value224=0):chartLost5Rows2.map (evalR 41 x)=chartLost5Rows3.map (evalR 41 x):=by
  simp only [chartLost5Rows2,chartLost5Rows3,List.map_cons,List.map_nil]
  rw [chartLost5Edge219_225_224_226 x hd]
  rw [chartLost5Edge220_227_224_227 x hd]
  rw [chartLost5Edge221_228_224_229 x hd]
  rw [chartLost5Edge222_230_224_230 x hd]
  rw [chartLost5Edge223_231_224_232 x hd]
def chartLost5Rows4:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked032Value226,chartPacked032Value227,chartBatch000Value5,chartPacked032Value229,chartPacked032Value230,chartBatch000Value8,chartPacked032Value232]
private theorem chartLost5Step3 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value233=0):chartLost5Rows3.map (evalR 41 x)=chartLost5Rows4.map (evalR 41 x):=by
  simp only [chartLost5Rows3,chartLost5Rows4,List.map_cons,List.map_nil]
  rw [chartLost5Edge225_226_233_234 x hd]
  rw [chartLost5Edge228_229_233_235 x hd]
  rw [chartLost5Edge231_232_233_236 x hd]
def chartLost5Rows5:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked032Value226,chartPacked031Value12,chartPacked032Value239,chartPacked032Value241,chartPacked032Value243,chartPacked032Value245,chartPacked032Value247]
private theorem chartLost5Step4 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value238=0):chartLost5Rows4.map (evalR 41 x)=chartLost5Rows5.map (evalR 41 x):=by
  simp only [chartLost5Rows4,chartLost5Rows5,List.map_cons,List.map_nil]
  rw [chartLost5Edge227_12_238_93 x hd]
  rw [chartLost5Edge5_239_238_240 x hd]
  rw [chartLost5Edge229_241_238_242 x hd]
  rw [chartLost5Edge230_243_238_244 x hd]
  rw [chartLost5Edge8_245_238_246 x hd]
  rw [chartLost5Edge232_247_238_248 x hd]
def chartLost5Rows6:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked032Value226,chartPacked031Value12,chartPacked032Value251,chartPacked032Value241,chartPacked031Value12,chartPacked032Value253,chartPacked032Value255]
private theorem chartLost5Step5 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value250=0):chartLost5Rows5.map (evalR 41 x)=chartLost5Rows6.map (evalR 41 x):=by
  simp only [chartLost5Rows5,chartLost5Rows6,List.map_cons,List.map_nil]
  rw [chartLost5Edge239_251_250_252 x hd]
  rw [chartLost5Edge243_12_250_93 x hd]
  rw [chartLost5Edge245_253_250_254 x hd]
  rw [chartLost5Edge247_255_250_256 x hd]
def chartLost5Rows7:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked032Value251,chartPacked032Value259,chartPacked031Value12,chartPacked032Value253,chartPacked033Value261]
private theorem chartLost5Step6 (x:ℕ→E) (hd:evalR 41 x chartPacked032Value257=0):chartLost5Rows6.map (evalR 41 x)=chartLost5Rows7.map (evalR 41 x):=by
  simp only [chartLost5Rows6,chartLost5Rows7,List.map_cons,List.map_nil]
  rw [chartLost5Edge226_12_257_258 x hd]
  rw [chartLost5Edge241_259_257_260 x hd]
  rw [chartLost5Edge255_261_257_262 x hd]
def chartLost5Rows8:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked033Value265,chartPacked031Value12,chartPacked031Value12,chartPacked033Value266,chartPacked033Value267]
private theorem chartLost5Step7 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value264=0):chartLost5Rows7.map (evalR 41 x)=chartLost5Rows8.map (evalR 41 x):=by
  simp only [chartLost5Rows7,chartLost5Rows8,List.map_cons,List.map_nil]
  rw [chartLost5Edge251_265_264_180 x hd]
  rw [chartLost5Edge259_12_264_93 x hd]
  rw [chartLost5Edge253_266_264_182 x hd]
  rw [chartLost5Edge261_267_264_244 x hd]
def chartLost5Rows9:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked033Value270,chartPacked031Value12,chartPacked031Value12,chartPacked033Value271,chartPacked031Value12]
private theorem chartLost5Step8 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value269=0):chartLost5Rows8.map (evalR 41 x)=chartLost5Rows9.map (evalR 41 x):=by
  simp only [chartLost5Rows8,chartLost5Rows9,List.map_cons,List.map_nil]
  rw [chartLost5Edge265_270_269_49 x hd]
  rw [chartLost5Edge266_271_269_272 x hd]
  rw [chartLost5Edge267_12_269_93 x hd]
def chartLost5Rows10:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked033Value271,chartPacked031Value12]
private theorem chartLost5Step9 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value270=0):chartLost5Rows9.map (evalR 41 x)=chartLost5Rows10.map (evalR 41 x):=by
  simp only [chartLost5Rows9,chartLost5Rows10,List.map_cons,List.map_nil]
  rw [chartLost5Edge270_12_270_50 x hd]
def chartLost5Rows11:List RP:=[chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12]
private theorem chartLost5Step10 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value271=0):chartLost5Rows10.map (evalR 41 x)=chartLost5Rows11.map (evalR 41 x):=by
  simp only [chartLost5Rows10,chartLost5Rows11,List.map_cons,List.map_nil]
  rw [chartLost5Edge271_12_271_50 x hd]
theorem chartLost5_recover (x:ℕ→E) (hinit0:x 0=0) (hinit2:x 2=0) (hinit8:x 8=1) (hinit20:x 20=0)
    (hz4:evalR 41 x chartPacked031Value206=0) (hz7:evalR 41 x chartPacked031Value208=0) (hz3:evalR 41 x chartPacked031Value205=0) (hz6:evalR 41 x chartPacked031Value207=0) (hz9:evalR 41 x chartPacked032Value209=0) (hz5:evalR 41 x chartBatch000Value5=0) (hz8:evalR 41 x chartBatch000Value8=0):
    x 25=evalR 41 x chartLost5Extra274 ∧
    x 29=evalR 41 x chartPacked033Value273 ∧
    x 33=evalR 41 x chartPacked033Value268 ∧
    x 37=evalR 41 x chartPacked033Value263 ∧
    x 9=evalR 41 x chartPacked031Value12 ∧
    x 36=evalR 41 x chartPacked033Value249 ∧
    x 40=evalR 41 x chartPacked033Value237:=by
  have H0 : chartLost5Rows0.map (evalR 41 x)=chartLost5Rows0.map (evalR 41 x):=rfl
  have d0:=secondChartDivisorCheck_sound 41 0 (by decide) x chartPacked031Value12 chartPacked031Value13 (by decide +kernel)
  rw [hinit0,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d0
  have H1:=H0.trans (chartLost5Step0 x d0)
  have d1:=secondChartDivisorCheck_sound 41 2 (by decide) x chartPacked031Value12 chartPacked032Value106 (by decide +kernel)
  rw [hinit2,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d1
  have H2:=H1.trans (chartLost5Step1 x d1)
  have d2:=secondChartDivisorCheck_sound 41 8 (by decide) x chartPacked033Value50 chartPacked032Value224 (by decide +kernel)
  have hone2:evalR 41 x chartPacked033Value50=1:=by
    rw [show chartPacked033Value50=[(0,1)] from by decide +kernel]
    simp [evalR,MultiplicationBudget.BReflection.TransferBase64.evalMKey_zero]
  rw [hinit8,hone2,sub_self] at d2
  have H3:=H2.trans (chartLost5Step2 x d2)
  have d3:=secondChartDivisorCheck_sound 41 20 (by decide) x chartPacked031Value12 chartPacked032Value233 (by decide +kernel)
  rw [hinit20,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d3
  have H4:=H3.trans (chartLost5Step3 x d3)
  have hr4:=congrArg (fun a:List E=>a.getD 4 0) H4
  change evalR 41 x chartPacked031Value206=evalR 41 x chartPacked032Value227 at hr4
  have hrow4:evalR 41 x chartPacked032Value227=0:=hr4.symm.trans hz4
  obtain ⟨P40,d4⟩:=secondChartPivotCheck_sound 41 40 (by decide) x (-1/1) chartPacked032Value227 chartPacked033Value237 chartPacked032Value238 (by decide +kernel) hrow4
  have H5:=H4.trans (chartLost5Step4 x d4)
  have hr5:=congrArg (fun a:List E=>a.getD 7 0) H5
  change evalR 41 x chartPacked031Value208=evalR 41 x chartPacked032Value243 at hr5
  have hrow5:evalR 41 x chartPacked032Value243=0:=hr5.symm.trans hz7
  obtain ⟨P36,d5⟩:=secondChartPivotCheck_sound 41 36 (by decide) x (-1/1) chartPacked032Value243 chartPacked033Value249 chartPacked032Value250 (by decide +kernel) hrow5
  have H6:=H5.trans (chartLost5Step5 x d5)
  have hr6:=congrArg (fun a:List E=>a.getD 3 0) H6
  change evalR 41 x chartPacked031Value205=evalR 41 x chartPacked032Value226 at hr6
  have hrow6:evalR 41 x chartPacked032Value226=0:=hr6.symm.trans hz3
  obtain ⟨P9,d6⟩:=secondChartPivotCheck_sound 41 9 (by decide) x (2/1) chartPacked032Value226 chartPacked031Value12 chartPacked032Value257 (by decide +kernel) hrow6
  have H7:=H6.trans (chartLost5Step6 x d6)
  have hr7:=congrArg (fun a:List E=>a.getD 6 0) H7
  change evalR 41 x chartPacked031Value207=evalR 41 x chartPacked032Value259 at hr7
  have hrow7:evalR 41 x chartPacked032Value259=0:=hr7.symm.trans hz6
  obtain ⟨P37,d7⟩:=secondChartPivotCheck_sound 41 37 (by decide) x (-1/1) chartPacked032Value259 chartPacked033Value263 chartPacked033Value264 (by decide +kernel) hrow7
  have H8:=H7.trans (chartLost5Step7 x d7)
  have hr8:=congrArg (fun a:List E=>a.getD 9 0) H8
  change evalR 41 x chartPacked032Value209=evalR 41 x chartPacked033Value267 at hr8
  have hrow8:evalR 41 x chartPacked033Value267=0:=hr8.symm.trans hz9
  obtain ⟨P33,d8⟩:=secondChartPivotCheck_sound 41 33 (by decide) x (-1/1) chartPacked033Value267 chartPacked033Value268 chartPacked033Value269 (by decide +kernel) hrow8
  have H9:=H8.trans (chartLost5Step8 x d8)
  have hr9:=congrArg (fun a:List E=>a.getD 5 0) H9
  change evalR 41 x chartBatch000Value5=evalR 41 x chartPacked033Value270 at hr9
  have hrow9:evalR 41 x chartPacked033Value270=0:=hr9.symm.trans hz5
  obtain ⟨P29,d9⟩:=secondChartPivotCheck_sound 41 29 (by decide) x (1/1) chartPacked033Value270 chartPacked033Value273 chartPacked033Value270 (by decide +kernel) hrow9
  have H10:=H9.trans (chartLost5Step9 x d9)
  have hr10:=congrArg (fun a:List E=>a.getD 8 0) H10
  change evalR 41 x chartBatch000Value8=evalR 41 x chartPacked033Value271 at hr10
  have hrow10:evalR 41 x chartPacked033Value271=0:=hr10.symm.trans hz8
  obtain ⟨P25,d10⟩:=secondChartPivotCheck_sound 41 25 (by decide) x (1/1) chartPacked033Value271 chartLost5Extra274 chartPacked033Value271 (by decide +kernel) hrow10
  exact ⟨P25,P29,P33,P37,P9,P36,P40⟩
def chartLost5Survivors:Finset ℕ:={1,3,5,7,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26,27,28,30,31,32,34,35,38,39,41,42}
def chartLost5Index:Fin 30→ℕ:=![1,3,5,7,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26,27,28,30,31,32,34,35,38,39,41,42]
theorem chartLost5_rank_excluded (x:ℕ→E) (hinit0:x 0=0) (hinit2:x 2=0) (hinit8:x 8=1) (hinit20:x 20=0)
    (hz4:evalR 41 x chartPacked031Value206=0) (hz7:evalR 41 x chartPacked031Value208=0) (hz3:evalR 41 x chartPacked031Value205=0) (hz6:evalR 41 x chartPacked031Value207=0) (hz9:evalR 41 x chartPacked032Value209=0) (hz5:evalR 41 x chartBatch000Value5=0) (hz8:evalR 41 x chartBatch000Value8=0)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels x)):False:=by
  let z:Fin 30→E:=x∘chartLost5Index
  let F:=IntermediateField.adjoin ℚ (Set.range z)
  have hS (j:ℕ) (hj:j∈chartLost5Survivors):x j∈F:=by
    simp [chartLost5Survivors] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(0:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(1:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(2:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(3:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(4:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(5:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(6:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(7:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(8:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(9:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(10:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(11:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(12:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(13:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(14:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(15:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(16:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(17:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(18:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(19:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(20:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(21:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(22:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(23:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(24:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(25:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(26:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(27:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(28:Fin 30),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(29:Fin 30),rfl⟩
  obtain ⟨H25,H29,H33,H37,H9,H36,H40⟩:=chartLost5_recover x hinit0 hinit2 hinit8 hinit20 hz4 hz7 hz3 hz6 hz9 hz5 hz8
  have known25:x 25∈F:=secondExpandedSolution_mem F chartLost5Survivors x hS 41 25 chartLost5Extra274 (by decide +kernel) H25
  have known29:x 29∈F:=secondExpandedSolution_mem F chartLost5Survivors x hS 41 29 chartPacked033Value273 (by decide +kernel) H29
  have known33:x 33∈F:=secondExpandedSolution_mem F chartLost5Survivors x hS 41 33 chartPacked033Value268 (by decide +kernel) H33
  have known37:x 37∈F:=secondExpandedSolution_mem F chartLost5Survivors x hS 41 37 chartPacked033Value263 (by decide +kernel) H37
  have known9:x 9∈F:=secondExpandedSolution_mem F chartLost5Survivors x hS 41 9 chartPacked031Value12 (by decide +kernel) H9
  have known36:x 36∈F:=secondExpandedSolution_mem F chartLost5Survivors x hS 41 36 chartPacked033Value249 (by decide +kernel) H36
  have known40:x 40∈F:=secondExpandedSolution_mem F chartLost5Survivors x hS 41 40 chartPacked033Value237 (by decide +kernel) H40
  have known1:x 1∈F:=hS 1 (by decide)
  have known3:x 3∈F:=hS 3 (by decide)
  have known5:x 5∈F:=hS 5 (by decide)
  have known7:x 7∈F:=hS 7 (by decide)
  have known10:x 10∈F:=hS 10 (by decide)
  have known11:x 11∈F:=hS 11 (by decide)
  have known12:x 12∈F:=hS 12 (by decide)
  have known13:x 13∈F:=hS 13 (by decide)
  have known14:x 14∈F:=hS 14 (by decide)
  have known15:x 15∈F:=hS 15 (by decide)
  have known16:x 16∈F:=hS 16 (by decide)
  have known17:x 17∈F:=hS 17 (by decide)
  have known18:x 18∈F:=hS 18 (by decide)
  have known19:x 19∈F:=hS 19 (by decide)
  have known21:x 21∈F:=hS 21 (by decide)
  have known22:x 22∈F:=hS 22 (by decide)
  have known23:x 23∈F:=hS 23 (by decide)
  have known24:x 24∈F:=hS 24 (by decide)
  have known26:x 26∈F:=hS 26 (by decide)
  have known27:x 27∈F:=hS 27 (by decide)
  have known28:x 28∈F:=hS 28 (by decide)
  have known30:x 30∈F:=hS 30 (by decide)
  have known31:x 31∈F:=hS 31 (by decide)
  have known32:x 32∈F:=hS 32 (by decide)
  have known34:x 34∈F:=hS 34 (by decide)
  have known35:x 35∈F:=hS 35 (by decide)
  have known38:x 38∈F:=hS 38 (by decide)
  have known39:x 39∈F:=hS 39 (by decide)
  have known41:x 41∈F:=hS 41 (by decide)
  have known42:x 42∈F:=hS 42 (by decide)
  apply secondChart_rank_contradiction (biScalarLabels x) z hAI _ (by decide)
  intro j
  change biScalarLabels x j∈F
  fin_cases j
  · simpa [biScalarLabels] using known41
  · simpa [biScalarLabels] using known21
  · simpa [biScalarLabels] using known22
  · simpa [biScalarLabels] using known23
  · simpa [biScalarLabels] using known42
  · simpa [biScalarLabels] using known25
  · simpa [biScalarLabels] using known26
  · simpa [biScalarLabels] using known27
  · simpa [biScalarLabels] using known28
  · simpa [biScalarLabels] using known29
  · simpa [biScalarLabels] using known30
  · simpa [biScalarLabels] using known31
  · simpa [biScalarLabels] using known32
  · simpa [biScalarLabels] using known33
  · simpa [biScalarLabels] using known34
  · simpa [biScalarLabels] using known35
  · simpa [biScalarLabels] using known36
  · simpa [biScalarLabels] using known37
  · simpa [biScalarLabels] using known38
  · simpa [biScalarLabels] using known39
  · simpa [biScalarLabels] using known40
  · simpa [biScalarLabels] using known19
  · simpa [biScalarLabels] using known18
  · simpa [biScalarLabels] using known16
  · simpa [biScalarLabels] using known17
  · simpa [biScalarLabels] using known14
  · simpa [biScalarLabels] using known15
  · have h:=F.add_mem (F.mul_mem (F.algebraMap_mem (7/8)) (F.mul_mem known10 known11)) known12
    simpa [biScalarLabels,mul_assoc,add_comm,add_left_comm,add_assoc] using h
  · simpa [biScalarLabels] using known13
  · simpa [biScalarLabels] using known11
  · simpa [biScalarLabels] using known10
#print axioms chartLost5_recover
#print axioms chartLost5_rank_excluded
end
end MultiplicationBudget.BReflection.QuarterRank
