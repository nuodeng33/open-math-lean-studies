import SecondFiniteChart22Checks0
import SecondFiniteChart22Checks1
import SecondFiniteChartBatch000
import SecondFiniteChartPacked000
import SecondFiniteChartPacked031
import SecondFiniteChartPacked032
import SecondFiniteChartPacked033
import SecondFiniteChartPacked034
import SecondFiniteChartPacked035
import SecondFinitePivotCertificate
import SecondFiniteChartResidualDigits
import SecondFiniteBiChartScalarModel
namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def chartLost6Extra326:RP:=decodeRatChunks [(16,0x3000000040000000000000000000000000000000000000000000000000000c000000000004004000000040000000f00000000000000000000000000000000000000000000000000008004000104000000000000040000000f00000000000000000000000000000000000000000000000000008004000000008000000000010000000500000000000000000000000000000000000000000000000000008000004000004000000000030000000500000000000000000000000000000000000000000000000000008000000004000004000000040000002a00000000000000000000000000000000000000000000000000004004000204000000000000040000000e00000000000000000000000000000000000000000000000000004004000004004000000000010000000c00000000000000000000000000000000000000000000000000004000004100004000000000010000000500000000000000000000000000000000000000000000000000004000004004000000000000010000000400000000000000000000000000000000000000000000000000004000000104000004000000010000000800000000000000000000000000000000000000000000000000004000000000008004000000010000002500000000000000000000000000000000000000000000000000000000004200004000000000010000001800000000000000000000000000000000000000000000000000000000004104000000000000010000000d00000000000000000000000000000000000000000000000000000000004000008000000000010000000d000000000000000000000000000000000000000000000000000000000002040000040000000100000009000000000000000000000000000000000000000000000000000000000000040040040000),
  (16,0x300000004000000000000000000000000000000000000000000000040001000000000040000000000000c0000002e000000000000000000000000000000000000000000000040000080040000000040000000000c0000000f0000000000000000000000000000000000000000000000400000400400000400000000000003000000090000000000000000000000000000000000000000000000400000400000000000400400000004000000130000000000000000000000000000000000000000000000400000000400010400000000000002000000060000000000000000000000000000000000000000000000400000000400000000800000000001000000040000000000000000000000000000000000000000000000400000000000400000400000000003000000040000000000000000000000000000000000000000000000400000000000000400000400000003000000040000000000000000000000000000000000000000000000000010c000000000004000000000030000000500000000000000000000000000000000000000000000000000108000000004000000000000010000000400000000000000000000000000000000000000000000000000104000000104000000000000010000000400000000000000000000000000000000000000000000000000104000000000008000000000010000000d000000000000000000000000000000000000000000000000001000000002040000000000000100000005000000000000000000000000000000000000000000000000001000000000040040000000000c0000000f000000000000000000000000000000000000000000000000000100040000000040000000000c0000000e0000000000000000000000000000000000000000000000000000c0040000040000000000),
  (16,0x40000000f00000000000000000000000000000000000100000000000000008004000004000000000000030000001100000000000000000000000000000000000100000000000000008000000000004004000000040000004600000000000000000000000000000000000100000000000000004004000104000000000000040000000e00000000000000000000000000000000000100000000000000004004000000008000000000010000000c000000000000000000000000000000000001000000000000000040000040000040000000000100000004000000000000000000000000000000000001000000000000000040000000040000040000000100000019000000000000000000000000000000000001000000000000000000000041000040000000000100000008000000000000000000000000000000000001000000000000000000000040040000000000000100000009000000000000000000000000000000000001000000000000000000000001040000040000000100000019000000000000000000000000000000000001000000000000000000000000000080040000000100000002000000000000000000000000000000000000000000040040000000000000000040000000000100000003000000000000000000000000000000000000000000040000000080000000000040000000000100000006000000000000000000000000000000000000000000040000000000000001040000000000000100000005000000000000000000000000000000000000000000040000000000000000000080000000000400000007000000000000000000000000000000000000000000000080000000040000000040000000000300000009000000000000000000000000000000000000000000000040001040000000000040000000),
  (16,0x10000000400000000000000000000000000000000000100000000004000104000000100000000000000010000000d00000000000000000000000000000000000100000000004000100000000200000000000000030000000400000000000000000000000000000000000100000000004000100000000000004000000000040000000f00000000000000000000000000000000000100000000004000008004000100000000000000040000002a00000000000000000000000000000000000100000000004000004004000200000000000000060000002300000000000000000000000000000000000100000000004000004004000000004000000000010000000500000000000000000000000000000000000100000000004000004000004000000000000000010000000400000000000000000000000000000000000100000000004000004000000100000004000000010000000c00000000000000000000000000000000000100000000004000000000004100000000000000010000000d000000000000000000000000000000000001000000000040000000000002000000040000000300000010000000000000000000000000000000000001000000000040000000000000000040040000000300000005000000000000000000000000000000000001000000000000001080000000000040000000000100000004000000000000000000000000000000000001000000000000001040000000040000000000000100000015000000000000000000000000000000000001000000000000001000000001040000000000000100000005000000000000000000000000000000000001000000000000001000000000000080000000000c0000000e0000000000000000000000000000000000010000000000000000c0040000000040000000),
  (16,0x80000002a0000000000000000000000000000000000020000000000000000c004000100000000000000080000007f00000000000000000000000000000000000200000000000000008004000200000000000000040000000e00000000000000000000000000000000000200000000000000008004000000004000000000010000000600000000000000000000000000000000000200000000000000008000004000000000000000010000000700000000000000000000000000000000000200000000000000008000000100000004000000040000000e00000000000000000000000000000000000200000000000000004004000004000000000000010000001300000000000000000000000000000000000200000000000000004000004100000000000000010000001200000000000000000000000000000000000200000000000000004000000200000004000000010000000800000000000000000000000000000000000200000000000000004000000000004004000000010000000d000000000000000000000000000000000002000000000000000000000040000040000000000100000005000000000000000000000000000000000002000000000000000000000000040000040000000100000003000000000000000000000000000000000001000000040040000040000000000000000000000100000006000000000000000000000000000000000001000000040040000000000001000000000000000100000006000000000000000000000000000000000001000000040000000040000000000040000000000400000006000000000000000000000000000000000001000000000080000040040000000000000000000400000013000000000000000000000000000000000001000000000080000000040001000000000000),
  (16,0x10000000400000000000000000000000000000000000200000004004000000000000000000000000000020000000600000000000000000000000000000000000200000004000000008000000000000000000000020000001300000000000000000000000000000000000200000004000000004000000100000000000000010000000700000000000000000000000000000000000200000004000000000000000000004000000000020000000700000000000000000000000000000000000200000000008000000004000000000000000000010000000400000000000000000000000000000000000200000000004000104000000000000000000000010000001500000000000000000000000000000000000200000000004000100000000100000000000000080000002f0000000000000000000000000000000000020000000000400000800400000000000000000008000000c2000000000000000000000000000000000002000000000040000040040001000000000000000400000012000000000000000000000000000000000002000000000040000000040000000040000000000100000008000000000000000000000000000000000002000000000040000000000040000000000000000100000009000000000000000000000000000000000002000000000040000000000001000000040000000100000007000000000000000000000000000000000002000000000000001080000001000000000000000100000012000000000000000000000000000000000002000000000000001040000002000000000000000100000005000000000000000000000000000000000002000000000000001040000000000040000000000100000005000000000000000000000000000000000002000000000000001000000000040000000000),
  (16,0x10000000900000000000000000000000000000000000300000000004000100000000000000000000000040000003a00000000000000000000000000000000000300000000004000004004000000000000000000020000001300000000000000000000000000000000000300000000004000000004000100000000000000010000000700000000000000000000000000000000000300000000000000108000000000000000000000010000002600000000000000000000000000000000000300000000000000104000000100000000000000010000001900000000000000000000000000000000000300000000000000100000000200000000000000030000001400000000000000000000000000000000000300000000000000100000000000004000000000080000002a0000000000000000000000000000000000030000000000000000c004000000000000000000080000010b00000000000000000000000000000000000300000000000000008004000100000000000000020000002a000000000000000000000000000000000003000000000000000040040002000000000000000c00000047000000000000000000000000000000000003000000000000000040040000000040000000000100000015000000000000000000000000000000000003000000000000000040000040000000000000000100000014000000000000000000000000000000000003000000000000000040000001000000040000000100000018000000000000000000000000000000000003000000000000000000000041000000000000000100000019000000000000000000000000000000000003000000000000000000000002000000040000000300000011000000000000000000000000000000000003000000000000000000000000000040040000),
  (16,0x10000000700000000000100000000000000000000000000000000000000000000004100000000000000010000000600000000000100000000000000000000000000000000000000000000000200000004000000030000000400000000000100000000000000000000000000000000000000000000000000004004000000040000000200000000000000000000000000000100000000000000000000000004000000000000000000010000001100000000000000000000000000000000000500000000000000100000000000000000000000010000000e00000000000000000000000000000000000500000000000000004004000000000000000000010000000800000000000000000000000000000000000400000004000000000000000000000000000000010000000700000000000000000000000000000000000400000000004000000004000000000000000000010000001400000000000000000000000000000000000400000000000000104000000000000000000000010000002900000000000000000000000000000000000400000000000000100000000100000000000000040000004700000000000000000000000000000000000400000000000000008004000000000000000000020000004600000000000000000000000000000000000400000000000000004004000100000000000000010000001000000000000000000000000000000000000400000000000000000000004000000000000000010000001100000000000000000000000000000000000400000000000000000000000100000004000000010000000b00000000000000000000000000000000000300000004000000004000000000000000000000010000000c000000000000000000000000000000000003000000040000000000000001000000000000),
  (16,0x80000000e00000000000100000000000000000000000100000000000000008004000000000000000000080000004700000000000100000000000000000000000100000000000000004004000100000000000000010000000500000000000100000000000000000000000100000000000000000000004000000000000000010000000400000000000100000000000000000000000100000000000000000000000100000004000000020000000200000000000100000000000000000000000000000004000000004000000000000000000000020000000700000000000100000000000000000000000000000004000000000000000100000000000000080000000700000000000100000000000000000000000000000000004000004004000000000000000000080000001200000000000100000000000000000000000000000000004000000004000100000000000000010000000300000000000100000000000000000000000000000000000000104000000100000000000000010000000600000000000100000000000000000000000000000000000000100000000200000000000000030000000400000000000100000000000000000000000000000000000000100000000000004000000000080000000e00000000000100000000000000000000000000000000000000008004000100000000000000080000002b000000000001000000000000000000000000000000000000000040040002000000000000000c0000000f000000000001000000000000000000000000000000000000000040040000000040000000000100000002000000000001000000000000000000000000000000000000000040000040000000000000000100000003000000000001000000000000000000000000000000000000000040000001000000040000),
  (6,0x10000000400000000000100000000000000000000000200000000000000100000000000000000000000040000000f00000000000100000000000000000000000200000000000000004004000000000000000000010000000300000000000100000000000000000000000100000004000000000000000000000000000000040000000600000000000100000000000000000000000100000000004000000004000000000000000000010000000300000000000100000000000000000000000100000000000000104000000000000000000000010000000a000000000001000000000000000000000001000000000000001000000001000000000000)]
private theorem chartLost6LiteralEq0:chart22Val12=chartPacked031Value12:=by decide +kernel
private theorem chartLost6LiteralEq1:chart22Val13=chartPacked031Value13:=by decide +kernel
private theorem chartLost6LiteralEq2:chartBatch000Value13=chartPacked031Value13:=by decide +kernel
private theorem chartLost6LiteralEq3:chartBatch000Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost6LiteralEq4:chartPacked032Value13=chartPacked031Value13:=by decide +kernel
private theorem chartLost6LiteralEq5:chartPacked033Value210=chartPacked031Value210:=by decide +kernel
private theorem chartLost6LiteralEq6:chartPacked033Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost6LiteralEq7:chartPacked033Value211=chartPacked031Value211:=by decide +kernel
private theorem chartLost6LiteralEq8:chartPacked033Value213=chartPacked031Value213:=by decide +kernel
private theorem chartLost6LiteralEq9:chartPacked000Value5=chartBatch000Value5:=by decide +kernel
private theorem chartLost6LiteralEq10:chartPacked000Value32=chartPacked033Value32:=by decide +kernel
private theorem chartLost6LiteralEq11:chartPacked000Value22=chartPacked031Value22:=by decide +kernel
private theorem chartLost6LiteralEq12:chartPacked033Value214=chartPacked031Value214:=by decide +kernel
private theorem chartLost6LiteralEq13:chartPacked033Value216=chartPacked031Value216:=by decide +kernel
private theorem chartLost6LiteralEq14:chartPacked000Value8=chartBatch000Value8:=by decide +kernel
private theorem chartLost6LiteralEq15:chartPacked000Value26=chartPacked031Value26:=by decide +kernel
private theorem chartLost6LiteralEq16:chartPacked033Value217=chartPacked032Value217:=by decide +kernel
private theorem chartLost6LiteralEq17:chart22Val210=chartPacked031Value210:=by decide +kernel
private theorem chartLost6LiteralEq18:chartPacked033Value281=chart22Val281:=by decide +kernel
private theorem chartLost6LiteralEq19:chartPacked033Value38=chartPacked000Value38:=by decide +kernel
private theorem chartLost6LiteralEq20:chartPacked033Value41=chartPacked000Value41:=by decide +kernel
private theorem chartLost6LiteralEq21:chartPacked033Value107=chart22Val107:=by decide +kernel
private theorem chartLost6LiteralEq22:chartPacked032Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost6LiteralEq23:chartPacked032Value233=chartPacked033Value233:=by decide +kernel
private theorem chartLost6LiteralEq24:chartPacked034Value288=chartPacked033Value288:=by decide +kernel
private theorem chartLost6LiteralEq25:chartPacked034Value233=chartPacked033Value233:=by decide +kernel
private theorem chartLost6LiteralEq26:chartPacked034Value107=chart22Val107:=by decide +kernel
private theorem chartLost6LiteralEq27:chartPacked034Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost6LiteralEq28:chartPacked034Value290=chartPacked033Value290:=by decide +kernel
private theorem chartLost6LiteralEq29:chartPacked034Value284=chartPacked033Value284:=by decide +kernel
private theorem chartLost6LiteralEq30:chartPacked034Value38=chartPacked000Value38:=by decide +kernel
private theorem chartLost6LiteralEq31:chartPacked034Value291=chartPacked033Value291:=by decide +kernel
private theorem chartLost6LiteralEq32:chartPacked034Value287=chartPacked033Value287:=by decide +kernel
private theorem chartLost6LiteralEq33:chartPacked034Value41=chartPacked000Value41:=by decide +kernel
private theorem chartLost6LiteralEq34:chartPacked035Value322=chartPacked034Value322:=by decide +kernel
private theorem chartLost6LiteralEq35:chartPacked035Value321=chartPacked034Value321:=by decide +kernel
private theorem chartLost6LiteralEq36:chartPacked035Value12=chartPacked031Value12:=by decide +kernel
private theorem chartLost6LiteralEq37:chartPacked035Value323=chartPacked034Value323:=by decide +kernel
private theorem chartLost6LiteralEq38:chartPacked035Value107=chart22Val107:=by decide +kernel
private theorem chartLost6LiteralEq39:chartPacked035Value50=chartPacked034Value50:=by decide +kernel
private theorem chartLost6LiteralEq40:chartPacked035Value320=chartPacked034Value320:=by decide +kernel
private theorem chartLost6LiteralEq41:chartPacked035Value313=chartPacked034Value313:=by decide +kernel
private theorem chartLost6LiteralEq42:chartPacked035Value307=chartPacked034Value307:=by decide +kernel
private theorem chartLost6Edge202_210_13_14 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value202=evalR 41 x chartPacked031Value210:=by
  let e:=chartPacked031Edges.get ⟨11,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value202-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value14 at H
  have hH:evalR 41 x chartPacked031Value202-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value14:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge203_12_13_16 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value203=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked031Edges.get ⟨12,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value203-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value16 at H
  have hH:evalR 41 x chartPacked031Value203-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value16:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge204_12_13_18 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chart22Val204=evalR 41 x chartPacked031Value12:=by
  have H:=chart22Edge4_sound x
  change evalR 41 x chart22Val204-evalR 41 x chart22Val12=evalR 41 x chart22Val13*evalR 41 x chart22Val18 at H
  have hH:evalR 41 x chart22Val204-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value13*evalR 41 x chart22Val18:=by simpa only [chartLost6LiteralEq0, chartLost6LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge205_211_13_212 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value205=evalR 41 x chartPacked031Value211:=by
  let e:=chartPacked031Edges.get ⟨13,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value205-evalR 41 x chartPacked031Value211=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value212 at H
  have hH:evalR 41 x chartPacked031Value205-evalR 41 x chartPacked031Value211=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value212:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge206_213_13_22 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value206=evalR 41 x chartPacked031Value213:=by
  let e:=chartPacked031Edges.get ⟨14,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value206-evalR 41 x chartPacked031Value213=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value22 at H
  have hH:evalR 41 x chartPacked031Value206-evalR 41 x chartPacked031Value213=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value22:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge5_5_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartBatch000Value5=evalR 41 x chartBatch000Value5:=by
  let e:=chartBatch000Edges.get ⟨5,by decide⟩
  have H:=chartBatch000_sound e (List.get_mem _ _) x
  change evalR 41 x chartBatch000Value5-evalR 41 x chartBatch000Value5=evalR 41 x chartBatch000Value13*evalR 41 x chartBatch000Value12 at H
  have hH:evalR 41 x chartBatch000Value5-evalR 41 x chartBatch000Value5=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq2, chartLost6LiteralEq3] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge207_214_13_215 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value207=evalR 41 x chartPacked031Value214:=by
  let e:=chartPacked031Edges.get ⟨15,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value207-evalR 41 x chartPacked031Value214=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value215 at H
  have hH:evalR 41 x chartPacked031Value207-evalR 41 x chartPacked031Value214=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value215:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge208_216_13_26 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value208=evalR 41 x chartPacked031Value216:=by
  let e:=chartPacked031Edges.get ⟨16,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value208-evalR 41 x chartPacked031Value216=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value26 at H
  have hH:evalR 41 x chartPacked031Value208-evalR 41 x chartPacked031Value216=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value26:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge8_8_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartBatch000Value8=evalR 41 x chartBatch000Value8:=by
  let e:=chartBatch000Edges.get ⟨8,by decide⟩
  have H:=chartBatch000_sound e (List.get_mem _ _) x
  change evalR 41 x chartBatch000Value8-evalR 41 x chartBatch000Value8=evalR 41 x chartBatch000Value13*evalR 41 x chartBatch000Value12 at H
  have hH:evalR 41 x chartBatch000Value8-evalR 41 x chartBatch000Value8=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq2, chartLost6LiteralEq3] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge209_217_13_218 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked032Value209=evalR 41 x chartPacked032Value217:=by
  let e:=chartPacked032Edges.get ⟨0,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value209-evalR 41 x chartPacked032Value217=evalR 41 x chartPacked032Value13*evalR 41 x chartPacked032Value218 at H
  have hH:evalR 41 x chartPacked032Value209-evalR 41 x chartPacked032Value217=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked032Value218:=by simpa only [chartLost6LiteralEq4] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge210_210_32_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value210:=by
  let e:=chartPacked033Edges.get ⟨33,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value210-evalR 41 x chartPacked033Value210=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked031Value210-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq5, chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_32_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked033Edges.get ⟨34,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value12-evalR 41 x chartPacked033Value12=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge211_275_32_276 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartPacked031Value211=evalR 41 x chartPacked033Value275:=by
  let e:=chartPacked033Edges.get ⟨35,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value211-evalR 41 x chartPacked033Value275=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value276 at H
  have hH:evalR 41 x chartPacked031Value211-evalR 41 x chartPacked033Value275=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value276:=by simpa only [chartLost6LiteralEq7] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge213_213_32_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartPacked031Value213=evalR 41 x chartPacked031Value213:=by
  let e:=chartPacked033Edges.get ⟨36,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value213-evalR 41 x chartPacked033Value213=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked031Value213-evalR 41 x chartPacked031Value213=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq8, chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge5_38_32_22 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartBatch000Value5=evalR 41 x chartPacked000Value38:=by
  let e:=chartPacked000Edges.get ⟨7,by decide⟩
  have H:=chartPacked000_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked000Value5-evalR 41 x chartPacked000Value38=evalR 41 x chartPacked000Value32*evalR 41 x chartPacked000Value22 at H
  have hH:evalR 41 x chartBatch000Value5-evalR 41 x chartPacked000Value38=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked031Value22:=by simpa only [chartLost6LiteralEq9, chartLost6LiteralEq10, chartLost6LiteralEq11] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge214_277_32_278 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartPacked031Value214=evalR 41 x chartPacked033Value277:=by
  let e:=chartPacked033Edges.get ⟨37,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value214-evalR 41 x chartPacked033Value277=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value278 at H
  have hH:evalR 41 x chartPacked031Value214-evalR 41 x chartPacked033Value277=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value278:=by simpa only [chartLost6LiteralEq12] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge216_216_32_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartPacked031Value216=evalR 41 x chartPacked031Value216:=by
  let e:=chartPacked033Edges.get ⟨38,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value216-evalR 41 x chartPacked033Value216=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked031Value216-evalR 41 x chartPacked031Value216=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq13, chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge8_41_32_26 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartBatch000Value8=evalR 41 x chartPacked000Value41:=by
  let e:=chartPacked000Edges.get ⟨10,by decide⟩
  have H:=chartPacked000_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked000Value8-evalR 41 x chartPacked000Value41=evalR 41 x chartPacked000Value32*evalR 41 x chartPacked000Value26 at H
  have hH:evalR 41 x chartBatch000Value8-evalR 41 x chartPacked000Value41=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked031Value26:=by simpa only [chartLost6LiteralEq14, chartLost6LiteralEq10, chartLost6LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge217_279_32_280 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):evalR 41 x chartPacked032Value217=evalR 41 x chartPacked033Value279:=by
  let e:=chartPacked033Edges.get ⟨39,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value217-evalR 41 x chartPacked033Value279=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value280 at H
  have hH:evalR 41 x chartPacked032Value217-evalR 41 x chartPacked033Value279=evalR 41 x chartPacked033Value32*evalR 41 x chartPacked033Value280:=by simpa only [chartLost6LiteralEq16] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge210_107_281_107 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked031Value210=evalR 41 x chart22Val107:=by
  have H:=chart22Edge17_sound x
  change evalR 41 x chart22Val210-evalR 41 x chart22Val107=evalR 41 x chart22Val281*evalR 41 x chart22Val107 at H
  have hH:evalR 41 x chartPacked031Value210-evalR 41 x chart22Val107=evalR 41 x chart22Val281*evalR 41 x chart22Val107:=by simpa only [chartLost6LiteralEq17] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  have H:=chart22Edge21_sound x
  change evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val281*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chart22Val281*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq0] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge275_282_281_283 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked033Value275=evalR 41 x chartPacked033Value282:=by
  let e:=chartPacked033Edges.get ⟨40,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value275-evalR 41 x chartPacked033Value282=evalR 41 x chartPacked033Value281*evalR 41 x chartPacked033Value283 at H
  have hH:evalR 41 x chartPacked033Value275-evalR 41 x chartPacked033Value282=evalR 41 x chart22Val281*evalR 41 x chartPacked033Value283:=by simpa only [chartLost6LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge213_284_281_111 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked031Value213=evalR 41 x chartPacked033Value284:=by
  let e:=chartPacked033Edges.get ⟨41,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value213-evalR 41 x chartPacked033Value284=evalR 41 x chartPacked033Value281*evalR 41 x chartPacked033Value111 at H
  have hH:evalR 41 x chartPacked031Value213-evalR 41 x chartPacked033Value284=evalR 41 x chart22Val281*evalR 41 x chartPacked033Value111:=by simpa only [chartLost6LiteralEq8, chartLost6LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge38_38_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked000Value38=evalR 41 x chartPacked000Value38:=by
  let e:=chartPacked033Edges.get ⟨42,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value38-evalR 41 x chartPacked033Value38=evalR 41 x chartPacked033Value281*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked000Value38-evalR 41 x chartPacked000Value38=evalR 41 x chart22Val281*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq19, chartLost6LiteralEq18, chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge277_285_281_286 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked033Value277=evalR 41 x chartPacked033Value285:=by
  let e:=chartPacked033Edges.get ⟨43,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value277-evalR 41 x chartPacked033Value285=evalR 41 x chartPacked033Value281*evalR 41 x chartPacked033Value286 at H
  have hH:evalR 41 x chartPacked033Value277-evalR 41 x chartPacked033Value285=evalR 41 x chart22Val281*evalR 41 x chartPacked033Value286:=by simpa only [chartLost6LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge216_287_281_115 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked031Value216=evalR 41 x chartPacked033Value287:=by
  let e:=chartPacked033Edges.get ⟨44,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value216-evalR 41 x chartPacked033Value287=evalR 41 x chartPacked033Value281*evalR 41 x chartPacked033Value115 at H
  have hH:evalR 41 x chartPacked031Value216-evalR 41 x chartPacked033Value287=evalR 41 x chart22Val281*evalR 41 x chartPacked033Value115:=by simpa only [chartLost6LiteralEq13, chartLost6LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge41_41_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked000Value41=evalR 41 x chartPacked000Value41:=by
  let e:=chartPacked033Edges.get ⟨45,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value41-evalR 41 x chartPacked033Value41=evalR 41 x chartPacked033Value281*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked000Value41-evalR 41 x chartPacked000Value41=evalR 41 x chart22Val281*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq20, chartLost6LiteralEq18, chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge279_288_281_289 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked033Value279=evalR 41 x chartPacked033Value288:=by
  let e:=chartPacked033Edges.get ⟨46,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value279-evalR 41 x chartPacked033Value288=evalR 41 x chartPacked033Value281*evalR 41 x chartPacked033Value289 at H
  have hH:evalR 41 x chartPacked033Value279-evalR 41 x chartPacked033Value288=evalR 41 x chart22Val281*evalR 41 x chartPacked033Value289:=by simpa only [chartLost6LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge107_107_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chart22Val107=evalR 41 x chart22Val107:=by
  let e:=chartPacked033Edges.get ⟨47,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value107-evalR 41 x chartPacked033Value107=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chart22Val107=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq21, chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked032Edges.get ⟨16,by decide⟩
  have H:=chartPacked032_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked032Value12-evalR 41 x chartPacked032Value12=evalR 41 x chartPacked032Value233*evalR 41 x chartPacked032Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq22, chartLost6LiteralEq23] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge282_290_233_234 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chartPacked033Value282=evalR 41 x chartPacked033Value290:=by
  let e:=chartPacked033Edges.get ⟨48,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value282-evalR 41 x chartPacked033Value290=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value234 at H
  have hH:evalR 41 x chartPacked033Value282-evalR 41 x chartPacked033Value290=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value234:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge284_284_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chartPacked033Value284=evalR 41 x chartPacked033Value284:=by
  let e:=chartPacked033Edges.get ⟨49,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value284-evalR 41 x chartPacked033Value284=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value284-evalR 41 x chartPacked033Value284=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge38_38_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chartPacked000Value38=evalR 41 x chartPacked000Value38:=by
  let e:=chartPacked033Edges.get ⟨50,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value38-evalR 41 x chartPacked033Value38=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked000Value38-evalR 41 x chartPacked000Value38=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq19, chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge285_291_233_235 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chartPacked033Value285=evalR 41 x chartPacked033Value291:=by
  let e:=chartPacked033Edges.get ⟨51,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value285-evalR 41 x chartPacked033Value291=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value235 at H
  have hH:evalR 41 x chartPacked033Value285-evalR 41 x chartPacked033Value291=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value235:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge287_287_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chartPacked033Value287=evalR 41 x chartPacked033Value287:=by
  let e:=chartPacked033Edges.get ⟨52,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value287-evalR 41 x chartPacked033Value287=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked033Value287-evalR 41 x chartPacked033Value287=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge41_41_233_12 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chartPacked000Value41=evalR 41 x chartPacked000Value41:=by
  let e:=chartPacked033Edges.get ⟨53,by decide⟩
  have H:=chartPacked033_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked033Value41-evalR 41 x chartPacked033Value41=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked033Value12 at H
  have hH:evalR 41 x chartPacked000Value41-evalR 41 x chartPacked000Value41=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq20, chartLost6LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge288_292_233_236 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):evalR 41 x chartPacked033Value288=evalR 41 x chartPacked034Value292:=by
  let e:=chartPacked034Edges.get ⟨0,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value288-evalR 41 x chartPacked034Value292=evalR 41 x chartPacked034Value233*evalR 41 x chartPacked034Value236 at H
  have hH:evalR 41 x chartPacked033Value288-evalR 41 x chartPacked034Value292=evalR 41 x chartPacked033Value233*evalR 41 x chartPacked034Value236:=by simpa only [chartLost6LiteralEq24, chartLost6LiteralEq25] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge107_107_294_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chart22Val107=evalR 41 x chart22Val107:=by
  let e:=chartPacked034Edges.get ⟨1,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value107-evalR 41 x chartPacked034Value107=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chart22Val107=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq26, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_294_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨2,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value12-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge290_290_294_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chartPacked033Value290=evalR 41 x chartPacked033Value290:=by
  let e:=chartPacked034Edges.get ⟨3,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value290-evalR 41 x chartPacked034Value290=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked033Value290-evalR 41 x chartPacked033Value290=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq28, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge284_12_294_295 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chartPacked033Value284=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨4,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value284-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value295 at H
  have hH:evalR 41 x chartPacked033Value284-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value295:=by simpa only [chartLost6LiteralEq29, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge38_296_294_297 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chartPacked000Value38=evalR 41 x chartPacked034Value296:=by
  let e:=chartPacked034Edges.get ⟨5,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value38-evalR 41 x chartPacked034Value296=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value297 at H
  have hH:evalR 41 x chartPacked000Value38-evalR 41 x chartPacked034Value296=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value297:=by simpa only [chartLost6LiteralEq30] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge291_298_294_299 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chartPacked033Value291=evalR 41 x chartPacked034Value298:=by
  let e:=chartPacked034Edges.get ⟨6,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value291-evalR 41 x chartPacked034Value298=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value299 at H
  have hH:evalR 41 x chartPacked033Value291-evalR 41 x chartPacked034Value298=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value299:=by simpa only [chartLost6LiteralEq31] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge287_300_294_301 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chartPacked033Value287=evalR 41 x chartPacked034Value300:=by
  let e:=chartPacked034Edges.get ⟨7,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value287-evalR 41 x chartPacked034Value300=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value301 at H
  have hH:evalR 41 x chartPacked033Value287-evalR 41 x chartPacked034Value300=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value301:=by simpa only [chartLost6LiteralEq32] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge41_302_294_303 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chartPacked000Value41=evalR 41 x chartPacked034Value302:=by
  let e:=chartPacked034Edges.get ⟨8,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value41-evalR 41 x chartPacked034Value302=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value303 at H
  have hH:evalR 41 x chartPacked000Value41-evalR 41 x chartPacked034Value302=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value303:=by simpa only [chartLost6LiteralEq33] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge292_304_294_305 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):evalR 41 x chartPacked034Value292=evalR 41 x chartPacked034Value304:=by
  let e:=chartPacked034Edges.get ⟨9,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value292-evalR 41 x chartPacked034Value304=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value305 at H
  have hH:evalR 41 x chartPacked034Value292-evalR 41 x chartPacked034Value304=evalR 41 x chartPacked034Value294*evalR 41 x chartPacked034Value305:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge107_107_307_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chart22Val107=evalR 41 x chart22Val107:=by
  let e:=chartPacked034Edges.get ⟨10,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value107-evalR 41 x chartPacked034Value107=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chart22Val107=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq26, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_307_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨11,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value12-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge290_290_307_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chartPacked033Value290=evalR 41 x chartPacked033Value290:=by
  let e:=chartPacked034Edges.get ⟨12,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value290-evalR 41 x chartPacked034Value290=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked033Value290-evalR 41 x chartPacked033Value290=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq28, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge296_308_307_309 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chartPacked034Value296=evalR 41 x chartPacked034Value308:=by
  let e:=chartPacked034Edges.get ⟨13,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value296-evalR 41 x chartPacked034Value308=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value309 at H
  have hH:evalR 41 x chartPacked034Value296-evalR 41 x chartPacked034Value308=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value309:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge298_298_307_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chartPacked034Value298=evalR 41 x chartPacked034Value298:=by
  let e:=chartPacked034Edges.get ⟨14,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value298-evalR 41 x chartPacked034Value298=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked034Value298-evalR 41 x chartPacked034Value298=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge300_12_307_295 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chartPacked034Value300=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨15,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value300-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value295 at H
  have hH:evalR 41 x chartPacked034Value300-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value295:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge302_310_307_311 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chartPacked034Value302=evalR 41 x chartPacked034Value310:=by
  let e:=chartPacked034Edges.get ⟨16,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value302-evalR 41 x chartPacked034Value310=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value311 at H
  have hH:evalR 41 x chartPacked034Value302-evalR 41 x chartPacked034Value310=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value311:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge304_304_307_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chartPacked034Value304=evalR 41 x chartPacked034Value304:=by
  let e:=chartPacked034Edges.get ⟨17,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value304-evalR 41 x chartPacked034Value304=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked034Value304-evalR 41 x chartPacked034Value304=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge107_107_313_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chart22Val107=evalR 41 x chart22Val107:=by
  let e:=chartPacked034Edges.get ⟨18,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value107-evalR 41 x chartPacked034Value107=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chart22Val107=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq26, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_313_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨19,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value12-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge290_12_313_295 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chartPacked033Value290=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨20,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value290-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value295 at H
  have hH:evalR 41 x chartPacked033Value290-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value295:=by simpa only [chartLost6LiteralEq28, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge308_314_313_180 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chartPacked034Value308=evalR 41 x chartPacked034Value314:=by
  let e:=chartPacked034Edges.get ⟨21,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value308-evalR 41 x chartPacked034Value314=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value180 at H
  have hH:evalR 41 x chartPacked034Value308-evalR 41 x chartPacked034Value314=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value180:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge298_315_313_301 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chartPacked034Value298=evalR 41 x chartPacked034Value315:=by
  let e:=chartPacked034Edges.get ⟨22,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value298-evalR 41 x chartPacked034Value315=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value301 at H
  have hH:evalR 41 x chartPacked034Value298-evalR 41 x chartPacked034Value315=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value301:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge310_316_313_182 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chartPacked034Value310=evalR 41 x chartPacked034Value316:=by
  let e:=chartPacked034Edges.get ⟨23,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value310-evalR 41 x chartPacked034Value316=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value182 at H
  have hH:evalR 41 x chartPacked034Value310-evalR 41 x chartPacked034Value316=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value182:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge304_317_313_318 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chartPacked034Value304=evalR 41 x chartPacked034Value317:=by
  let e:=chartPacked034Edges.get ⟨24,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value304-evalR 41 x chartPacked034Value317=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value318 at H
  have hH:evalR 41 x chartPacked034Value304-evalR 41 x chartPacked034Value317=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked034Value318:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge107_107_320_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chart22Val107=evalR 41 x chart22Val107:=by
  let e:=chartPacked034Edges.get ⟨25,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value107-evalR 41 x chartPacked034Value107=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chart22Val107=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq26, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_320_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨26,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value12-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge314_321_320_49 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chartPacked034Value314=evalR 41 x chartPacked034Value321:=by
  let e:=chartPacked034Edges.get ⟨27,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value314-evalR 41 x chartPacked034Value321=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value49 at H
  have hH:evalR 41 x chartPacked034Value314-evalR 41 x chartPacked034Value321=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value49:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge315_12_320_295 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chartPacked034Value315=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨28,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value315-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value295 at H
  have hH:evalR 41 x chartPacked034Value315-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value295:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge316_322_320_272 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chartPacked034Value316=evalR 41 x chartPacked034Value322:=by
  let e:=chartPacked034Edges.get ⟨29,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value316-evalR 41 x chartPacked034Value322=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value272 at H
  have hH:evalR 41 x chartPacked034Value316-evalR 41 x chartPacked034Value322=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value272:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge317_323_320_324 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chartPacked034Value317=evalR 41 x chartPacked034Value323:=by
  let e:=chartPacked034Edges.get ⟨30,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value317-evalR 41 x chartPacked034Value323=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value324 at H
  have hH:evalR 41 x chartPacked034Value317-evalR 41 x chartPacked034Value323=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked034Value324:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge107_107_321_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chart22Val107=evalR 41 x chart22Val107:=by
  let e:=chartPacked034Edges.get ⟨31,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value107-evalR 41 x chartPacked034Value107=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chart22Val107=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq26, chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_321_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨32,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value12-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked034Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge321_12_321_50 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chartPacked034Value321=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked034Edges.get ⟨33,by decide⟩
  have H:=chartPacked034_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked034Value321-evalR 41 x chartPacked034Value12=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked034Value50 at H
  have hH:evalR 41 x chartPacked034Value321-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked034Value50:=by simpa only [chartLost6LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge322_322_321_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chartPacked034Value322=evalR 41 x chartPacked034Value322:=by
  let e:=chartPacked035Edges.get ⟨0,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value322-evalR 41 x chartPacked035Value322=evalR 41 x chartPacked035Value321*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked034Value322-evalR 41 x chartPacked034Value322=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq34, chartLost6LiteralEq35, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge323_323_321_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chartPacked034Value323=evalR 41 x chartPacked034Value323:=by
  let e:=chartPacked035Edges.get ⟨1,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value323-evalR 41 x chartPacked035Value323=evalR 41 x chartPacked035Value321*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked034Value323-evalR 41 x chartPacked034Value323=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq37, chartLost6LiteralEq35, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge107_107_322_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chart22Val107=evalR 41 x chart22Val107:=by
  let e:=chartPacked035Edges.get ⟨2,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value107-evalR 41 x chartPacked035Value107=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chart22Val107=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq38, chartLost6LiteralEq34, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge12_12_322_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked035Edges.get ⟨3,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value12-evalR 41 x chartPacked035Value12=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked031Value12-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq36, chartLost6LiteralEq34] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge322_12_322_50 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chartPacked034Value322=evalR 41 x chartPacked031Value12:=by
  let e:=chartPacked035Edges.get ⟨4,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value322-evalR 41 x chartPacked035Value12=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value50 at H
  have hH:evalR 41 x chartPacked034Value322-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked034Value50:=by simpa only [chartLost6LiteralEq34, chartLost6LiteralEq36, chartLost6LiteralEq39] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge323_323_322_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chartPacked034Value323=evalR 41 x chartPacked034Value323:=by
  let e:=chartPacked035Edges.get ⟨5,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value323-evalR 41 x chartPacked035Value323=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked034Value323-evalR 41 x chartPacked034Value323=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq37, chartLost6LiteralEq34, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge325_325_322_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chartPacked035Value325=evalR 41 x chartPacked035Value325:=by
  let e:=chartPacked035Edges.get ⟨6,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value325-evalR 41 x chartPacked035Value325=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value325-evalR 41 x chartPacked035Value325=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq34, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge319_319_322_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chartPacked035Value319=evalR 41 x chartPacked035Value319:=by
  let e:=chartPacked035Edges.get ⟨7,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value319-evalR 41 x chartPacked035Value319=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value319-evalR 41 x chartPacked035Value319=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq34, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge319_319_321_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chartPacked035Value319=evalR 41 x chartPacked035Value319:=by
  let e:=chartPacked035Edges.get ⟨8,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value319-evalR 41 x chartPacked035Value319=evalR 41 x chartPacked035Value321*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value319-evalR 41 x chartPacked035Value319=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq35, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge312_312_322_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chartPacked035Value312=evalR 41 x chartPacked035Value312:=by
  let e:=chartPacked035Edges.get ⟨9,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value312-evalR 41 x chartPacked035Value312=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value312-evalR 41 x chartPacked035Value312=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq34, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge312_312_321_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chartPacked035Value312=evalR 41 x chartPacked035Value312:=by
  let e:=chartPacked035Edges.get ⟨10,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value312-evalR 41 x chartPacked035Value312=evalR 41 x chartPacked035Value321*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value312-evalR 41 x chartPacked035Value312=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq35, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge312_312_320_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chartPacked035Value312=evalR 41 x chartPacked035Value312:=by
  let e:=chartPacked035Edges.get ⟨11,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value312-evalR 41 x chartPacked035Value312=evalR 41 x chartPacked035Value320*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value312-evalR 41 x chartPacked035Value312=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq40, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge306_306_322_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chartPacked035Value306=evalR 41 x chartPacked035Value306:=by
  let e:=chartPacked035Edges.get ⟨12,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value306-evalR 41 x chartPacked035Value306=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value306-evalR 41 x chartPacked035Value306=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq34, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge306_306_321_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chartPacked035Value306=evalR 41 x chartPacked035Value306:=by
  let e:=chartPacked035Edges.get ⟨13,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value306-evalR 41 x chartPacked035Value306=evalR 41 x chartPacked035Value321*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value306-evalR 41 x chartPacked035Value306=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq35, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge306_306_320_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chartPacked035Value306=evalR 41 x chartPacked035Value306:=by
  let e:=chartPacked035Edges.get ⟨14,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value306-evalR 41 x chartPacked035Value306=evalR 41 x chartPacked035Value320*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value306-evalR 41 x chartPacked035Value306=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq40, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge306_306_313_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chartPacked035Value306=evalR 41 x chartPacked035Value306:=by
  let e:=chartPacked035Edges.get ⟨15,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value306-evalR 41 x chartPacked035Value306=evalR 41 x chartPacked035Value313*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value306-evalR 41 x chartPacked035Value306=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq41, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge293_293_322_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value293:=by
  let e:=chartPacked035Edges.get ⟨16,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value322*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked034Value322*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq34, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge293_293_321_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value293:=by
  let e:=chartPacked035Edges.get ⟨17,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value321*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked034Value321*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq35, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge293_293_320_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value293:=by
  let e:=chartPacked035Edges.get ⟨18,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value320*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked034Value320*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq40, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge293_293_313_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value293:=by
  let e:=chartPacked035Edges.get ⟨19,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value313*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked034Value313*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq41, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem chartLost6Edge293_293_307_12 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value293:=by
  let e:=chartPacked035Edges.get ⟨20,by decide⟩
  have H:=chartPacked035_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked035Value307*evalR 41 x chartPacked035Value12 at H
  have hH:evalR 41 x chartPacked035Value293-evalR 41 x chartPacked035Value293=evalR 41 x chartPacked034Value307*evalR 41 x chartPacked031Value12:=by simpa only [chartLost6LiteralEq42, chartLost6LiteralEq36] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
def chartLost6Rows0:List RP:=[chartPacked031Value202,chartPacked031Value203,chart22Val204,chartPacked031Value205,chartPacked031Value206,chartBatch000Value5,chartPacked031Value207,chartPacked031Value208,chartBatch000Value8,chartPacked032Value209]
def chartLost6Rows1:List RP:=[chartPacked031Value210,chartPacked031Value12,chartPacked031Value12,chartPacked031Value211,chartPacked031Value213,chartBatch000Value5,chartPacked031Value214,chartPacked031Value216,chartBatch000Value8,chartPacked032Value217]
private theorem chartLost6Step0 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):chartLost6Rows0.map (evalR 41 x)=chartLost6Rows1.map (evalR 41 x):=by
  simp only [chartLost6Rows0,chartLost6Rows1,List.map_cons,List.map_nil]
  rw [chartLost6Edge202_210_13_14 x hd]
  rw [chartLost6Edge203_12_13_16 x hd]
  rw [chartLost6Edge204_12_13_18 x hd]
  rw [chartLost6Edge205_211_13_212 x hd]
  rw [chartLost6Edge206_213_13_22 x hd]
  rw [chartLost6Edge207_214_13_215 x hd]
  rw [chartLost6Edge208_216_13_26 x hd]
  rw [chartLost6Edge209_217_13_218 x hd]
def chartLost6Rows2:List RP:=[chartPacked031Value210,chartPacked031Value12,chartPacked031Value12,chartPacked033Value275,chartPacked031Value213,chartPacked000Value38,chartPacked033Value277,chartPacked031Value216,chartPacked000Value41,chartPacked033Value279]
private theorem chartLost6Step1 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value32=0):chartLost6Rows1.map (evalR 41 x)=chartLost6Rows2.map (evalR 41 x):=by
  simp only [chartLost6Rows1,chartLost6Rows2,List.map_cons,List.map_nil]
  rw [chartLost6Edge211_275_32_276 x hd]
  rw [chartLost6Edge5_38_32_22 x hd]
  rw [chartLost6Edge214_277_32_278 x hd]
  rw [chartLost6Edge8_41_32_26 x hd]
  rw [chartLost6Edge217_279_32_280 x hd]
def chartLost6Rows3:List RP:=[chart22Val107,chartPacked031Value12,chartPacked031Value12,chartPacked033Value282,chartPacked033Value284,chartPacked000Value38,chartPacked033Value285,chartPacked033Value287,chartPacked000Value41,chartPacked033Value288]
private theorem chartLost6Step2 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):chartLost6Rows2.map (evalR 41 x)=chartLost6Rows3.map (evalR 41 x):=by
  simp only [chartLost6Rows2,chartLost6Rows3,List.map_cons,List.map_nil]
  rw [chartLost6Edge210_107_281_107 x hd]
  rw [chartLost6Edge275_282_281_283 x hd]
  rw [chartLost6Edge213_284_281_111 x hd]
  rw [chartLost6Edge277_285_281_286 x hd]
  rw [chartLost6Edge216_287_281_115 x hd]
  rw [chartLost6Edge279_288_281_289 x hd]
def chartLost6Rows4:List RP:=[chart22Val107,chartPacked031Value12,chartPacked031Value12,chartPacked033Value290,chartPacked033Value284,chartPacked000Value38,chartPacked033Value291,chartPacked033Value287,chartPacked000Value41,chartPacked034Value292]
private theorem chartLost6Step3 (x:ℕ→E) (hd:evalR 41 x chartPacked033Value233=0):chartLost6Rows3.map (evalR 41 x)=chartLost6Rows4.map (evalR 41 x):=by
  simp only [chartLost6Rows3,chartLost6Rows4,List.map_cons,List.map_nil]
  rw [chartLost6Edge282_290_233_234 x hd]
  rw [chartLost6Edge285_291_233_235 x hd]
  rw [chartLost6Edge288_292_233_236 x hd]
def chartLost6Rows5:List RP:=[chart22Val107,chartPacked031Value12,chartPacked031Value12,chartPacked033Value290,chartPacked031Value12,chartPacked034Value296,chartPacked034Value298,chartPacked034Value300,chartPacked034Value302,chartPacked034Value304]
private theorem chartLost6Step4 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value294=0):chartLost6Rows4.map (evalR 41 x)=chartLost6Rows5.map (evalR 41 x):=by
  simp only [chartLost6Rows4,chartLost6Rows5,List.map_cons,List.map_nil]
  rw [chartLost6Edge284_12_294_295 x hd]
  rw [chartLost6Edge38_296_294_297 x hd]
  rw [chartLost6Edge291_298_294_299 x hd]
  rw [chartLost6Edge287_300_294_301 x hd]
  rw [chartLost6Edge41_302_294_303 x hd]
  rw [chartLost6Edge292_304_294_305 x hd]
def chartLost6Rows6:List RP:=[chart22Val107,chartPacked031Value12,chartPacked031Value12,chartPacked033Value290,chartPacked031Value12,chartPacked034Value308,chartPacked034Value298,chartPacked031Value12,chartPacked034Value310,chartPacked034Value304]
private theorem chartLost6Step5 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value307=0):chartLost6Rows5.map (evalR 41 x)=chartLost6Rows6.map (evalR 41 x):=by
  simp only [chartLost6Rows5,chartLost6Rows6,List.map_cons,List.map_nil]
  rw [chartLost6Edge296_308_307_309 x hd]
  rw [chartLost6Edge300_12_307_295 x hd]
  rw [chartLost6Edge302_310_307_311 x hd]
def chartLost6Rows7:List RP:=[chart22Val107,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked034Value314,chartPacked034Value315,chartPacked031Value12,chartPacked034Value316,chartPacked034Value317]
private theorem chartLost6Step6 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value313=0):chartLost6Rows6.map (evalR 41 x)=chartLost6Rows7.map (evalR 41 x):=by
  simp only [chartLost6Rows6,chartLost6Rows7,List.map_cons,List.map_nil]
  rw [chartLost6Edge290_12_313_295 x hd]
  rw [chartLost6Edge308_314_313_180 x hd]
  rw [chartLost6Edge298_315_313_301 x hd]
  rw [chartLost6Edge310_316_313_182 x hd]
  rw [chartLost6Edge304_317_313_318 x hd]
def chartLost6Rows8:List RP:=[chart22Val107,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked034Value321,chartPacked031Value12,chartPacked031Value12,chartPacked034Value322,chartPacked034Value323]
private theorem chartLost6Step7 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value320=0):chartLost6Rows7.map (evalR 41 x)=chartLost6Rows8.map (evalR 41 x):=by
  simp only [chartLost6Rows7,chartLost6Rows8,List.map_cons,List.map_nil]
  rw [chartLost6Edge314_321_320_49 x hd]
  rw [chartLost6Edge315_12_320_295 x hd]
  rw [chartLost6Edge316_322_320_272 x hd]
  rw [chartLost6Edge317_323_320_324 x hd]
def chartLost6Rows9:List RP:=[chart22Val107,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked034Value322,chartPacked034Value323]
private theorem chartLost6Step8 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value321=0):chartLost6Rows8.map (evalR 41 x)=chartLost6Rows9.map (evalR 41 x):=by
  simp only [chartLost6Rows8,chartLost6Rows9,List.map_cons,List.map_nil]
  rw [chartLost6Edge321_12_321_50 x hd]
def chartLost6Rows10:List RP:=[chart22Val107,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked031Value12,chartPacked034Value323]
private theorem chartLost6Step9 (x:ℕ→E) (hd:evalR 41 x chartPacked034Value322=0):chartLost6Rows9.map (evalR 41 x)=chartLost6Rows10.map (evalR 41 x):=by
  simp only [chartLost6Rows9,chartLost6Rows10,List.map_cons,List.map_nil]
  rw [chartLost6Edge322_12_322_50 x hd]
theorem chartLost6_recover (x:ℕ→E) (hinit0:x 0=0) (hinit1:x 1=0) (hinit2:x 2=1) (hinit20:x 20=0)
    (hz4:evalR 41 x chartPacked031Value206=0) (hz7:evalR 41 x chartPacked031Value208=0) (hz3:evalR 41 x chartPacked031Value205=0) (hz6:evalR 41 x chartPacked031Value207=0) (hz5:evalR 41 x chartBatch000Value5=0) (hz8:evalR 41 x chartBatch000Value8=0):
    x 25=evalR 41 x chartLost6Extra326 ∧
    x 29=evalR 41 x chartPacked035Value325 ∧
    x 33=evalR 41 x chartPacked035Value319 ∧
    x 37=evalR 41 x chartPacked035Value312 ∧
    x 32=evalR 41 x chartPacked035Value306 ∧
    x 36=evalR 41 x chartPacked035Value293:=by
  have H0 : chartLost6Rows0.map (evalR 41 x)=chartLost6Rows0.map (evalR 41 x):=rfl
  have d0:=secondChartDivisorCheck_sound 41 0 (by decide) x chartPacked031Value12 chartPacked031Value13 (by decide +kernel)
  rw [hinit0,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d0
  have H1:=H0.trans (chartLost6Step0 x d0)
  have d1:=secondChartDivisorCheck_sound 41 1 (by decide) x chartPacked031Value12 chartPacked033Value32 (by decide +kernel)
  rw [hinit1,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d1
  have H2:=H1.trans (chartLost6Step1 x d1)
  have d2:=secondChartDivisorCheck_sound 41 2 (by decide) x chartPacked034Value50 chart22Val281 (by decide +kernel)
  have hone2:evalR 41 x chartPacked034Value50=1:=by
    rw [show chartPacked034Value50=[(0,1)] from by decide +kernel]
    simp [evalR,MultiplicationBudget.BReflection.TransferBase64.evalMKey_zero]
  rw [hinit2,hone2,sub_self] at d2
  have H3:=H2.trans (chartLost6Step2 x d2)
  have d3:=secondChartDivisorCheck_sound 41 20 (by decide) x chartPacked031Value12 chartPacked033Value233 (by decide +kernel)
  rw [hinit20,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d3
  have H4:=H3.trans (chartLost6Step3 x d3)
  have hr4:=congrArg (fun a:List E=>a.getD 4 0) H4
  change evalR 41 x chartPacked031Value206=evalR 41 x chartPacked033Value284 at hr4
  have hrow4:evalR 41 x chartPacked033Value284=0:=hr4.symm.trans hz4
  obtain ⟨P36,d4⟩:=secondChartPivotCheck_sound 41 36 (by decide) x (-1/3) chartPacked033Value284 chartPacked035Value293 chartPacked034Value294 (by decide +kernel) hrow4
  have H5:=H4.trans (chartLost6Step4 x d4)
  have hr5:=congrArg (fun a:List E=>a.getD 7 0) H5
  change evalR 41 x chartPacked031Value208=evalR 41 x chartPacked034Value300 at hr5
  have hrow5:evalR 41 x chartPacked034Value300=0:=hr5.symm.trans hz7
  obtain ⟨P32,d5⟩:=secondChartPivotCheck_sound 41 32 (by decide) x (-1/3) chartPacked034Value300 chartPacked035Value306 chartPacked034Value307 (by decide +kernel) hrow5
  have H6:=H5.trans (chartLost6Step5 x d5)
  have hr6:=congrArg (fun a:List E=>a.getD 3 0) H6
  change evalR 41 x chartPacked031Value205=evalR 41 x chartPacked033Value290 at hr6
  have hrow6:evalR 41 x chartPacked033Value290=0:=hr6.symm.trans hz3
  obtain ⟨P37,d6⟩:=secondChartPivotCheck_sound 41 37 (by decide) x (-1/3) chartPacked033Value290 chartPacked035Value312 chartPacked034Value313 (by decide +kernel) hrow6
  have H7:=H6.trans (chartLost6Step6 x d6)
  have hr7:=congrArg (fun a:List E=>a.getD 6 0) H7
  change evalR 41 x chartPacked031Value207=evalR 41 x chartPacked034Value315 at hr7
  have hrow7:evalR 41 x chartPacked034Value315=0:=hr7.symm.trans hz6
  obtain ⟨P33,d7⟩:=secondChartPivotCheck_sound 41 33 (by decide) x (-1/3) chartPacked034Value315 chartPacked035Value319 chartPacked034Value320 (by decide +kernel) hrow7
  have H8:=H7.trans (chartLost6Step7 x d7)
  have hr8:=congrArg (fun a:List E=>a.getD 5 0) H8
  change evalR 41 x chartBatch000Value5=evalR 41 x chartPacked034Value321 at hr8
  have hrow8:evalR 41 x chartPacked034Value321=0:=hr8.symm.trans hz5
  obtain ⟨P29,d8⟩:=secondChartPivotCheck_sound 41 29 (by decide) x (1/1) chartPacked034Value321 chartPacked035Value325 chartPacked034Value321 (by decide +kernel) hrow8
  have H9:=H8.trans (chartLost6Step8 x d8)
  have hr9:=congrArg (fun a:List E=>a.getD 8 0) H9
  change evalR 41 x chartBatch000Value8=evalR 41 x chartPacked034Value322 at hr9
  have hrow9:evalR 41 x chartPacked034Value322=0:=hr9.symm.trans hz8
  obtain ⟨P25,d9⟩:=secondChartPivotCheck_sound 41 25 (by decide) x (1/1) chartPacked034Value322 chartLost6Extra326 chartPacked034Value322 (by decide +kernel) hrow9
  have H10:=H9.trans (chartLost6Step9 x d9)
  exact ⟨P25,P29,P33,P37,P32,P36⟩
def chartLost6Survivors:Finset ℕ:={3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26,27,28,30,31,34,35,38,39,40,41,42}
def chartLost6Index:Fin 31→ℕ:=![3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26,27,28,30,31,34,35,38,39,40,41,42]
theorem chartLost6_rank_excluded (x:ℕ→E) (hinit0:x 0=0) (hinit1:x 1=0) (hinit2:x 2=1) (hinit20:x 20=0)
    (hz4:evalR 41 x chartPacked031Value206=0) (hz7:evalR 41 x chartPacked031Value208=0) (hz3:evalR 41 x chartPacked031Value205=0) (hz6:evalR 41 x chartPacked031Value207=0) (hz5:evalR 41 x chartBatch000Value5=0) (hz8:evalR 41 x chartBatch000Value8=0) (hz9:evalR 41 x chartPacked032Value209=0)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels x)):False:=by
  let z:Fin 31→E:=x∘chartLost6Index
  let F:=IntermediateField.adjoin ℚ (Set.range z)
  have hS (j:ℕ) (hj:j∈chartLost6Survivors):x j∈F:=by
    simp [chartLost6Survivors] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(0:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(1:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(2:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(3:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(4:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(5:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(6:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(7:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(8:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(9:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(10:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(11:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(12:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(13:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(14:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(15:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(16:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(17:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(18:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(19:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(20:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(21:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(22:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(23:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(24:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(25:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(26:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(27:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(28:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(29:Fin 31),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨(30:Fin 31),rfl⟩
  obtain ⟨H25,H29,H33,H37,H32,H36⟩:=chartLost6_recover x hinit0 hinit1 hinit2 hinit20 hz4 hz7 hz3 hz6 hz5 hz8
  have known25:x 25∈F:=secondExpandedSolution_mem F chartLost6Survivors x hS 41 25 chartLost6Extra326 (by decide +kernel) H25
  have known29:x 29∈F:=secondExpandedSolution_mem F chartLost6Survivors x hS 41 29 chartPacked035Value325 (by decide +kernel) H29
  have known33:x 33∈F:=secondExpandedSolution_mem F chartLost6Survivors x hS 41 33 chartPacked035Value319 (by decide +kernel) H33
  have known37:x 37∈F:=secondExpandedSolution_mem F chartLost6Survivors x hS 41 37 chartPacked035Value312 (by decide +kernel) H37
  have known32:x 32∈F:=secondExpandedSolution_mem F chartLost6Survivors x hS 41 32 chartPacked035Value306 (by decide +kernel) H32
  have known36:x 36∈F:=secondExpandedSolution_mem F chartLost6Survivors x hS 41 36 chartPacked035Value293 (by decide +kernel) H36
  have known3:x 3∈F:=hS 3 (by decide)
  have known5:x 5∈F:=hS 5 (by decide)
  have known7:x 7∈F:=hS 7 (by decide)
  have known8:x 8∈F:=hS 8 (by decide)
  have known9:x 9∈F:=hS 9 (by decide)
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
  have known34:x 34∈F:=hS 34 (by decide)
  have known35:x 35∈F:=hS 35 (by decide)
  have known38:x 38∈F:=hS 38 (by decide)
  have known39:x 39∈F:=hS 39 (by decide)
  have known40:x 40∈F:=hS 40 (by decide)
  have known41:x 41∈F:=hS 41 (by decide)
  have known42:x 42∈F:=hS 42 (by decide)
  have hrec (j:Fin 31):biScalarLabels x j∈F:=by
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
  have H0 : chartLost6Rows0.map (evalR 41 x)=chartLost6Rows0.map (evalR 41 x):=rfl
  have d0:=secondChartDivisorCheck_sound 41 0 (by decide) x chartPacked031Value12 chartPacked031Value13 (by decide +kernel)
  rw [hinit0,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d0
  have H1:=H0.trans (chartLost6Step0 x d0)
  have d1:=secondChartDivisorCheck_sound 41 1 (by decide) x chartPacked031Value12 chartPacked033Value32 (by decide +kernel)
  rw [hinit1,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d1
  have H2:=H1.trans (chartLost6Step1 x d1)
  have d2:=secondChartDivisorCheck_sound 41 2 (by decide) x chartPacked034Value50 chart22Val281 (by decide +kernel)
  have hone2:evalR 41 x chartPacked034Value50=1:=by
    rw [show chartPacked034Value50=[(0,1)] from by decide +kernel]
    simp [evalR,MultiplicationBudget.BReflection.TransferBase64.evalMKey_zero]
  rw [hinit2,hone2,sub_self] at d2
  have H3:=H2.trans (chartLost6Step2 x d2)
  have d3:=secondChartDivisorCheck_sound 41 20 (by decide) x chartPacked031Value12 chartPacked033Value233 (by decide +kernel)
  rw [hinit20,show evalR 41 x chartPacked031Value12=0 from rfl,sub_zero] at d3
  have H4:=H3.trans (chartLost6Step3 x d3)
  have hr4:=congrArg (fun a:List E=>a.getD 4 0) H4
  change evalR 41 x chartPacked031Value206=evalR 41 x chartPacked033Value284 at hr4
  have hrow4:evalR 41 x chartPacked033Value284=0:=hr4.symm.trans hz4
  obtain ⟨_,d4⟩:=secondChartPivotCheck_sound 41 36 (by decide) x (-1/3) chartPacked033Value284 chartPacked035Value293 chartPacked034Value294 (by decide +kernel) hrow4
  have H5:=H4.trans (chartLost6Step4 x d4)
  have hr5:=congrArg (fun a:List E=>a.getD 7 0) H5
  change evalR 41 x chartPacked031Value208=evalR 41 x chartPacked034Value300 at hr5
  have hrow5:evalR 41 x chartPacked034Value300=0:=hr5.symm.trans hz7
  obtain ⟨_,d5⟩:=secondChartPivotCheck_sound 41 32 (by decide) x (-1/3) chartPacked034Value300 chartPacked035Value306 chartPacked034Value307 (by decide +kernel) hrow5
  have H6:=H5.trans (chartLost6Step5 x d5)
  have hr6:=congrArg (fun a:List E=>a.getD 3 0) H6
  change evalR 41 x chartPacked031Value205=evalR 41 x chartPacked033Value290 at hr6
  have hrow6:evalR 41 x chartPacked033Value290=0:=hr6.symm.trans hz3
  obtain ⟨_,d6⟩:=secondChartPivotCheck_sound 41 37 (by decide) x (-1/3) chartPacked033Value290 chartPacked035Value312 chartPacked034Value313 (by decide +kernel) hrow6
  have H7:=H6.trans (chartLost6Step6 x d6)
  have hr7:=congrArg (fun a:List E=>a.getD 6 0) H7
  change evalR 41 x chartPacked031Value207=evalR 41 x chartPacked034Value315 at hr7
  have hrow7:evalR 41 x chartPacked034Value315=0:=hr7.symm.trans hz6
  obtain ⟨_,d7⟩:=secondChartPivotCheck_sound 41 33 (by decide) x (-1/3) chartPacked034Value315 chartPacked035Value319 chartPacked034Value320 (by decide +kernel) hrow7
  have H8:=H7.trans (chartLost6Step7 x d7)
  have hr8:=congrArg (fun a:List E=>a.getD 5 0) H8
  change evalR 41 x chartBatch000Value5=evalR 41 x chartPacked034Value321 at hr8
  have hrow8:evalR 41 x chartPacked034Value321=0:=hr8.symm.trans hz5
  obtain ⟨_,d8⟩:=secondChartPivotCheck_sound 41 29 (by decide) x (1/1) chartPacked034Value321 chartPacked035Value325 chartPacked034Value321 (by decide +kernel) hrow8
  have H9:=H8.trans (chartLost6Step8 x d8)
  have hr9:=congrArg (fun a:List E=>a.getD 8 0) H9
  change evalR 41 x chartBatch000Value8=evalR 41 x chartPacked034Value322 at hr9
  have hrow9:evalR 41 x chartPacked034Value322=0:=hr9.symm.trans hz8
  obtain ⟨_,d9⟩:=secondChartPivotCheck_sound 41 25 (by decide) x (1/1) chartPacked034Value322 chartLost6Extra326 chartPacked034Value322 (by decide +kernel) hrow9
  have H10:=H9.trans (chartLost6Step9 x d9)
  have hrfin:=congrArg (fun a:List E=>a.getD 9 0) H10
  change evalR 41 x chartPacked032Value209=evalR 41 x chartPacked034Value323 at hrfin
  have hzero:evalR 41 x chartPacked034Value323=0:=hrfin.symm.trans hz9
  let idx:ℕ→Fin 31:=fun j=> (![ 0,0,0,0,0,1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,0,15,16,17,18,0,19,20,21,0,22,23,0,0,24,25,0,0,26,27,28,29,30 ] : Fin 43→Fin 31) ⟨j%43,Nat.mod_lt _ (by decide)⟩
  have hxy (j:ℕ) (hj:j∈chartLost6Survivors):(z∘idx) j=x j:=by
    simp [chartLost6Survivors] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact secondResidual_rank_excluded_digits (biScalarLabels x) z hAI hrec (by decide) chartLost6Survivors idx x hxy 41 chartPacked034Value323 (by decide +kernel) hzero 1766847064778384329583297500742918515848253084309758268635728186609500160 (by decide +kernel)
#print axioms chartLost6_recover
#print axioms chartLost6_rank_excluded
end
end MultiplicationBudget.BReflection.QuarterRank
