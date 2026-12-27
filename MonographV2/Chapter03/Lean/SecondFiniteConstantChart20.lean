import SecondFiniteChart22Checks0
import SecondFiniteChart22Checks1
import SecondFiniteChart22Checks2
import SecondFiniteChartPacked031
import SecondFiniteChartPacked046
import SecondFiniteChartPacked054
import SecondFiniteChartPacked055
import SecondFiniteChartPacked056
import SecondFinitePivotCertificate
import SecondFiniteChartResidualDigits
import SecondFiniteBiChartScalarModel
namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def constantChart20Extra936:RP:=decodeRatChunks [(16,0x120000000e00000000000000000000000000000000000100000000008000004004000000000000000000010000002800000000000000000000000000000000000100000000008000004000000000000000004000090000000400000000000000000000000000000000000100000000004000108000000000000000000000240000000f0000000000000000000000000000000000010000000000400000c00400000000000000000001000000150000000000000000000000000000000000010000000000400000c000000000000000004000090000000400000000000000000000000000000000000100000000000000110000000000000000000000240000000f000000000000000000000000000000000001000000000000000140040000000000000000000100000015000000000000000000000000000000000001000000000000000140000000000000000040001b000000210000000000000000000000000000000000000000000000c000000000000000000000004000090000000400000000000000000000000000000000000000000000008000104000000000000000000000240000000f0000000000000000000000000000000000000000000000800000800400000000000000000009000000350000000000000000000000000000000000000000000000800000800000000000000000400009000000050000000000000000000000000000000000000000000000400010c000000000000000000000240000000e000000000000000000000000000000000000000000000040000100040000000000000000000900000034000000000000000000000000000000000000000000000040000100000000000000000040001b00000020000000000000000000000000000000000000000000000000000180000000000000000040),
  (16,0x40000000e00000000000000000000000000000000000400000000000000008004000000000000000000010000022400000000000000000000000000000000000400000000000000008000000000000000004000090000002100000000000000000000000000000000000300000000004000100000000000000000000000090000001c00000000000000000000000000000000000300000000004000004004000000000000000000030000032000000000000000000000000000000000000300000000004000004000000000000000004000090000002000000000000000000000000000000000000300000000000000108000000000000000000000090000001d0000000000000000000000000000000000030000000000000000c00400000000000000000003000003e10000000000000000000000000000000000030000000000000000c00000000000000000400003000000a100000000000000000000000000000000000200000000008000000000000000000000004000030000000800000000000000000000000000000000000200000000004000104000000000000000000000060000000f0000000000000000000000000000000000020000000000400000800400000000000000000003000000b90000000000000000000000000000000000020000000000400000800000000000000000400001000000030000000000000000000000000000000000020000000000000010c000000000000000000000080000000e00000000000000000000000000000000000200000000000000010004000000000000000000030000015e000000000000000000000000000000000002000000000000000100000000000000000040000900000009000000000000000000000000000000000001000000000080001000000000000000000000),
  (16,0x30000000200000000000000000000004000000000000000000000004000000000000000000000000000030000000300000000000000000000004000000000000000000000000000008000000000000000000000040000000600000000000000000000000100000000000100000000000000000004000000000000000000010000000400000000000000000000000100000000000100000000000000000000000000000000004000030000000200000000000000000000000100000000000000000000000000100000000000000000000000030000000500000000000000000000000100000000000000000000000000004004000000000000000000010000000500000000000000000000000000004000000100000000000000000000000000000000000000010000000200000000000000000000000000004000000000000000000000004000000000000000000000040000000200000000000000000000000000000100000000000000000000000004000000000000000000010000000500000000000000000000000000000100000000000000000000000000000000000000004000010000012000000000000000000000000000000000000600000000000000000000000000000000004000030000000800000000000000000000000000000000000500000000000000100000000000000000000000060000000f0000000000000000000000000000000000050000000000000000400400000000000000000001000002390000000000000000000000000000000000050000000000000000400000000000000000400001000000e1000000000000000000000000000000000004000000000040000000000000000000000040000100000005000000000000000000000000000000000004000000000000001040000000000000000000),
  (16,0x240000000e00000000000100000000000000000000000000000000004000004004000000000000000000030000000500000000000100000000000000000000000000000000004000004000000000000000004000090000000a0000000000010000000000000000000000000000000000000010800000000000000000000048000000470000000000010000000000000000000000000000000000000000c00400000000000000000003000000270000000000010000000000000000000000000000000000000000c000000000000000004000020000000300000000000000000100000000000000000200000000000000000004000000000000000000010000004800000000000000000100000000000000000200000000000000000000000000000000004000030000000800000000000000000100000000000000000100000000000000100000000000000000000000060000000f00000000000000000100000000000000000100000000000000004004000000000000000000010000003900000000000000000100000000000000000100000000000000004000000000000000004000060000000300000000000000000100000000000000000000000000004000000004000000000000000000030000000800000000000000000100000000000000000000000000004000000000000000000000004000030000000500000000000000000100000000000000000000000000000000104000000000000000000000040000000600000000000000000100000000000000000000000000000000008004000000000000000000030000001c000000000000000001000000000000000000000000000000000080000000000000000040000100000002000000000000000000000040000000000002000000000000000000000000000000000000),
  (8,0x100000080000000000001000000000000000000000003000000000000000000000000000000000040000300000004000000000001000000000000000000000002000000000000001000000000000000000000000c0000000f0000000000010000000000000000000000020000000000000000400400000000000000000001000000bd00000000000100000000000000000000000200000000000000004000000000000000004000030000000900000000000100000000000000000000000100000000000000104000000000000000000000060000000e000000000001000000000000000000000001000000000000000080040000000000000000000100000058000000000001000000000000000000000001000000000000000080000000000000000040000900000005000000000001000000000000000000000000000000000040001000000000000000000000)]
private theorem constantChart20LiteralEq0:chart22Val13=chartPacked031Value13:=by decide +kernel
private theorem constantChart20LiteralEq1:chartPacked054Value13=chartPacked031Value13:=by decide +kernel
private theorem constantChart20LiteralEq2:chartPacked055Value13=chartPacked031Value13:=by decide +kernel
private theorem constantChart20LiteralEq3:chart22Val210=chartPacked031Value210:=by decide +kernel
private theorem constantChart20LiteralEq4:chartPacked054Value281=chart22Val281:=by decide +kernel
private theorem constantChart20LiteralEq5:chartPacked055Value872=chartPacked054Value872:=by decide +kernel
private theorem constantChart20LiteralEq6:chartPacked055Value281=chart22Val281:=by decide +kernel
private theorem constantChart20LiteralEq7:chartPacked055Value874=chartPacked054Value874:=by decide +kernel
private theorem constantChart20LiteralEq8:chartPacked055Value753=chartPacked054Value753:=by decide +kernel
private theorem constantChart20LiteralEq9:chartPacked055Value12=chartPacked054Value12:=by decide +kernel
private theorem constantChart20LiteralEq10:chartPacked055Value875=chartPacked054Value875:=by decide +kernel
private theorem constantChart20LiteralEq11:chartPacked055Value877=chartPacked054Value877:=by decide +kernel
private theorem constantChart20LiteralEq12:chartPacked055Value756=chartPacked054Value756:=by decide +kernel
private theorem constantChart20LiteralEq13:chart22Val12=chartPacked054Value12:=by decide +kernel
private theorem constantChart20LiteralEq14:chartPacked046Value678=chartPacked054Value678:=by decide +kernel
private theorem constantChart20LiteralEq15:chartPacked046Value120=chart22Val120:=by decide +kernel
private theorem constantChart20LiteralEq16:chartPacked046Value727=chart22Val727:=by decide +kernel
private theorem constantChart20LiteralEq17:chartPacked054Value120=chart22Val120:=by decide +kernel
private theorem constantChart20LiteralEq18:chartPacked055Value120=chart22Val120:=by decide +kernel
private theorem constantChart20LiteralEq19:chartPacked054Value734=chartPacked046Value734:=by decide +kernel
private theorem constantChart20LiteralEq20:chartPacked054Value815=chart22Val815:=by decide +kernel
private theorem constantChart20LiteralEq21:chartPacked055Value815=chart22Val815:=by decide +kernel
private theorem constantChart20LiteralEq22:chartPacked046Value12=chartPacked054Value12:=by decide +kernel
private theorem constantChart20LiteralEq23:chartPacked055Value734=chartPacked046Value734:=by decide +kernel
private theorem constantChart20LiteralEq24:chartPacked054Value14=chartPacked031Value14:=by decide +kernel
private theorem constantChart20LiteralEq25:chartPacked055Value14=chartPacked031Value14:=by decide +kernel
private theorem constantChart20LiteralEq26:chartPacked056Value910=chartPacked055Value910:=by decide +kernel
private theorem constantChart20LiteralEq27:chartPacked056Value14=chartPacked031Value14:=by decide +kernel
private theorem constantChart20LiteralEq28:chartPacked056Value912=chartPacked055Value912:=by decide +kernel
private theorem constantChart20LiteralEq29:chartPacked056Value12=chartPacked054Value12:=by decide +kernel
private theorem constantChart20LiteralEq30:chartPacked056Value895=chartPacked055Value895:=by decide +kernel
private theorem constantChart20LiteralEq31:chartPacked056Value258=chart22Val258:=by decide +kernel
private theorem constantChart20LiteralEq32:chartPacked056Value914=chartPacked055Value914:=by decide +kernel
private theorem constantChart20LiteralEq33:chartPacked056Value916=chartPacked055Value916:=by decide +kernel
private theorem constantChart20LiteralEq34:chartPacked056Value901=chartPacked055Value901:=by decide +kernel
private theorem constantChart20LiteralEq35:chartPacked056Value50=chartPacked046Value50:=by decide +kernel
private theorem constantChart20LiteralEq36:chartPacked054Value748=chartPacked056Value748:=by decide +kernel
private theorem constantChart20LiteralEq37:chartPacked054Value814=chartPacked056Value814:=by decide +kernel
private theorem constantChart20Edge202_210_13_14 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value202=evalR 41 x chartPacked031Value210:=by
  let e:=chartPacked031Edges.get ⟨11,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value202-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value14 at H
  have hH:evalR 41 x chartPacked031Value202-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value14:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge798_802_13_803 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chart22Val798=evalR 41 x chart22Val802:=by
  have H:=chart22Edge1_sound x
  change evalR 41 x chart22Val798-evalR 41 x chart22Val802=evalR 41 x chart22Val13*evalR 41 x chart22Val803 at H
  have hH:evalR 41 x chart22Val798-evalR 41 x chart22Val802=evalR 41 x chartPacked031Value13*evalR 41 x chart22Val803:=by simpa only [constantChart20LiteralEq0] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge678_678_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value678:=by
  let e:=chartPacked054Edges.get ⟨27,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value678-evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value678-evalR 41 x chartPacked054Value678=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge799_804_13_805 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value799=evalR 41 x chartPacked054Value804:=by
  let e:=chartPacked054Edges.get ⟨28,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value799-evalR 41 x chartPacked054Value804=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value805 at H
  have hH:evalR 41 x chartPacked054Value799-evalR 41 x chartPacked054Value804=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value805:=by simpa only [constantChart20LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge867_872_13_873 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value867=evalR 41 x chartPacked054Value872:=by
  let e:=chartPacked054Edges.get ⟨130,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value867-evalR 41 x chartPacked054Value872=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value873 at H
  have hH:evalR 41 x chartPacked054Value867-evalR 41 x chartPacked054Value872=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value873:=by simpa only [constantChart20LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge868_874_13_22 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value868=evalR 41 x chartPacked054Value874:=by
  let e:=chartPacked054Edges.get ⟨131,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value868-evalR 41 x chartPacked054Value874=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value22 at H
  have hH:evalR 41 x chartPacked054Value868-evalR 41 x chartPacked054Value874=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value22:=by simpa only [constantChart20LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge753_753_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value753=evalR 41 x chartPacked054Value753:=by
  let e:=chartPacked054Edges.get ⟨132,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value753-evalR 41 x chartPacked054Value753=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value753-evalR 41 x chartPacked054Value753=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge869_875_13_876 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value869=evalR 41 x chartPacked054Value875:=by
  let e:=chartPacked054Edges.get ⟨133,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value869-evalR 41 x chartPacked054Value875=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value876 at H
  have hH:evalR 41 x chartPacked054Value869-evalR 41 x chartPacked054Value875=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value876:=by simpa only [constantChart20LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge870_877_13_878 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value870=evalR 41 x chartPacked054Value877:=by
  let e:=chartPacked054Edges.get ⟨134,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value870-evalR 41 x chartPacked054Value877=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value878 at H
  have hH:evalR 41 x chartPacked054Value870-evalR 41 x chartPacked054Value877=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value878:=by simpa only [constantChart20LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge756_756_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value756=evalR 41 x chartPacked054Value756:=by
  let e:=chartPacked054Edges.get ⟨135,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value756-evalR 41 x chartPacked054Value756=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value756-evalR 41 x chartPacked054Value756=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge871_879_13_880 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked055Value871=evalR 41 x chartPacked055Value879:=by
  let e:=chartPacked055Edges.get ⟨0,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value871-evalR 41 x chartPacked055Value879=evalR 41 x chartPacked055Value13*evalR 41 x chartPacked055Value880 at H
  have hH:evalR 41 x chartPacked055Value871-evalR 41 x chartPacked055Value879=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked055Value880:=by simpa only [constantChart20LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge210_107_281_107 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked031Value210=evalR 41 x chart22Val107:=by
  have H:=chart22Edge17_sound x
  change evalR 41 x chart22Val210-evalR 41 x chart22Val107=evalR 41 x chart22Val281*evalR 41 x chart22Val107 at H
  have hH:evalR 41 x chartPacked031Value210-evalR 41 x chart22Val107=evalR 41 x chart22Val281*evalR 41 x chart22Val107:=by simpa only [constantChart20LiteralEq3] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge802_727_281_727 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chart22Val802=evalR 41 x chart22Val727:=by
  have H:=chart22Edge18_sound x
  change evalR 41 x chart22Val802-evalR 41 x chart22Val727=evalR 41 x chart22Val281*evalR 41 x chart22Val727 at H
  have hH:evalR 41 x chart22Val802-evalR 41 x chart22Val727=evalR 41 x chart22Val281*evalR 41 x chart22Val727:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge678_678_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value678:=by
  let e:=chartPacked054Edges.get ⟨31,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value678-evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value281*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value678-evalR 41 x chartPacked054Value678=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq4] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge804_729_281_729 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value804=evalR 41 x chartPacked054Value729:=by
  let e:=chartPacked054Edges.get ⟨32,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value804-evalR 41 x chartPacked054Value729=evalR 41 x chartPacked054Value281*evalR 41 x chartPacked054Value729 at H
  have hH:evalR 41 x chartPacked054Value804-evalR 41 x chartPacked054Value729=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value729:=by simpa only [constantChart20LiteralEq4] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge872_109_281_109 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value872=evalR 41 x chartPacked055Value109:=by
  let e:=chartPacked055Edges.get ⟨1,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value872-evalR 41 x chartPacked055Value109=evalR 41 x chartPacked055Value281*evalR 41 x chartPacked055Value109 at H
  have hH:evalR 41 x chartPacked054Value872-evalR 41 x chartPacked055Value109=evalR 41 x chart22Val281*evalR 41 x chartPacked055Value109:=by simpa only [constantChart20LiteralEq5, constantChart20LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge874_881_281_111 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value874=evalR 41 x chartPacked055Value881:=by
  let e:=chartPacked055Edges.get ⟨2,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value874-evalR 41 x chartPacked055Value881=evalR 41 x chartPacked055Value281*evalR 41 x chartPacked055Value111 at H
  have hH:evalR 41 x chartPacked054Value874-evalR 41 x chartPacked055Value881=evalR 41 x chart22Val281*evalR 41 x chartPacked055Value111:=by simpa only [constantChart20LiteralEq7, constantChart20LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge753_753_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value753=evalR 41 x chartPacked054Value753:=by
  let e:=chartPacked055Edges.get ⟨3,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value753-evalR 41 x chartPacked055Value753=evalR 41 x chartPacked055Value281*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked054Value753-evalR 41 x chartPacked054Value753=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq8, constantChart20LiteralEq6, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge875_882_281_883 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value875=evalR 41 x chartPacked055Value882:=by
  let e:=chartPacked055Edges.get ⟨4,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value875-evalR 41 x chartPacked055Value882=evalR 41 x chartPacked055Value281*evalR 41 x chartPacked055Value883 at H
  have hH:evalR 41 x chartPacked054Value875-evalR 41 x chartPacked055Value882=evalR 41 x chart22Val281*evalR 41 x chartPacked055Value883:=by simpa only [constantChart20LiteralEq10, constantChart20LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge877_884_281_885 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value877=evalR 41 x chartPacked055Value884:=by
  let e:=chartPacked055Edges.get ⟨5,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value877-evalR 41 x chartPacked055Value884=evalR 41 x chartPacked055Value281*evalR 41 x chartPacked055Value885 at H
  have hH:evalR 41 x chartPacked054Value877-evalR 41 x chartPacked055Value884=evalR 41 x chart22Val281*evalR 41 x chartPacked055Value885:=by simpa only [constantChart20LiteralEq11, constantChart20LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge756_756_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value756=evalR 41 x chartPacked054Value756:=by
  let e:=chartPacked055Edges.get ⟨6,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value756-evalR 41 x chartPacked055Value756=evalR 41 x chartPacked055Value281*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked054Value756-evalR 41 x chartPacked054Value756=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq12, constantChart20LiteralEq6, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge879_886_281_887 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked055Value879=evalR 41 x chartPacked055Value886:=by
  let e:=chartPacked055Edges.get ⟨7,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value879-evalR 41 x chartPacked055Value886=evalR 41 x chartPacked055Value281*evalR 41 x chartPacked055Value887 at H
  have hH:evalR 41 x chartPacked055Value879-evalR 41 x chartPacked055Value886=evalR 41 x chart22Val281*evalR 41 x chartPacked055Value887:=by simpa only [constantChart20LiteralEq6] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge107_12_120_555 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chart22Val107=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge25_sound x
  change evalR 41 x chart22Val107-evalR 41 x chart22Val12=evalR 41 x chart22Val120*evalR 41 x chart22Val555 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val120*evalR 41 x chart22Val555:=by simpa only [constantChart20LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge727_727_120_12 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chart22Val727=evalR 41 x chart22Val727:=by
  have H:=chart22Edge26_sound x
  change evalR 41 x chart22Val727-evalR 41 x chart22Val727=evalR 41 x chart22Val120*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chart22Val727-evalR 41 x chart22Val727=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge678_734_120_727 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value678=evalR 41 x chartPacked046Value734:=by
  let e:=chartPacked046Edges.get ⟨36,by decide⟩
  have H:=chartPacked046_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked046Value678-evalR 41 x chartPacked046Value734=evalR 41 x chartPacked046Value120*evalR 41 x chartPacked046Value727 at H
  have hH:evalR 41 x chartPacked054Value678-evalR 41 x chartPacked046Value734=evalR 41 x chart22Val120*evalR 41 x chart22Val727:=by simpa only [constantChart20LiteralEq14, constantChart20LiteralEq15, constantChart20LiteralEq16] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge729_810_120_811 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value729=evalR 41 x chartPacked054Value810:=by
  let e:=chartPacked054Edges.get ⟨35,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value729-evalR 41 x chartPacked054Value810=evalR 41 x chartPacked054Value120*evalR 41 x chartPacked054Value811 at H
  have hH:evalR 41 x chartPacked054Value729-evalR 41 x chartPacked054Value810=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value811:=by simpa only [constantChart20LiteralEq17] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge109_888_120_557 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked055Value109=evalR 41 x chartPacked055Value888:=by
  let e:=chartPacked055Edges.get ⟨8,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value109-evalR 41 x chartPacked055Value888=evalR 41 x chartPacked055Value120*evalR 41 x chartPacked055Value557 at H
  have hH:evalR 41 x chartPacked055Value109-evalR 41 x chartPacked055Value888=evalR 41 x chart22Val120*evalR 41 x chartPacked055Value557:=by simpa only [constantChart20LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge881_881_120_12 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked055Value881=evalR 41 x chartPacked055Value881:=by
  let e:=chartPacked055Edges.get ⟨9,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value881-evalR 41 x chartPacked055Value881=evalR 41 x chartPacked055Value120*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked055Value881-evalR 41 x chartPacked055Value881=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq18, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge753_889_120_111 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value753=evalR 41 x chartPacked055Value889:=by
  let e:=chartPacked055Edges.get ⟨10,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value753-evalR 41 x chartPacked055Value889=evalR 41 x chartPacked055Value120*evalR 41 x chartPacked055Value111 at H
  have hH:evalR 41 x chartPacked054Value753-evalR 41 x chartPacked055Value889=evalR 41 x chart22Val120*evalR 41 x chartPacked055Value111:=by simpa only [constantChart20LiteralEq8, constantChart20LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge882_890_120_891 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked055Value882=evalR 41 x chartPacked055Value890:=by
  let e:=chartPacked055Edges.get ⟨11,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value882-evalR 41 x chartPacked055Value890=evalR 41 x chartPacked055Value120*evalR 41 x chartPacked055Value891 at H
  have hH:evalR 41 x chartPacked055Value882-evalR 41 x chartPacked055Value890=evalR 41 x chart22Val120*evalR 41 x chartPacked055Value891:=by simpa only [constantChart20LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge884_884_120_12 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked055Value884=evalR 41 x chartPacked055Value884:=by
  let e:=chartPacked055Edges.get ⟨12,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value884-evalR 41 x chartPacked055Value884=evalR 41 x chartPacked055Value120*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked055Value884-evalR 41 x chartPacked055Value884=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq18, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge756_892_120_885 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value756=evalR 41 x chartPacked055Value892:=by
  let e:=chartPacked055Edges.get ⟨13,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value756-evalR 41 x chartPacked055Value892=evalR 41 x chartPacked055Value120*evalR 41 x chartPacked055Value885 at H
  have hH:evalR 41 x chartPacked054Value756-evalR 41 x chartPacked055Value892=evalR 41 x chart22Val120*evalR 41 x chartPacked055Value885:=by simpa only [constantChart20LiteralEq12, constantChart20LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge886_893_120_894 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked055Value886=evalR 41 x chartPacked055Value893:=by
  let e:=chartPacked055Edges.get ⟨14,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value886-evalR 41 x chartPacked055Value893=evalR 41 x chartPacked055Value120*evalR 41 x chartPacked055Value894 at H
  have hH:evalR 41 x chartPacked055Value886-evalR 41 x chartPacked055Value893=evalR 41 x chart22Val120*evalR 41 x chartPacked055Value894:=by simpa only [constantChart20LiteralEq18] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge12_12_815_12 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge33_sound x
  change evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val815*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge727_12_815_258 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chart22Val727=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge34_sound x
  change evalR 41 x chart22Val727-evalR 41 x chart22Val12=evalR 41 x chart22Val815*evalR 41 x chart22Val258 at H
  have hH:evalR 41 x chart22Val727-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val815*evalR 41 x chart22Val258:=by simpa only [constantChart20LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge734_734_815_12 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked046Value734=evalR 41 x chartPacked046Value734:=by
  let e:=chartPacked054Edges.get ⟨37,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value734-evalR 41 x chartPacked054Value734=evalR 41 x chartPacked054Value815*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked046Value734-evalR 41 x chartPacked046Value734=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq19, constantChart20LiteralEq20] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge810_816_815_817 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked054Value810=evalR 41 x chartPacked054Value816:=by
  let e:=chartPacked054Edges.get ⟨38,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value810-evalR 41 x chartPacked054Value816=evalR 41 x chartPacked054Value815*evalR 41 x chartPacked054Value817 at H
  have hH:evalR 41 x chartPacked054Value810-evalR 41 x chartPacked054Value816=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value817:=by simpa only [constantChart20LiteralEq20] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge888_888_815_12 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked055Value888=evalR 41 x chartPacked055Value888:=by
  let e:=chartPacked055Edges.get ⟨15,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value888-evalR 41 x chartPacked055Value888=evalR 41 x chartPacked055Value815*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked055Value888-evalR 41 x chartPacked055Value888=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq21, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge881_895_815_896 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked055Value881=evalR 41 x chartPacked055Value895:=by
  let e:=chartPacked055Edges.get ⟨16,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value881-evalR 41 x chartPacked055Value895=evalR 41 x chartPacked055Value815*evalR 41 x chartPacked055Value896 at H
  have hH:evalR 41 x chartPacked055Value881-evalR 41 x chartPacked055Value895=evalR 41 x chart22Val815*evalR 41 x chartPacked055Value896:=by simpa only [constantChart20LiteralEq21] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge889_897_815_898 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked055Value889=evalR 41 x chartPacked055Value897:=by
  let e:=chartPacked055Edges.get ⟨17,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value889-evalR 41 x chartPacked055Value897=evalR 41 x chartPacked055Value815*evalR 41 x chartPacked055Value898 at H
  have hH:evalR 41 x chartPacked055Value889-evalR 41 x chartPacked055Value897=evalR 41 x chart22Val815*evalR 41 x chartPacked055Value898:=by simpa only [constantChart20LiteralEq21] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge890_899_815_900 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked055Value890=evalR 41 x chartPacked055Value899:=by
  let e:=chartPacked055Edges.get ⟨18,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value890-evalR 41 x chartPacked055Value899=evalR 41 x chartPacked055Value815*evalR 41 x chartPacked055Value900 at H
  have hH:evalR 41 x chartPacked055Value890-evalR 41 x chartPacked055Value899=evalR 41 x chart22Val815*evalR 41 x chartPacked055Value900:=by simpa only [constantChart20LiteralEq21] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge884_901_815_902 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked055Value884=evalR 41 x chartPacked055Value901:=by
  let e:=chartPacked055Edges.get ⟨19,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value884-evalR 41 x chartPacked055Value901=evalR 41 x chartPacked055Value815*evalR 41 x chartPacked055Value902 at H
  have hH:evalR 41 x chartPacked055Value884-evalR 41 x chartPacked055Value901=evalR 41 x chart22Val815*evalR 41 x chartPacked055Value902:=by simpa only [constantChart20LiteralEq21] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge892_903_815_904 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked055Value892=evalR 41 x chartPacked055Value903:=by
  let e:=chartPacked055Edges.get ⟨20,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value892-evalR 41 x chartPacked055Value903=evalR 41 x chartPacked055Value815*evalR 41 x chartPacked055Value904 at H
  have hH:evalR 41 x chartPacked055Value892-evalR 41 x chartPacked055Value903=evalR 41 x chart22Val815*evalR 41 x chartPacked055Value904:=by simpa only [constantChart20LiteralEq21] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge893_905_815_906 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked055Value893=evalR 41 x chartPacked055Value905:=by
  let e:=chartPacked055Edges.get ⟨21,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value893-evalR 41 x chartPacked055Value905=evalR 41 x chartPacked055Value815*evalR 41 x chartPacked055Value906 at H
  have hH:evalR 41 x chartPacked055Value893-evalR 41 x chartPacked055Value905=evalR 41 x chart22Val815*evalR 41 x chartPacked055Value906:=by simpa only [constantChart20LiteralEq21] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge12_12_734_12 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked046Edges.get ⟨67,by decide⟩
  have H:=chartPacked046_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked046Value12-evalR 41 x chartPacked046Value12=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked046Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq22] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge734_12_734_50 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked046Value734=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked046Edges.get ⟨68,by decide⟩
  have H:=chartPacked046_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked046Value734-evalR 41 x chartPacked046Value12=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked046Value50 at H
  have hH:evalR 41 x chartPacked046Value734-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked046Value50:=by simpa only [constantChart20LiteralEq22] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge816_816_734_12 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked054Value816=evalR 41 x chartPacked054Value816:=by
  let e:=chartPacked054Edges.get ⟨41,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value816-evalR 41 x chartPacked054Value816=evalR 41 x chartPacked054Value734*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value816-evalR 41 x chartPacked054Value816=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq19] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge888_12_734_295 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked055Value888=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked055Edges.get ⟨22,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value888-evalR 41 x chartPacked055Value12=evalR 41 x chartPacked055Value734*evalR 41 x chartPacked055Value295 at H
  have hH:evalR 41 x chartPacked055Value888-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked055Value295:=by simpa only [constantChart20LiteralEq9, constantChart20LiteralEq23] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge895_895_734_12 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked055Value895=evalR 41 x chartPacked055Value895:=by
  let e:=chartPacked055Edges.get ⟨23,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value895-evalR 41 x chartPacked055Value895=evalR 41 x chartPacked055Value734*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked055Value895-evalR 41 x chartPacked055Value895=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq23, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge897_907_734_908 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked055Value897=evalR 41 x chartPacked055Value907:=by
  let e:=chartPacked055Edges.get ⟨24,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value897-evalR 41 x chartPacked055Value907=evalR 41 x chartPacked055Value734*evalR 41 x chartPacked055Value908 at H
  have hH:evalR 41 x chartPacked055Value897-evalR 41 x chartPacked055Value907=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked055Value908:=by simpa only [constantChart20LiteralEq23] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge899_909_734_551 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked055Value899=evalR 41 x chartPacked055Value909:=by
  let e:=chartPacked055Edges.get ⟨25,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value899-evalR 41 x chartPacked055Value909=evalR 41 x chartPacked055Value734*evalR 41 x chartPacked055Value551 at H
  have hH:evalR 41 x chartPacked055Value899-evalR 41 x chartPacked055Value909=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked055Value551:=by simpa only [constantChart20LiteralEq23] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge901_901_734_12 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked055Value901=evalR 41 x chartPacked055Value901:=by
  let e:=chartPacked055Edges.get ⟨26,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value901-evalR 41 x chartPacked055Value901=evalR 41 x chartPacked055Value734*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked055Value901-evalR 41 x chartPacked055Value901=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq23, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge903_910_734_911 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked055Value903=evalR 41 x chartPacked055Value910:=by
  let e:=chartPacked055Edges.get ⟨27,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value903-evalR 41 x chartPacked055Value910=evalR 41 x chartPacked055Value734*evalR 41 x chartPacked055Value911 at H
  have hH:evalR 41 x chartPacked055Value903-evalR 41 x chartPacked055Value910=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked055Value911:=by simpa only [constantChart20LiteralEq23] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge905_912_734_913 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):evalR 41 x chartPacked055Value905=evalR 41 x chartPacked055Value912:=by
  let e:=chartPacked055Edges.get ⟨28,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value905-evalR 41 x chartPacked055Value912=evalR 41 x chartPacked055Value734*evalR 41 x chartPacked055Value913 at H
  have hH:evalR 41 x chartPacked055Value905-evalR 41 x chartPacked055Value912=evalR 41 x chartPacked046Value734*evalR 41 x chartPacked055Value913:=by simpa only [constantChart20LiteralEq23] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge12_12_14_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨44,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value14*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq24] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge816_12_14_549 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked054Value816=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨45,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value816-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value14*evalR 41 x chartPacked054Value549 at H
  have hH:evalR 41 x chartPacked054Value816-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked054Value549:=by simpa only [constantChart20LiteralEq24] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge895_895_14_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked055Value895=evalR 41 x chartPacked055Value895:=by
  let e:=chartPacked055Edges.get ⟨29,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value895-evalR 41 x chartPacked055Value895=evalR 41 x chartPacked055Value14*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked055Value895-evalR 41 x chartPacked055Value895=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq25, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge907_914_14_915 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked055Value907=evalR 41 x chartPacked055Value914:=by
  let e:=chartPacked055Edges.get ⟨30,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value907-evalR 41 x chartPacked055Value914=evalR 41 x chartPacked055Value14*evalR 41 x chartPacked055Value915 at H
  have hH:evalR 41 x chartPacked055Value907-evalR 41 x chartPacked055Value914=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked055Value915:=by simpa only [constantChart20LiteralEq25] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge909_916_14_917 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked055Value909=evalR 41 x chartPacked055Value916:=by
  let e:=chartPacked055Edges.get ⟨31,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value909-evalR 41 x chartPacked055Value916=evalR 41 x chartPacked055Value14*evalR 41 x chartPacked055Value917 at H
  have hH:evalR 41 x chartPacked055Value909-evalR 41 x chartPacked055Value916=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked055Value917:=by simpa only [constantChart20LiteralEq25] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge901_901_14_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked055Value901=evalR 41 x chartPacked055Value901:=by
  let e:=chartPacked055Edges.get ⟨32,by decide⟩
  have H:=chartPacked055_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked055Value901-evalR 41 x chartPacked055Value901=evalR 41 x chartPacked055Value14*evalR 41 x chartPacked055Value12 at H
  have hH:evalR 41 x chartPacked055Value901-evalR 41 x chartPacked055Value901=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq25, constantChart20LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge910_918_14_919 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked055Value910=evalR 41 x chartPacked056Value918:=by
  let e:=chartPacked056Edges.get ⟨0,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value910-evalR 41 x chartPacked056Value918=evalR 41 x chartPacked056Value14*evalR 41 x chartPacked056Value919 at H
  have hH:evalR 41 x chartPacked055Value910-evalR 41 x chartPacked056Value918=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked056Value919:=by simpa only [constantChart20LiteralEq26, constantChart20LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge912_920_14_921 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked055Value912=evalR 41 x chartPacked056Value920:=by
  let e:=chartPacked056Edges.get ⟨1,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value912-evalR 41 x chartPacked056Value920=evalR 41 x chartPacked056Value14*evalR 41 x chartPacked056Value921 at H
  have hH:evalR 41 x chartPacked055Value912-evalR 41 x chartPacked056Value920=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked056Value921:=by simpa only [constantChart20LiteralEq28, constantChart20LiteralEq27] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge12_12_923_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked056Edges.get ⟨2,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value12-evalR 41 x chartPacked056Value12=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge895_12_923_258 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked055Value895=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked056Edges.get ⟨3,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value895-evalR 41 x chartPacked056Value12=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value258 at H
  have hH:evalR 41 x chartPacked055Value895-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked056Value923*evalR 41 x chart22Val258:=by simpa only [constantChart20LiteralEq30, constantChart20LiteralEq29, constantChart20LiteralEq31] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge914_914_923_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked055Value914=evalR 41 x chartPacked055Value914:=by
  let e:=chartPacked056Edges.get ⟨4,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value914-evalR 41 x chartPacked056Value914=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked055Value914-evalR 41 x chartPacked055Value914=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq32, constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge916_924_923_925 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked055Value916=evalR 41 x chartPacked056Value924:=by
  let e:=chartPacked056Edges.get ⟨5,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value916-evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value925 at H
  have hH:evalR 41 x chartPacked055Value916-evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value925:=by simpa only [constantChart20LiteralEq33] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge901_926_923_260 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked055Value901=evalR 41 x chartPacked056Value926:=by
  let e:=chartPacked056Edges.get ⟨6,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value901-evalR 41 x chartPacked056Value926=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value260 at H
  have hH:evalR 41 x chartPacked055Value901-evalR 41 x chartPacked056Value926=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value260:=by simpa only [constantChart20LiteralEq34] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge918_918_923_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked056Value918=evalR 41 x chartPacked056Value918:=by
  let e:=chartPacked056Edges.get ⟨7,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value918-evalR 41 x chartPacked056Value918=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value918-evalR 41 x chartPacked056Value918=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge920_927_923_928 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked056Value920=evalR 41 x chartPacked056Value927:=by
  let e:=chartPacked056Edges.get ⟨8,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value920-evalR 41 x chartPacked056Value927=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value928 at H
  have hH:evalR 41 x chartPacked056Value920-evalR 41 x chartPacked056Value927=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value928:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge12_12_930_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked056Edges.get ⟨9,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value12-evalR 41 x chartPacked056Value12=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge914_12_930_258 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked055Value914=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked056Edges.get ⟨10,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value914-evalR 41 x chartPacked056Value12=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value258 at H
  have hH:evalR 41 x chartPacked055Value914-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked056Value930*evalR 41 x chart22Val258:=by simpa only [constantChart20LiteralEq32, constantChart20LiteralEq29, constantChart20LiteralEq31] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge924_924_930_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value924:=by
  let e:=chartPacked056Edges.get ⟨11,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value924-evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value924-evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge926_926_930_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked056Value926=evalR 41 x chartPacked056Value926:=by
  let e:=chartPacked056Edges.get ⟨12,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value926-evalR 41 x chartPacked056Value926=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value926-evalR 41 x chartPacked056Value926=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge918_931_930_260 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked056Value918=evalR 41 x chartPacked056Value931:=by
  let e:=chartPacked056Edges.get ⟨13,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value918-evalR 41 x chartPacked056Value931=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value260 at H
  have hH:evalR 41 x chartPacked056Value918-evalR 41 x chartPacked056Value931=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value260:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge927_932_930_933 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked056Value927=evalR 41 x chartPacked056Value932:=by
  let e:=chartPacked056Edges.get ⟨14,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value927-evalR 41 x chartPacked056Value932=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value933 at H
  have hH:evalR 41 x chartPacked056Value927-evalR 41 x chartPacked056Value932=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value933:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge12_12_926_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked056Edges.get ⟨15,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value12-evalR 41 x chartPacked056Value12=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge924_924_926_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value924:=by
  let e:=chartPacked056Edges.get ⟨16,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value924-evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value924-evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge926_12_926_50 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value926=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked056Edges.get ⟨17,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value926-evalR 41 x chartPacked056Value12=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value50 at H
  have hH:evalR 41 x chartPacked056Value926-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked046Value50:=by simpa only [constantChart20LiteralEq29, constantChart20LiteralEq35] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge931_931_926_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value931=evalR 41 x chartPacked056Value931:=by
  let e:=chartPacked056Edges.get ⟨18,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value931-evalR 41 x chartPacked056Value931=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value931-evalR 41 x chartPacked056Value931=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge932_935_926_119 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value932=evalR 41 x chartPacked056Value935:=by
  let e:=chartPacked056Edges.get ⟨19,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value932-evalR 41 x chartPacked056Value935=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value119 at H
  have hH:evalR 41 x chartPacked056Value932-evalR 41 x chartPacked056Value935=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value119:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge12_12_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked056Edges.get ⟨20,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value12-evalR 41 x chartPacked056Value12=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge924_924_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value924:=by
  let e:=chartPacked056Edges.get ⟨21,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value924-evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value924-evalR 41 x chartPacked056Value924=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge931_12_931_50 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value931=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked056Edges.get ⟨22,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value931-evalR 41 x chartPacked056Value12=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value50 at H
  have hH:evalR 41 x chartPacked056Value931-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked046Value50:=by simpa only [constantChart20LiteralEq29, constantChart20LiteralEq35] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge935_935_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value935=evalR 41 x chartPacked056Value935:=by
  let e:=chartPacked056Edges.get ⟨23,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value935-evalR 41 x chartPacked056Value935=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value935-evalR 41 x chartPacked056Value935=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge934_934_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value934=evalR 41 x chartPacked056Value934:=by
  let e:=chartPacked056Edges.get ⟨24,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value934-evalR 41 x chartPacked056Value934=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value934-evalR 41 x chartPacked056Value934=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge929_929_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value929=evalR 41 x chartPacked056Value929:=by
  let e:=chartPacked056Edges.get ⟨25,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value929-evalR 41 x chartPacked056Value929=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value929-evalR 41 x chartPacked056Value929=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge929_929_926_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value929=evalR 41 x chartPacked056Value929:=by
  let e:=chartPacked056Edges.get ⟨26,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value929-evalR 41 x chartPacked056Value929=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value929-evalR 41 x chartPacked056Value929=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge922_922_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value922:=by
  let e:=chartPacked056Edges.get ⟨27,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value922-evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value922-evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge922_922_926_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value922:=by
  let e:=chartPacked056Edges.get ⟨28,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value922-evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value922-evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge922_922_930_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value922:=by
  let e:=chartPacked056Edges.get ⟨29,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value922-evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value922-evalR 41 x chartPacked056Value922=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge818_818_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value818:=by
  let e:=chartPacked056Edges.get ⟨30,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value818-evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value818-evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge818_818_926_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value818:=by
  let e:=chartPacked056Edges.get ⟨31,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value818-evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value818-evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge818_818_930_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value818:=by
  let e:=chartPacked056Edges.get ⟨32,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value818-evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value818-evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge818_818_923_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value818:=by
  let e:=chartPacked056Edges.get ⟨33,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value818-evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value818-evalR 41 x chartPacked056Value818=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge748_748_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value748:=by
  let e:=chartPacked056Edges.get ⟨34,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value748-evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value748-evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge748_748_926_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value748:=by
  let e:=chartPacked056Edges.get ⟨35,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value748-evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value748-evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge748_748_930_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value748:=by
  let e:=chartPacked056Edges.get ⟨36,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value748-evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value748-evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge748_748_923_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value748:=by
  let e:=chartPacked056Edges.get ⟨37,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value748-evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value748-evalR 41 x chartPacked056Value748=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge748_820_14_821 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked056Value748=evalR 41 x chartPacked054Value820:=by
  let e:=chartPacked054Edges.get ⟨49,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value748-evalR 41 x chartPacked054Value820=evalR 41 x chartPacked054Value14*evalR 41 x chartPacked054Value821 at H
  have hH:evalR 41 x chartPacked056Value748-evalR 41 x chartPacked054Value820=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked054Value821:=by simpa only [constantChart20LiteralEq36, constantChart20LiteralEq24] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge814_814_931_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value814:=by
  let e:=chartPacked056Edges.get ⟨38,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value931*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge814_814_926_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value814:=by
  let e:=chartPacked056Edges.get ⟨39,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value926*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge814_814_930_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value814:=by
  let e:=chartPacked056Edges.get ⟨40,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value930*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge814_814_923_12 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value814:=by
  let e:=chartPacked056Edges.get ⟨41,by decide⟩
  have H:=chartPacked056_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked056Value12 at H
  have hH:evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value923*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq29] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge814_814_14_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value814:=by
  let e:=chartPacked054Edges.get ⟨50,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value14*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked031Value14*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq37, constantChart20LiteralEq24] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge814_814_822_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value822=0):evalR 41 x chartPacked056Value814=evalR 41 x chartPacked056Value814:=by
  let e:=chartPacked054Edges.get ⟨51,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value822*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked056Value814-evalR 41 x chartPacked056Value814=evalR 41 x chartPacked054Value822*evalR 41 x chartPacked054Value12:=by simpa only [constantChart20LiteralEq37] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart20Edge12_12_822_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value822=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨52,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value822*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value822*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
def constantChart20Rows0:List RP:=[chartPacked031Value202,chart22Val798,chartPacked054Value678,chartPacked054Value799,chartPacked054Value867,chartPacked054Value868,chartPacked054Value753,chartPacked054Value869,chartPacked054Value870,chartPacked054Value756,chartPacked055Value871]
def constantChart20Rows1:List RP:=[chartPacked031Value210,chart22Val802,chartPacked054Value678,chartPacked054Value804,chartPacked054Value872,chartPacked054Value874,chartPacked054Value753,chartPacked054Value875,chartPacked054Value877,chartPacked054Value756,chartPacked055Value879]
private theorem constantChart20Step0 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):constantChart20Rows0.map (evalR 41 x)=constantChart20Rows1.map (evalR 41 x):=by
  simp only [constantChart20Rows0,constantChart20Rows1,List.map_cons,List.map_nil]
  rw [constantChart20Edge202_210_13_14 x hd]
  rw [constantChart20Edge798_802_13_803 x hd]
  rw [constantChart20Edge799_804_13_805 x hd]
  rw [constantChart20Edge867_872_13_873 x hd]
  rw [constantChart20Edge868_874_13_22 x hd]
  rw [constantChart20Edge869_875_13_876 x hd]
  rw [constantChart20Edge870_877_13_878 x hd]
  rw [constantChart20Edge871_879_13_880 x hd]
def constantChart20Rows2:List RP:=[chart22Val107,chart22Val727,chartPacked054Value678,chartPacked054Value729,chartPacked055Value109,chartPacked055Value881,chartPacked054Value753,chartPacked055Value882,chartPacked055Value884,chartPacked054Value756,chartPacked055Value886]
private theorem constantChart20Step1 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):constantChart20Rows1.map (evalR 41 x)=constantChart20Rows2.map (evalR 41 x):=by
  simp only [constantChart20Rows1,constantChart20Rows2,List.map_cons,List.map_nil]
  rw [constantChart20Edge210_107_281_107 x hd]
  rw [constantChart20Edge802_727_281_727 x hd]
  rw [constantChart20Edge804_729_281_729 x hd]
  rw [constantChart20Edge872_109_281_109 x hd]
  rw [constantChart20Edge874_881_281_111 x hd]
  rw [constantChart20Edge875_882_281_883 x hd]
  rw [constantChart20Edge877_884_281_885 x hd]
  rw [constantChart20Edge879_886_281_887 x hd]
def constantChart20Rows3:List RP:=[chartPacked054Value12,chart22Val727,chartPacked046Value734,chartPacked054Value810,chartPacked055Value888,chartPacked055Value881,chartPacked055Value889,chartPacked055Value890,chartPacked055Value884,chartPacked055Value892,chartPacked055Value893]
private theorem constantChart20Step2 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):constantChart20Rows2.map (evalR 41 x)=constantChart20Rows3.map (evalR 41 x):=by
  simp only [constantChart20Rows2,constantChart20Rows3,List.map_cons,List.map_nil]
  rw [constantChart20Edge107_12_120_555 x hd]
  rw [constantChart20Edge678_734_120_727 x hd]
  rw [constantChart20Edge729_810_120_811 x hd]
  rw [constantChart20Edge109_888_120_557 x hd]
  rw [constantChart20Edge753_889_120_111 x hd]
  rw [constantChart20Edge882_890_120_891 x hd]
  rw [constantChart20Edge756_892_120_885 x hd]
  rw [constantChart20Edge886_893_120_894 x hd]
def constantChart20Rows4:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked046Value734,chartPacked054Value816,chartPacked055Value888,chartPacked055Value895,chartPacked055Value897,chartPacked055Value899,chartPacked055Value901,chartPacked055Value903,chartPacked055Value905]
private theorem constantChart20Step3 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):constantChart20Rows3.map (evalR 41 x)=constantChart20Rows4.map (evalR 41 x):=by
  simp only [constantChart20Rows3,constantChart20Rows4,List.map_cons,List.map_nil]
  rw [constantChart20Edge727_12_815_258 x hd]
  rw [constantChart20Edge810_816_815_817 x hd]
  rw [constantChart20Edge881_895_815_896 x hd]
  rw [constantChart20Edge889_897_815_898 x hd]
  rw [constantChart20Edge890_899_815_900 x hd]
  rw [constantChart20Edge884_901_815_902 x hd]
  rw [constantChart20Edge892_903_815_904 x hd]
  rw [constantChart20Edge893_905_815_906 x hd]
def constantChart20Rows5:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value816,chartPacked054Value12,chartPacked055Value895,chartPacked055Value907,chartPacked055Value909,chartPacked055Value901,chartPacked055Value910,chartPacked055Value912]
private theorem constantChart20Step4 (x:ℕ→E) (hd:evalR 41 x chartPacked046Value734=0):constantChart20Rows4.map (evalR 41 x)=constantChart20Rows5.map (evalR 41 x):=by
  simp only [constantChart20Rows4,constantChart20Rows5,List.map_cons,List.map_nil]
  rw [constantChart20Edge734_12_734_50 x hd]
  rw [constantChart20Edge888_12_734_295 x hd]
  rw [constantChart20Edge897_907_734_908 x hd]
  rw [constantChart20Edge899_909_734_551 x hd]
  rw [constantChart20Edge903_910_734_911 x hd]
  rw [constantChart20Edge905_912_734_913 x hd]
def constantChart20Rows6:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked055Value895,chartPacked055Value914,chartPacked055Value916,chartPacked055Value901,chartPacked056Value918,chartPacked056Value920]
private theorem constantChart20Step5 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value14=0):constantChart20Rows5.map (evalR 41 x)=constantChart20Rows6.map (evalR 41 x):=by
  simp only [constantChart20Rows5,constantChart20Rows6,List.map_cons,List.map_nil]
  rw [constantChart20Edge816_12_14_549 x hd]
  rw [constantChart20Edge907_914_14_915 x hd]
  rw [constantChart20Edge909_916_14_917 x hd]
  rw [constantChart20Edge910_918_14_919 x hd]
  rw [constantChart20Edge912_920_14_921 x hd]
def constantChart20Rows7:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked055Value914,chartPacked056Value924,chartPacked056Value926,chartPacked056Value918,chartPacked056Value927]
private theorem constantChart20Step6 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value923=0):constantChart20Rows6.map (evalR 41 x)=constantChart20Rows7.map (evalR 41 x):=by
  simp only [constantChart20Rows6,constantChart20Rows7,List.map_cons,List.map_nil]
  rw [constantChart20Edge895_12_923_258 x hd]
  rw [constantChart20Edge916_924_923_925 x hd]
  rw [constantChart20Edge901_926_923_260 x hd]
  rw [constantChart20Edge920_927_923_928 x hd]
def constantChart20Rows8:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked056Value924,chartPacked056Value926,chartPacked056Value931,chartPacked056Value932]
private theorem constantChart20Step7 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value930=0):constantChart20Rows7.map (evalR 41 x)=constantChart20Rows8.map (evalR 41 x):=by
  simp only [constantChart20Rows7,constantChart20Rows8,List.map_cons,List.map_nil]
  rw [constantChart20Edge914_12_930_258 x hd]
  rw [constantChart20Edge918_931_930_260 x hd]
  rw [constantChart20Edge927_932_930_933 x hd]
def constantChart20Rows9:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked056Value924,chartPacked054Value12,chartPacked056Value931,chartPacked056Value935]
private theorem constantChart20Step8 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value926=0):constantChart20Rows8.map (evalR 41 x)=constantChart20Rows9.map (evalR 41 x):=by
  simp only [constantChart20Rows8,constantChart20Rows9,List.map_cons,List.map_nil]
  rw [constantChart20Edge926_12_926_50 x hd]
  rw [constantChart20Edge932_935_926_119 x hd]
def constantChart20Rows10:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked056Value924,chartPacked054Value12,chartPacked054Value12,chartPacked056Value935]
private theorem constantChart20Step9 (x:ℕ→E) (hd:evalR 41 x chartPacked056Value931=0):constantChart20Rows9.map (evalR 41 x)=constantChart20Rows10.map (evalR 41 x):=by
  simp only [constantChart20Rows9,constantChart20Rows10,List.map_cons,List.map_nil]
  rw [constantChart20Edge931_12_931_50 x hd]
theorem constantChart20_recover (x:ℕ→E) (hinit0:x 0=0) (hinit2:x 2=1)
    (hz0:evalR 41 x chartPacked031Value202=0) (hz1:evalR 41 x chart22Val798=0) (hz2:evalR 41 x chartPacked054Value678=0) (hz3:evalR 41 x chartPacked054Value799=0) (hz5:evalR 41 x chartPacked054Value868=0) (hz6:evalR 41 x chartPacked054Value753=0) (hz8:evalR 41 x chartPacked054Value870=0) (hz9:evalR 41 x chartPacked054Value756=0):
    x 25=evalR 41 x constantChart20Extra936 ∧
    x 6=evalR 41 x chartPacked056Value934 ∧
    x 9=evalR 41 x chartPacked056Value929 ∧
    x 8=evalR 41 x chartPacked056Value922 ∧
    x 19=evalR 41 x chartPacked056Value818 ∧
    x 37=evalR 41 x chartPacked054Value820 ∧
    x 5=evalR 41 x chartPacked056Value814 ∧
    x 3=evalR 41 x chartPacked054Value12:=by
  have H0 : constantChart20Rows0.map (evalR 41 x)=constantChart20Rows0.map (evalR 41 x):=rfl
  have d0:=secondChartDivisorCheck_sound 41 0 (by decide) x chartPacked054Value12 chartPacked031Value13 (by decide +kernel)
  rw [hinit0,show evalR 41 x chartPacked054Value12=0 from rfl,sub_zero] at d0
  have H1:=H0.trans (constantChart20Step0 x d0)
  have d1:=secondChartDivisorCheck_sound 41 2 (by decide) x chartPacked046Value50 chart22Val281 (by decide +kernel)
  have hone1:evalR 41 x chartPacked046Value50=1:=by
    rw [show chartPacked046Value50=[(0,1)] from by decide +kernel]
    simp [evalR,MultiplicationBudget.BReflection.TransferBase64.evalMKey_zero]
  rw [hinit2,hone1,sub_self] at d1
  have H2:=H1.trans (constantChart20Step1 x d1)
  have hr2:=congrArg (fun a:List E=>a.getD 0 0) H2
  change evalR 41 x chartPacked031Value202=evalR 41 x chart22Val107 at hr2
  have hrow2:evalR 41 x chart22Val107=0:=hr2.symm.trans hz0
  obtain ⟨P3,d2⟩:=secondChartPivotCheck_sound 41 3 (by decide) x (2/3) chart22Val107 chartPacked054Value12 chart22Val120 (by decide +kernel) hrow2
  have H3:=H2.trans (constantChart20Step2 x d2)
  have hr3:=congrArg (fun a:List E=>a.getD 1 0) H3
  change evalR 41 x chart22Val798=evalR 41 x chart22Val727 at hr3
  have hrow3:evalR 41 x chart22Val727=0:=hr3.symm.trans hz1
  obtain ⟨P5,d3⟩:=secondChartPivotCheck_sound 41 5 (by decide) x (2/1) chart22Val727 chartPacked056Value814 chart22Val815 (by decide +kernel) hrow3
  have H4:=H3.trans (constantChart20Step3 x d3)
  have hr4:=congrArg (fun a:List E=>a.getD 2 0) H4
  change evalR 41 x chartPacked054Value678=evalR 41 x chartPacked046Value734 at hr4
  have hrow4:evalR 41 x chartPacked046Value734=0:=hr4.symm.trans hz2
  obtain ⟨P37,d4⟩:=secondChartPivotCheck_sound 41 37 (by decide) x (1/1) chartPacked046Value734 chartPacked056Value748 chartPacked046Value734 (by decide +kernel) hrow4
  have H5:=H4.trans (constantChart20Step4 x d4)
  have hr5:=congrArg (fun a:List E=>a.getD 3 0) H5
  change evalR 41 x chartPacked054Value799=evalR 41 x chartPacked054Value816 at hr5
  have hrow5:evalR 41 x chartPacked054Value816=0:=hr5.symm.trans hz3
  obtain ⟨P19,d5⟩:=secondChartPivotCheck_sound 41 19 (by decide) x (1/3) chartPacked054Value816 chartPacked056Value818 chartPacked031Value14 (by decide +kernel) hrow5
  have H6:=H5.trans (constantChart20Step5 x d5)
  have hr6:=congrArg (fun a:List E=>a.getD 5 0) H6
  change evalR 41 x chartPacked054Value868=evalR 41 x chartPacked055Value895 at hr6
  have hrow6:evalR 41 x chartPacked055Value895=0:=hr6.symm.trans hz5
  obtain ⟨P8,d6⟩:=secondChartPivotCheck_sound 41 8 (by decide) x (2/1) chartPacked055Value895 chartPacked056Value922 chartPacked056Value923 (by decide +kernel) hrow6
  have H7:=H6.trans (constantChart20Step6 x d6)
  have hr7:=congrArg (fun a:List E=>a.getD 6 0) H7
  change evalR 41 x chartPacked054Value753=evalR 41 x chartPacked055Value914 at hr7
  have hrow7:evalR 41 x chartPacked055Value914=0:=hr7.symm.trans hz6
  obtain ⟨P9,d7⟩:=secondChartPivotCheck_sound 41 9 (by decide) x (2/1) chartPacked055Value914 chartPacked056Value929 chartPacked056Value930 (by decide +kernel) hrow7
  have H8:=H7.trans (constantChart20Step7 x d7)
  have hr8:=congrArg (fun a:List E=>a.getD 8 0) H8
  change evalR 41 x chartPacked054Value870=evalR 41 x chartPacked056Value926 at hr8
  have hrow8:evalR 41 x chartPacked056Value926=0:=hr8.symm.trans hz8
  obtain ⟨P6,d8⟩:=secondChartPivotCheck_sound 41 6 (by decide) x (1/1) chartPacked056Value926 chartPacked056Value934 chartPacked056Value926 (by decide +kernel) hrow8
  have H9:=H8.trans (constantChart20Step8 x d8)
  have hr9:=congrArg (fun a:List E=>a.getD 9 0) H9
  change evalR 41 x chartPacked054Value756=evalR 41 x chartPacked056Value931 at hr9
  have hrow9:evalR 41 x chartPacked056Value931=0:=hr9.symm.trans hz9
  obtain ⟨P25,d9⟩:=secondChartPivotCheck_sound 41 25 (by decide) x (1/1) chartPacked056Value931 constantChart20Extra936 chartPacked056Value931 (by decide +kernel) hrow9
  have H10:=H9.trans (constantChart20Step9 x d9)
  have Pexp25:x 25=evalR 41 x constantChart20Extra936:=P25
  have Pexp6:x 6=evalR 41 x chartPacked056Value934:=P6
  have Pexp9:x 9=evalR 41 x chartPacked056Value929:=P9
  have Pexp8:x 8=evalR 41 x chartPacked056Value922:=P8
  have Pexp19:x 19=evalR 41 x chartPacked056Value818:=P19
  have dExp37_4:=secondChartDivisorCheck_sound 41 19 (by decide) x chartPacked056Value818 chartPacked031Value14 (by decide +kernel)
  rw [←Pexp19,sub_self] at dExp37_4
  have hExp37_4:x 37=evalR 41 x chartPacked054Value820:=P37.trans (constantChart20Edge748_820_14_821 x dExp37_4)
  have Pexp37:x 37=evalR 41 x chartPacked054Value820:=hExp37_4
  have Pexp5:x 5=evalR 41 x chartPacked056Value814:=P5
  have Pexp3:x 3=evalR 41 x chartPacked054Value12:=P3
  exact ⟨Pexp25,Pexp6,Pexp9,Pexp8,Pexp19,Pexp37,Pexp5,Pexp3⟩
def constantChart20Survivors:Finset ℕ:={1,4,10,11,12,13,14,15,16,17,18,21,22,23,24,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42}
def constantChart20Index:Fin 31→ℕ:=![1,4,10,11,12,13,14,15,16,17,18,21,22,23,24,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42]
theorem constantChart20_rank_excluded (x:ℕ→E) (hinit0:x 0=0) (hinit2:x 2=1)
    (hz0:evalR 41 x chartPacked031Value202=0) (hz1:evalR 41 x chart22Val798=0) (hz2:evalR 41 x chartPacked054Value678=0) (hz3:evalR 41 x chartPacked054Value799=0) (hz5:evalR 41 x chartPacked054Value868=0) (hz6:evalR 41 x chartPacked054Value753=0) (hz8:evalR 41 x chartPacked054Value870=0) (hz9:evalR 41 x chartPacked054Value756=0) (hz7:evalR 41 x chartPacked054Value869=0)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels x)):False:=by
  let z:Fin 31→E:=x∘constantChart20Index
  let F:=IntermediateField.adjoin ℚ (Set.range z)
  have hS (j:ℕ) (hj:j∈constantChart20Survivors):x j∈F:=by
    simp [constantChart20Survivors] at hj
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
  obtain ⟨H25,H6,H9,H8,H19,H37,H5,H3⟩:=constantChart20_recover x hinit0 hinit2 hz0 hz1 hz2 hz3 hz5 hz6 hz8 hz9
  have known25:x 25∈F:=secondExpandedSolution_mem F constantChart20Survivors x hS 41 25 constantChart20Extra936 (by decide +kernel) H25
  have known6:x 6∈F:=secondExpandedSolution_mem F constantChart20Survivors x hS 41 6 chartPacked056Value934 (by decide +kernel) H6
  have known9:x 9∈F:=secondExpandedSolution_mem F constantChart20Survivors x hS 41 9 chartPacked056Value929 (by decide +kernel) H9
  have known8:x 8∈F:=secondExpandedSolution_mem F constantChart20Survivors x hS 41 8 chartPacked056Value922 (by decide +kernel) H8
  have known19:x 19∈F:=secondExpandedSolution_mem F constantChart20Survivors x hS 41 19 chartPacked056Value818 (by decide +kernel) H19
  have known37:x 37∈F:=secondExpandedSolution_mem F constantChart20Survivors x hS 41 37 chartPacked054Value820 (by decide +kernel) H37
  have known5:x 5∈F:=secondExpandedSolution_mem F constantChart20Survivors x hS 41 5 chartPacked056Value814 (by decide +kernel) H5
  have known3:x 3∈F:=secondExpandedSolution_mem F constantChart20Survivors x hS 41 3 chartPacked054Value12 (by decide +kernel) H3
  have known1:x 1∈F:=hS 1 (by decide)
  have known4:x 4∈F:=hS 4 (by decide)
  have known10:x 10∈F:=hS 10 (by decide)
  have known11:x 11∈F:=hS 11 (by decide)
  have known12:x 12∈F:=hS 12 (by decide)
  have known13:x 13∈F:=hS 13 (by decide)
  have known14:x 14∈F:=hS 14 (by decide)
  have known15:x 15∈F:=hS 15 (by decide)
  have known16:x 16∈F:=hS 16 (by decide)
  have known17:x 17∈F:=hS 17 (by decide)
  have known18:x 18∈F:=hS 18 (by decide)
  have known21:x 21∈F:=hS 21 (by decide)
  have known22:x 22∈F:=hS 22 (by decide)
  have known23:x 23∈F:=hS 23 (by decide)
  have known24:x 24∈F:=hS 24 (by decide)
  have known26:x 26∈F:=hS 26 (by decide)
  have known27:x 27∈F:=hS 27 (by decide)
  have known28:x 28∈F:=hS 28 (by decide)
  have known29:x 29∈F:=hS 29 (by decide)
  have known30:x 30∈F:=hS 30 (by decide)
  have known31:x 31∈F:=hS 31 (by decide)
  have known32:x 32∈F:=hS 32 (by decide)
  have known33:x 33∈F:=hS 33 (by decide)
  have known34:x 34∈F:=hS 34 (by decide)
  have known35:x 35∈F:=hS 35 (by decide)
  have known36:x 36∈F:=hS 36 (by decide)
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
  have H0 : constantChart20Rows0.map (evalR 41 x)=constantChart20Rows0.map (evalR 41 x):=rfl
  have d0:=secondChartDivisorCheck_sound 41 0 (by decide) x chartPacked054Value12 chartPacked031Value13 (by decide +kernel)
  rw [hinit0,show evalR 41 x chartPacked054Value12=0 from rfl,sub_zero] at d0
  have H1:=H0.trans (constantChart20Step0 x d0)
  have d1:=secondChartDivisorCheck_sound 41 2 (by decide) x chartPacked046Value50 chart22Val281 (by decide +kernel)
  have hone1:evalR 41 x chartPacked046Value50=1:=by
    rw [show chartPacked046Value50=[(0,1)] from by decide +kernel]
    simp [evalR,MultiplicationBudget.BReflection.TransferBase64.evalMKey_zero]
  rw [hinit2,hone1,sub_self] at d1
  have H2:=H1.trans (constantChart20Step1 x d1)
  have hr2:=congrArg (fun a:List E=>a.getD 0 0) H2
  change evalR 41 x chartPacked031Value202=evalR 41 x chart22Val107 at hr2
  have hrow2:evalR 41 x chart22Val107=0:=hr2.symm.trans hz0
  obtain ⟨_,d2⟩:=secondChartPivotCheck_sound 41 3 (by decide) x (2/3) chart22Val107 chartPacked054Value12 chart22Val120 (by decide +kernel) hrow2
  have H3:=H2.trans (constantChart20Step2 x d2)
  have hr3:=congrArg (fun a:List E=>a.getD 1 0) H3
  change evalR 41 x chart22Val798=evalR 41 x chart22Val727 at hr3
  have hrow3:evalR 41 x chart22Val727=0:=hr3.symm.trans hz1
  obtain ⟨_,d3⟩:=secondChartPivotCheck_sound 41 5 (by decide) x (2/1) chart22Val727 chartPacked056Value814 chart22Val815 (by decide +kernel) hrow3
  have H4:=H3.trans (constantChart20Step3 x d3)
  have hr4:=congrArg (fun a:List E=>a.getD 2 0) H4
  change evalR 41 x chartPacked054Value678=evalR 41 x chartPacked046Value734 at hr4
  have hrow4:evalR 41 x chartPacked046Value734=0:=hr4.symm.trans hz2
  obtain ⟨_,d4⟩:=secondChartPivotCheck_sound 41 37 (by decide) x (1/1) chartPacked046Value734 chartPacked056Value748 chartPacked046Value734 (by decide +kernel) hrow4
  have H5:=H4.trans (constantChart20Step4 x d4)
  have hr5:=congrArg (fun a:List E=>a.getD 3 0) H5
  change evalR 41 x chartPacked054Value799=evalR 41 x chartPacked054Value816 at hr5
  have hrow5:evalR 41 x chartPacked054Value816=0:=hr5.symm.trans hz3
  obtain ⟨_,d5⟩:=secondChartPivotCheck_sound 41 19 (by decide) x (1/3) chartPacked054Value816 chartPacked056Value818 chartPacked031Value14 (by decide +kernel) hrow5
  have H6:=H5.trans (constantChart20Step5 x d5)
  have hr6:=congrArg (fun a:List E=>a.getD 5 0) H6
  change evalR 41 x chartPacked054Value868=evalR 41 x chartPacked055Value895 at hr6
  have hrow6:evalR 41 x chartPacked055Value895=0:=hr6.symm.trans hz5
  obtain ⟨_,d6⟩:=secondChartPivotCheck_sound 41 8 (by decide) x (2/1) chartPacked055Value895 chartPacked056Value922 chartPacked056Value923 (by decide +kernel) hrow6
  have H7:=H6.trans (constantChart20Step6 x d6)
  have hr7:=congrArg (fun a:List E=>a.getD 6 0) H7
  change evalR 41 x chartPacked054Value753=evalR 41 x chartPacked055Value914 at hr7
  have hrow7:evalR 41 x chartPacked055Value914=0:=hr7.symm.trans hz6
  obtain ⟨_,d7⟩:=secondChartPivotCheck_sound 41 9 (by decide) x (2/1) chartPacked055Value914 chartPacked056Value929 chartPacked056Value930 (by decide +kernel) hrow7
  have H8:=H7.trans (constantChart20Step7 x d7)
  have hr8:=congrArg (fun a:List E=>a.getD 8 0) H8
  change evalR 41 x chartPacked054Value870=evalR 41 x chartPacked056Value926 at hr8
  have hrow8:evalR 41 x chartPacked056Value926=0:=hr8.symm.trans hz8
  obtain ⟨_,d8⟩:=secondChartPivotCheck_sound 41 6 (by decide) x (1/1) chartPacked056Value926 chartPacked056Value934 chartPacked056Value926 (by decide +kernel) hrow8
  have H9:=H8.trans (constantChart20Step8 x d8)
  have hr9:=congrArg (fun a:List E=>a.getD 9 0) H9
  change evalR 41 x chartPacked054Value756=evalR 41 x chartPacked056Value931 at hr9
  have hrow9:evalR 41 x chartPacked056Value931=0:=hr9.symm.trans hz9
  obtain ⟨_,d9⟩:=secondChartPivotCheck_sound 41 25 (by decide) x (1/1) chartPacked056Value931 constantChart20Extra936 chartPacked056Value931 (by decide +kernel) hrow9
  have H10:=H9.trans (constantChart20Step9 x d9)
  have hrfin:=congrArg (fun a:List E=>a.getD 7 0) H10
  change evalR 41 x chartPacked054Value869=evalR 41 x chartPacked056Value924 at hrfin
  have hzero:evalR 41 x chartPacked056Value924=0:=hrfin.symm.trans hz7
  let idx:ℕ→Fin 31:=fun j=> (![ 0,0,0,0,1,0,0,0,0,0,2,3,4,5,6,7,8,9,10,0,0,11,12,13,14,0,15,16,17,18,19,20,21,22,23,24,25,0,26,27,28,29,30 ] : Fin 43→Fin 31) ⟨j%43,Nat.mod_lt _ (by decide)⟩
  have hxy (j:ℕ) (hj:j∈constantChart20Survivors):(z∘idx) j=x j:=by
    simp [constantChart20Survivors] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact secondResidual_rank_excluded_digits (biScalarLabels x) z hAI hrec (by decide) constantChart20Survivors idx x hxy 41 chartPacked056Value924 (by decide +kernel) hzero 401734511064747568885490523085290650630550748445698208825344 (by decide +kernel)
#print axioms constantChart20_recover
#print axioms constantChart20_rank_excluded
end
end MultiplicationBudget.BReflection.QuarterRank
