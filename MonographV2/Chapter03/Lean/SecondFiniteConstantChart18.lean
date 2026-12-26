import SecondFiniteChart22Checks0
import SecondFiniteChart22Checks1
import SecondFiniteChart22Checks2
import SecondFiniteChart22Checks3
import SecondFiniteChartPacked031
import SecondFiniteChartPacked046
import SecondFiniteChartPacked054
import SecondFinitePivotCertificate
import SecondFiniteChartResidualDigits
import SecondFiniteBiChartScalarModel
namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def constantChart18Extra836:RP:=decodeRatChunks [(12,0x80000000a0000000000010000000000000000000000000000000000000000000400000000000000000001000000030000000000010000000000000000000000000000000000000000000000000000000000400001000000500000000000000000000000000000000000030000000000000000000000000000000000400001000000f10000000000000000000000000000000000020000000000000000400000000000000000400001000000500000000000000000000000000000000000020000000000000000000000000000010000400001000000a10000000000000000000000000000000000010000000000400000000000000000000000400001000000a00000000000000000000000000000000000010000000000000000800000000000000000400001000000a10000000000000000000000000000000000010000000000000000400000000000010000400001000000400000000000000000000000000000000000000000000000400000400000000000000000400003000000a10000000000000000000000000000000000000000000000400000000000000000010000400001000000210000000000000000000000000000000000000000000000000000c00000000000000000400003000000a0000000000000000000000000000000000000000000000000000080000000000001000040)]
private theorem constantChart18LiteralEq0:chart22Val13=chartPacked031Value13:=by decide +kernel
private theorem constantChart18LiteralEq1:chartPacked054Value13=chartPacked031Value13:=by decide +kernel
private theorem constantChart18LiteralEq2:chart22Val12=chartPacked054Value12:=by decide +kernel
private theorem constantChart18LiteralEq3:chartPacked031Value12=chartPacked054Value12:=by decide +kernel
private theorem constantChart18LiteralEq4:chart22Val210=chartPacked031Value210:=by decide +kernel
private theorem constantChart18LiteralEq5:chartPacked054Value281=chart22Val281:=by decide +kernel
private theorem constantChart18LiteralEq6:chartPacked046Value678=chartPacked054Value678:=by decide +kernel
private theorem constantChart18LiteralEq7:chartPacked046Value120=chart22Val120:=by decide +kernel
private theorem constantChart18LiteralEq8:chartPacked046Value727=chart22Val727:=by decide +kernel
private theorem constantChart18LiteralEq9:chartPacked054Value120=chart22Val120:=by decide +kernel
private theorem constantChart18LiteralEq10:chartPacked046Value681=chartPacked054Value681:=by decide +kernel
private theorem constantChart18LiteralEq11:chartPacked046Value731=chart22Val731:=by decide +kernel
private theorem constantChart18LiteralEq12:chartPacked054Value734=chartPacked046Value734:=by decide +kernel
private theorem constantChart18LiteralEq13:chartPacked054Value815=chart22Val815:=by decide +kernel
private theorem constantChart18LiteralEq14:chartPacked054Value737=chartPacked046Value737:=by decide +kernel
private theorem constantChart18LiteralEq15:chartPacked054Value731=chart22Val731:=by decide +kernel
private theorem constantChart18Edge202_210_13_14 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value202=evalR 41 x chartPacked031Value210:=by
  let e:=chartPacked031Edges.get ⟨11,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value202-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value14 at H
  have hH:evalR 41 x chartPacked031Value202-evalR 41 x chartPacked031Value210=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value14:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge798_802_13_803 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chart22Val798=evalR 41 x chart22Val802:=by
  have H:=chart22Edge1_sound x
  change evalR 41 x chart22Val798-evalR 41 x chart22Val802=evalR 41 x chart22Val13*evalR 41 x chart22Val803 at H
  have hH:evalR 41 x chart22Val798-evalR 41 x chart22Val802=evalR 41 x chartPacked031Value13*evalR 41 x chart22Val803:=by simpa only [constantChart18LiteralEq0] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge678_678_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value678:=by
  let e:=chartPacked054Edges.get ⟨27,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value678-evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value678-evalR 41 x chartPacked054Value678=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge799_804_13_805 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value799=evalR 41 x chartPacked054Value804:=by
  let e:=chartPacked054Edges.get ⟨28,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value799-evalR 41 x chartPacked054Value804=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value805 at H
  have hH:evalR 41 x chartPacked054Value799-evalR 41 x chartPacked054Value804=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value805:=by simpa only [constantChart18LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge204_12_13_18 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chart22Val204=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge4_sound x
  change evalR 41 x chart22Val204-evalR 41 x chart22Val12=evalR 41 x chart22Val13*evalR 41 x chart22Val18 at H
  have hH:evalR 41 x chart22Val204-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked031Value13*evalR 41 x chart22Val18:=by simpa only [constantChart18LiteralEq2, constantChart18LiteralEq0] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge203_12_13_16 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked031Value203=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked031Edges.get ⟨12,by decide⟩
  have H:=chartPacked031_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked031Value203-evalR 41 x chartPacked031Value12=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value16 at H
  have hH:evalR 41 x chartPacked031Value203-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked031Value16:=by simpa only [constantChart18LiteralEq3] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge800_806_13_807 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chart22Val800=evalR 41 x chart22Val806:=by
  have H:=chart22Edge6_sound x
  change evalR 41 x chart22Val800-evalR 41 x chart22Val806=evalR 41 x chart22Val13*evalR 41 x chart22Val807 at H
  have hH:evalR 41 x chart22Val800-evalR 41 x chart22Val806=evalR 41 x chartPacked031Value13*evalR 41 x chart22Val807:=by simpa only [constantChart18LiteralEq0] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge681_681_13_12 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value681=evalR 41 x chartPacked054Value681:=by
  let e:=chartPacked054Edges.get ⟨29,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value681-evalR 41 x chartPacked054Value681=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value681-evalR 41 x chartPacked054Value681=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge801_808_13_809 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):evalR 41 x chartPacked054Value801=evalR 41 x chartPacked054Value808:=by
  let e:=chartPacked054Edges.get ⟨30,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value801-evalR 41 x chartPacked054Value808=evalR 41 x chartPacked054Value13*evalR 41 x chartPacked054Value809 at H
  have hH:evalR 41 x chartPacked054Value801-evalR 41 x chartPacked054Value808=evalR 41 x chartPacked031Value13*evalR 41 x chartPacked054Value809:=by simpa only [constantChart18LiteralEq1] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge210_107_281_107 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked031Value210=evalR 41 x chart22Val107:=by
  have H:=chart22Edge17_sound x
  change evalR 41 x chart22Val210-evalR 41 x chart22Val107=evalR 41 x chart22Val281*evalR 41 x chart22Val107 at H
  have hH:evalR 41 x chartPacked031Value210-evalR 41 x chart22Val107=evalR 41 x chart22Val281*evalR 41 x chart22Val107:=by simpa only [constantChart18LiteralEq4] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge802_727_281_727 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chart22Val802=evalR 41 x chart22Val727:=by
  have H:=chart22Edge18_sound x
  change evalR 41 x chart22Val802-evalR 41 x chart22Val727=evalR 41 x chart22Val281*evalR 41 x chart22Val727 at H
  have hH:evalR 41 x chart22Val802-evalR 41 x chart22Val727=evalR 41 x chart22Val281*evalR 41 x chart22Val727:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge678_678_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value678:=by
  let e:=chartPacked054Edges.get ⟨31,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value678-evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value281*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value678-evalR 41 x chartPacked054Value678=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq5] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge804_729_281_729 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value804=evalR 41 x chartPacked054Value729:=by
  let e:=chartPacked054Edges.get ⟨32,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value804-evalR 41 x chartPacked054Value729=evalR 41 x chartPacked054Value281*evalR 41 x chartPacked054Value729 at H
  have hH:evalR 41 x chartPacked054Value804-evalR 41 x chartPacked054Value729=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value729:=by simpa only [constantChart18LiteralEq5] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge12_12_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge21_sound x
  change evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val281*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge806_731_281_731 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chart22Val806=evalR 41 x chart22Val731:=by
  have H:=chart22Edge22_sound x
  change evalR 41 x chart22Val806-evalR 41 x chart22Val731=evalR 41 x chart22Val281*evalR 41 x chart22Val731 at H
  have hH:evalR 41 x chart22Val806-evalR 41 x chart22Val731=evalR 41 x chart22Val281*evalR 41 x chart22Val731:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge681_681_281_12 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value681=evalR 41 x chartPacked054Value681:=by
  let e:=chartPacked054Edges.get ⟨33,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value681-evalR 41 x chartPacked054Value681=evalR 41 x chartPacked054Value281*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value681-evalR 41 x chartPacked054Value681=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq5] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge808_733_281_733 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):evalR 41 x chartPacked054Value808=evalR 41 x chartPacked054Value733:=by
  let e:=chartPacked054Edges.get ⟨34,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value808-evalR 41 x chartPacked054Value733=evalR 41 x chartPacked054Value281*evalR 41 x chartPacked054Value733 at H
  have hH:evalR 41 x chartPacked054Value808-evalR 41 x chartPacked054Value733=evalR 41 x chart22Val281*evalR 41 x chartPacked054Value733:=by simpa only [constantChart18LiteralEq5] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge107_12_120_555 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chart22Val107=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge25_sound x
  change evalR 41 x chart22Val107-evalR 41 x chart22Val12=evalR 41 x chart22Val120*evalR 41 x chart22Val555 at H
  have hH:evalR 41 x chart22Val107-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val120*evalR 41 x chart22Val555:=by simpa only [constantChart18LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge727_727_120_12 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chart22Val727=evalR 41 x chart22Val727:=by
  have H:=chart22Edge26_sound x
  change evalR 41 x chart22Val727-evalR 41 x chart22Val727=evalR 41 x chart22Val120*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chart22Val727-evalR 41 x chart22Val727=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge678_734_120_727 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value678=evalR 41 x chartPacked046Value734:=by
  let e:=chartPacked046Edges.get ⟨36,by decide⟩
  have H:=chartPacked046_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked046Value678-evalR 41 x chartPacked046Value734=evalR 41 x chartPacked046Value120*evalR 41 x chartPacked046Value727 at H
  have hH:evalR 41 x chartPacked054Value678-evalR 41 x chartPacked046Value734=evalR 41 x chart22Val120*evalR 41 x chart22Val727:=by simpa only [constantChart18LiteralEq6, constantChart18LiteralEq7, constantChart18LiteralEq8] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge729_810_120_811 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value729=evalR 41 x chartPacked054Value810:=by
  let e:=chartPacked054Edges.get ⟨35,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value729-evalR 41 x chartPacked054Value810=evalR 41 x chartPacked054Value120*evalR 41 x chartPacked054Value811 at H
  have hH:evalR 41 x chartPacked054Value729-evalR 41 x chartPacked054Value810=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value811:=by simpa only [constantChart18LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge12_12_120_12 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge29_sound x
  change evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val120*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge731_731_120_12 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chart22Val731=evalR 41 x chart22Val731:=by
  have H:=chart22Edge30_sound x
  change evalR 41 x chart22Val731-evalR 41 x chart22Val731=evalR 41 x chart22Val120*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chart22Val731-evalR 41 x chart22Val731=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge681_737_120_731 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value681=evalR 41 x chartPacked046Value737:=by
  let e:=chartPacked046Edges.get ⟨39,by decide⟩
  have H:=chartPacked046_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked046Value681-evalR 41 x chartPacked046Value737=evalR 41 x chartPacked046Value120*evalR 41 x chartPacked046Value731 at H
  have hH:evalR 41 x chartPacked054Value681-evalR 41 x chartPacked046Value737=evalR 41 x chart22Val120*evalR 41 x chart22Val731:=by simpa only [constantChart18LiteralEq10, constantChart18LiteralEq7, constantChart18LiteralEq11] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge733_812_120_813 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):evalR 41 x chartPacked054Value733=evalR 41 x chartPacked054Value812:=by
  let e:=chartPacked054Edges.get ⟨36,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value733-evalR 41 x chartPacked054Value812=evalR 41 x chartPacked054Value120*evalR 41 x chartPacked054Value813 at H
  have hH:evalR 41 x chartPacked054Value733-evalR 41 x chartPacked054Value812=evalR 41 x chart22Val120*evalR 41 x chartPacked054Value813:=by simpa only [constantChart18LiteralEq9] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge12_12_815_12 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge33_sound x
  change evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val815*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge727_12_815_258 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chart22Val727=evalR 41 x chartPacked054Value12:=by
  have H:=chart22Edge34_sound x
  change evalR 41 x chart22Val727-evalR 41 x chart22Val12=evalR 41 x chart22Val815*evalR 41 x chart22Val258 at H
  have hH:evalR 41 x chart22Val727-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val815*evalR 41 x chart22Val258:=by simpa only [constantChart18LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge734_734_815_12 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked046Value734=evalR 41 x chartPacked046Value734:=by
  let e:=chartPacked054Edges.get ⟨37,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value734-evalR 41 x chartPacked054Value734=evalR 41 x chartPacked054Value815*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked046Value734-evalR 41 x chartPacked046Value734=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq12, constantChart18LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge810_816_815_817 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked054Value810=evalR 41 x chartPacked054Value816:=by
  let e:=chartPacked054Edges.get ⟨38,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value810-evalR 41 x chartPacked054Value816=evalR 41 x chartPacked054Value815*evalR 41 x chartPacked054Value817 at H
  have hH:evalR 41 x chartPacked054Value810-evalR 41 x chartPacked054Value816=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value817:=by simpa only [constantChart18LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge731_731_815_12 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chart22Val731=evalR 41 x chart22Val731:=by
  have H:=chart22Edge37_sound x
  change evalR 41 x chart22Val731-evalR 41 x chart22Val731=evalR 41 x chart22Val815*evalR 41 x chart22Val12 at H
  have hH:evalR 41 x chart22Val731-evalR 41 x chart22Val731=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq2] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge737_737_815_12 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked046Value737=evalR 41 x chartPacked046Value737:=by
  let e:=chartPacked054Edges.get ⟨39,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value737-evalR 41 x chartPacked054Value737=evalR 41 x chartPacked054Value815*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked046Value737-evalR 41 x chartPacked046Value737=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq14, constantChart18LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge812_812_815_12 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):evalR 41 x chartPacked054Value812=evalR 41 x chartPacked054Value812:=by
  let e:=chartPacked054Edges.get ⟨40,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value812-evalR 41 x chartPacked054Value812=evalR 41 x chartPacked054Value815*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value812-evalR 41 x chartPacked054Value812=evalR 41 x chart22Val815*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq13] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge12_12_731_12 (x:ℕ→E) (hd:evalR 41 x chart22Val731=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨53,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value731*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val731*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge734_734_731_12 (x:ℕ→E) (hd:evalR 41 x chart22Val731=0):evalR 41 x chartPacked046Value734=evalR 41 x chartPacked046Value734:=by
  let e:=chartPacked054Edges.get ⟨54,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value734-evalR 41 x chartPacked054Value734=evalR 41 x chartPacked054Value731*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked046Value734-evalR 41 x chartPacked046Value734=evalR 41 x chart22Val731*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq12, constantChart18LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge816_816_731_12 (x:ℕ→E) (hd:evalR 41 x chart22Val731=0):evalR 41 x chartPacked054Value816=evalR 41 x chartPacked054Value816:=by
  let e:=chartPacked054Edges.get ⟨55,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value816-evalR 41 x chartPacked054Value816=evalR 41 x chartPacked054Value731*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value816-evalR 41 x chartPacked054Value816=evalR 41 x chart22Val731*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge731_12_731_50 (x:ℕ→E) (hd:evalR 41 x chart22Val731=0):evalR 41 x chart22Val731=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨56,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value731-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value731*evalR 41 x chartPacked054Value50 at H
  have hH:evalR 41 x chart22Val731-evalR 41 x chartPacked054Value12=evalR 41 x chart22Val731*evalR 41 x chartPacked054Value50:=by simpa only [constantChart18LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge737_737_731_12 (x:ℕ→E) (hd:evalR 41 x chart22Val731=0):evalR 41 x chartPacked046Value737=evalR 41 x chartPacked046Value737:=by
  let e:=chartPacked054Edges.get ⟨57,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value737-evalR 41 x chartPacked054Value737=evalR 41 x chartPacked054Value731*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked046Value737-evalR 41 x chartPacked046Value737=evalR 41 x chart22Val731*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq14, constantChart18LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge812_824_731_119 (x:ℕ→E) (hd:evalR 41 x chart22Val731=0):evalR 41 x chartPacked054Value812=evalR 41 x chartPacked054Value824:=by
  let e:=chartPacked054Edges.get ⟨58,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value812-evalR 41 x chartPacked054Value824=evalR 41 x chartPacked054Value731*evalR 41 x chartPacked054Value119 at H
  have hH:evalR 41 x chartPacked054Value812-evalR 41 x chartPacked054Value824=evalR 41 x chart22Val731*evalR 41 x chartPacked054Value119:=by simpa only [constantChart18LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge12_12_826_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value826=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨59,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge734_827_826_47 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value826=0):evalR 41 x chartPacked046Value734=evalR 41 x chartPacked054Value827:=by
  let e:=chartPacked054Edges.get ⟨60,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value734-evalR 41 x chartPacked054Value827=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value47 at H
  have hH:evalR 41 x chartPacked046Value734-evalR 41 x chartPacked054Value827=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value47:=by simpa only [constantChart18LiteralEq12] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge816_828_826_829 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value826=0):evalR 41 x chartPacked054Value816=evalR 41 x chartPacked054Value828:=by
  let e:=chartPacked054Edges.get ⟨61,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value816-evalR 41 x chartPacked054Value828=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value829 at H
  have hH:evalR 41 x chartPacked054Value816-evalR 41 x chartPacked054Value828=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value829:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge737_830_826_831 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value826=0):evalR 41 x chartPacked046Value737=evalR 41 x chartPacked054Value830:=by
  let e:=chartPacked054Edges.get ⟨62,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value737-evalR 41 x chartPacked054Value830=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value831 at H
  have hH:evalR 41 x chartPacked046Value737-evalR 41 x chartPacked054Value830=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value831:=by simpa only [constantChart18LiteralEq14] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge824_12_826_295 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value826=0):evalR 41 x chartPacked054Value824=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨63,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value824-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value295 at H
  have hH:evalR 41 x chartPacked054Value824-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value295:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge12_12_833_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value833=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨64,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge827_834_833_84 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value833=0):evalR 41 x chartPacked054Value827=evalR 41 x chartPacked054Value834:=by
  let e:=chartPacked054Edges.get ⟨65,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value827-evalR 41 x chartPacked054Value834=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value84 at H
  have hH:evalR 41 x chartPacked054Value827-evalR 41 x chartPacked054Value834=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value84:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge828_12_833_549 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value833=0):evalR 41 x chartPacked054Value828=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨66,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value828-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value549 at H
  have hH:evalR 41 x chartPacked054Value828-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value549:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge830_835_833_86 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value833=0):evalR 41 x chartPacked054Value830=evalR 41 x chartPacked054Value835:=by
  let e:=chartPacked054Edges.get ⟨67,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value830-evalR 41 x chartPacked054Value835=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value86 at H
  have hH:evalR 41 x chartPacked054Value830-evalR 41 x chartPacked054Value835=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value86:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge12_12_834_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value834=0):evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨68,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value12-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge834_12_834_50 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value834=0):evalR 41 x chartPacked054Value834=evalR 41 x chartPacked054Value12:=by
  let e:=chartPacked054Edges.get ⟨69,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value834-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value50 at H
  have hH:evalR 41 x chartPacked054Value834-evalR 41 x chartPacked054Value12=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value50:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge835_835_834_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value834=0):evalR 41 x chartPacked054Value835=evalR 41 x chartPacked054Value835:=by
  let e:=chartPacked054Edges.get ⟨70,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value835-evalR 41 x chartPacked054Value835=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value835-evalR 41 x chartPacked054Value835=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge832_832_834_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value834=0):evalR 41 x chartPacked054Value832=evalR 41 x chartPacked054Value832:=by
  let e:=chartPacked054Edges.get ⟨71,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value832-evalR 41 x chartPacked054Value832=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value832-evalR 41 x chartPacked054Value832=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge825_825_834_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value834=0):evalR 41 x chartPacked054Value825=evalR 41 x chartPacked054Value825:=by
  let e:=chartPacked054Edges.get ⟨72,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value825-evalR 41 x chartPacked054Value825=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value825-evalR 41 x chartPacked054Value825=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge825_825_833_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value833=0):evalR 41 x chartPacked054Value825=evalR 41 x chartPacked054Value825:=by
  let e:=chartPacked054Edges.get ⟨73,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value825-evalR 41 x chartPacked054Value825=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value825-evalR 41 x chartPacked054Value825=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge823_823_834_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value834=0):evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value823:=by
  let e:=chartPacked054Edges.get ⟨74,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value823-evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value823-evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge823_823_833_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value833=0):evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value823:=by
  let e:=chartPacked054Edges.get ⟨75,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value823-evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value823-evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge823_823_826_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value826=0):evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value823:=by
  let e:=chartPacked054Edges.get ⟨76,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value823-evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value823-evalR 41 x chartPacked054Value823=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge814_814_834_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value834=0):evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value814:=by
  let e:=chartPacked054Edges.get ⟨77,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value834*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge814_814_833_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value833=0):evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value814:=by
  let e:=chartPacked054Edges.get ⟨78,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value833*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge814_814_826_12 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value826=0):evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value814:=by
  let e:=chartPacked054Edges.get ⟨79,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value826*evalR 41 x chartPacked054Value12:=H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
private theorem constantChart18Edge814_814_731_12 (x:ℕ→E) (hd:evalR 41 x chart22Val731=0):evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value814:=by
  let e:=chartPacked054Edges.get ⟨80,by decide⟩
  have H:=chartPacked054_sound e (List.get_mem _ _) x
  change evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chartPacked054Value731*evalR 41 x chartPacked054Value12 at H
  have hH:evalR 41 x chartPacked054Value814-evalR 41 x chartPacked054Value814=evalR 41 x chart22Val731*evalR 41 x chartPacked054Value12:=by simpa only [constantChart18LiteralEq15] using H
  exact sub_eq_zero.mp (hH.trans (by rw [hd,zero_mul]))
def constantChart18Rows0:List RP:=[chartPacked031Value202,chart22Val798,chartPacked054Value678,chartPacked054Value799,chart22Val204,chartPacked031Value203,chart22Val800,chartPacked054Value681,chartPacked054Value801]
def constantChart18Rows1:List RP:=[chartPacked031Value210,chart22Val802,chartPacked054Value678,chartPacked054Value804,chartPacked054Value12,chartPacked054Value12,chart22Val806,chartPacked054Value681,chartPacked054Value808]
private theorem constantChart18Step0 (x:ℕ→E) (hd:evalR 41 x chartPacked031Value13=0):constantChart18Rows0.map (evalR 41 x)=constantChart18Rows1.map (evalR 41 x):=by
  simp only [constantChart18Rows0,constantChart18Rows1,List.map_cons,List.map_nil]
  rw [constantChart18Edge202_210_13_14 x hd]
  rw [constantChart18Edge798_802_13_803 x hd]
  rw [constantChart18Edge799_804_13_805 x hd]
  rw [constantChart18Edge204_12_13_18 x hd]
  rw [constantChart18Edge203_12_13_16 x hd]
  rw [constantChart18Edge800_806_13_807 x hd]
  rw [constantChart18Edge801_808_13_809 x hd]
def constantChart18Rows2:List RP:=[chart22Val107,chart22Val727,chartPacked054Value678,chartPacked054Value729,chartPacked054Value12,chartPacked054Value12,chart22Val731,chartPacked054Value681,chartPacked054Value733]
private theorem constantChart18Step1 (x:ℕ→E) (hd:evalR 41 x chart22Val281=0):constantChart18Rows1.map (evalR 41 x)=constantChart18Rows2.map (evalR 41 x):=by
  simp only [constantChart18Rows1,constantChart18Rows2,List.map_cons,List.map_nil]
  rw [constantChart18Edge210_107_281_107 x hd]
  rw [constantChart18Edge802_727_281_727 x hd]
  rw [constantChart18Edge804_729_281_729 x hd]
  rw [constantChart18Edge806_731_281_731 x hd]
  rw [constantChart18Edge808_733_281_733 x hd]
def constantChart18Rows3:List RP:=[chartPacked054Value12,chart22Val727,chartPacked046Value734,chartPacked054Value810,chartPacked054Value12,chartPacked054Value12,chart22Val731,chartPacked046Value737,chartPacked054Value812]
private theorem constantChart18Step2 (x:ℕ→E) (hd:evalR 41 x chart22Val120=0):constantChart18Rows2.map (evalR 41 x)=constantChart18Rows3.map (evalR 41 x):=by
  simp only [constantChart18Rows2,constantChart18Rows3,List.map_cons,List.map_nil]
  rw [constantChart18Edge107_12_120_555 x hd]
  rw [constantChart18Edge678_734_120_727 x hd]
  rw [constantChart18Edge729_810_120_811 x hd]
  rw [constantChart18Edge681_737_120_731 x hd]
  rw [constantChart18Edge733_812_120_813 x hd]
def constantChart18Rows4:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked046Value734,chartPacked054Value816,chartPacked054Value12,chartPacked054Value12,chart22Val731,chartPacked046Value737,chartPacked054Value812]
private theorem constantChart18Step3 (x:ℕ→E) (hd:evalR 41 x chart22Val815=0):constantChart18Rows3.map (evalR 41 x)=constantChart18Rows4.map (evalR 41 x):=by
  simp only [constantChart18Rows3,constantChart18Rows4,List.map_cons,List.map_nil]
  rw [constantChart18Edge727_12_815_258 x hd]
  rw [constantChart18Edge810_816_815_817 x hd]
def constantChart18Rows5:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked046Value734,chartPacked054Value816,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked046Value737,chartPacked054Value824]
private theorem constantChart18Step4 (x:ℕ→E) (hd:evalR 41 x chart22Val731=0):constantChart18Rows4.map (evalR 41 x)=constantChart18Rows5.map (evalR 41 x):=by
  simp only [constantChart18Rows4,constantChart18Rows5,List.map_cons,List.map_nil]
  rw [constantChart18Edge731_12_731_50 x hd]
  rw [constantChart18Edge812_824_731_119 x hd]
def constantChart18Rows6:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value827,chartPacked054Value828,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value830,chartPacked054Value12]
private theorem constantChart18Step5 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value826=0):constantChart18Rows5.map (evalR 41 x)=constantChart18Rows6.map (evalR 41 x):=by
  simp only [constantChart18Rows5,constantChart18Rows6,List.map_cons,List.map_nil]
  rw [constantChart18Edge734_827_826_47 x hd]
  rw [constantChart18Edge816_828_826_829 x hd]
  rw [constantChart18Edge737_830_826_831 x hd]
  rw [constantChart18Edge824_12_826_295 x hd]
def constantChart18Rows7:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value834,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value835,chartPacked054Value12]
private theorem constantChart18Step6 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value833=0):constantChart18Rows6.map (evalR 41 x)=constantChart18Rows7.map (evalR 41 x):=by
  simp only [constantChart18Rows6,constantChart18Rows7,List.map_cons,List.map_nil]
  rw [constantChart18Edge827_834_833_84 x hd]
  rw [constantChart18Edge828_12_833_549 x hd]
  rw [constantChart18Edge830_835_833_86 x hd]
def constantChart18Rows8:List RP:=[chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value12,chartPacked054Value835,chartPacked054Value12]
private theorem constantChart18Step7 (x:ℕ→E) (hd:evalR 41 x chartPacked054Value834=0):constantChart18Rows7.map (evalR 41 x)=constantChart18Rows8.map (evalR 41 x):=by
  simp only [constantChart18Rows7,constantChart18Rows8,List.map_cons,List.map_nil]
  rw [constantChart18Edge834_12_834_50 x hd]
theorem constantChart18_recover (x:ℕ→E) (hinit0:x 0=0) (hinit2:x 2=1)
    (hz0:evalR 41 x chartPacked031Value202=0) (hz1:evalR 41 x chart22Val798=0) (hz6:evalR 41 x chart22Val800=0) (hz8:evalR 41 x chartPacked054Value801=0) (hz3:evalR 41 x chartPacked054Value799=0) (hz2:evalR 41 x chartPacked054Value678=0):
    x 37=evalR 41 x constantChart18Extra836 ∧
    x 19=evalR 41 x chartPacked054Value832 ∧
    x 14=evalR 41 x chartPacked054Value825 ∧
    x 6=evalR 41 x chartPacked054Value823 ∧
    x 5=evalR 41 x chartPacked054Value814 ∧
    x 3=evalR 41 x chartPacked054Value12:=by
  have H0 : constantChart18Rows0.map (evalR 41 x)=constantChart18Rows0.map (evalR 41 x):=rfl
  have d0:=secondChartDivisorCheck_sound 41 0 (by decide) x chartPacked054Value12 chartPacked031Value13 (by decide +kernel)
  rw [hinit0,show evalR 41 x chartPacked054Value12=0 from rfl,sub_zero] at d0
  have H1:=H0.trans (constantChart18Step0 x d0)
  have d1:=secondChartDivisorCheck_sound 41 2 (by decide) x chartPacked054Value50 chart22Val281 (by decide +kernel)
  have hone1:evalR 41 x chartPacked054Value50=1:=by
    rw [show chartPacked054Value50=[(0,1)] from by decide +kernel]
    simp [evalR,MultiplicationBudget.BReflection.TransferBase64.evalMKey_zero]
  rw [hinit2,hone1,sub_self] at d1
  have H2:=H1.trans (constantChart18Step1 x d1)
  have hr2:=congrArg (fun a:List E=>a.getD 0 0) H2
  change evalR 41 x chartPacked031Value202=evalR 41 x chart22Val107 at hr2
  have hrow2:evalR 41 x chart22Val107=0:=hr2.symm.trans hz0
  obtain ⟨P3,d2⟩:=secondChartPivotCheck_sound 41 3 (by decide) x (2/3) chart22Val107 chartPacked054Value12 chart22Val120 (by decide +kernel) hrow2
  have H3:=H2.trans (constantChart18Step2 x d2)
  have hr3:=congrArg (fun a:List E=>a.getD 1 0) H3
  change evalR 41 x chart22Val798=evalR 41 x chart22Val727 at hr3
  have hrow3:evalR 41 x chart22Val727=0:=hr3.symm.trans hz1
  obtain ⟨P5,d3⟩:=secondChartPivotCheck_sound 41 5 (by decide) x (2/1) chart22Val727 chartPacked054Value814 chart22Val815 (by decide +kernel) hrow3
  have H4:=H3.trans (constantChart18Step3 x d3)
  have hr4:=congrArg (fun a:List E=>a.getD 6 0) H4
  change evalR 41 x chart22Val800=evalR 41 x chart22Val731 at hr4
  have hrow4:evalR 41 x chart22Val731=0:=hr4.symm.trans hz6
  obtain ⟨P6,d4⟩:=secondChartPivotCheck_sound 41 6 (by decide) x (1/1) chart22Val731 chartPacked054Value823 chart22Val731 (by decide +kernel) hrow4
  have H5:=H4.trans (constantChart18Step4 x d4)
  have hr5:=congrArg (fun a:List E=>a.getD 8 0) H5
  change evalR 41 x chartPacked054Value801=evalR 41 x chartPacked054Value824 at hr5
  have hrow5:evalR 41 x chartPacked054Value824=0:=hr5.symm.trans hz8
  obtain ⟨P14,d5⟩:=secondChartPivotCheck_sound 41 14 (by decide) x (-1/3) chartPacked054Value824 chartPacked054Value825 chartPacked054Value826 (by decide +kernel) hrow5
  have H6:=H5.trans (constantChart18Step5 x d5)
  have hr6:=congrArg (fun a:List E=>a.getD 3 0) H6
  change evalR 41 x chartPacked054Value799=evalR 41 x chartPacked054Value828 at hr6
  have hrow6:evalR 41 x chartPacked054Value828=0:=hr6.symm.trans hz3
  obtain ⟨P19,d6⟩:=secondChartPivotCheck_sound 41 19 (by decide) x (1/3) chartPacked054Value828 chartPacked054Value832 chartPacked054Value833 (by decide +kernel) hrow6
  have H7:=H6.trans (constantChart18Step6 x d6)
  have hr7:=congrArg (fun a:List E=>a.getD 2 0) H7
  change evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value834 at hr7
  have hrow7:evalR 41 x chartPacked054Value834=0:=hr7.symm.trans hz2
  obtain ⟨P37,d7⟩:=secondChartPivotCheck_sound 41 37 (by decide) x (1/1) chartPacked054Value834 constantChart18Extra836 chartPacked054Value834 (by decide +kernel) hrow7
  have H8:=H7.trans (constantChart18Step7 x d7)
  have Pexp37:x 37=evalR 41 x constantChart18Extra836:=P37
  have Pexp19:x 19=evalR 41 x chartPacked054Value832:=P19
  have Pexp14:x 14=evalR 41 x chartPacked054Value825:=P14
  have Pexp6:x 6=evalR 41 x chartPacked054Value823:=P6
  have Pexp5:x 5=evalR 41 x chartPacked054Value814:=P5
  have Pexp3:x 3=evalR 41 x chartPacked054Value12:=P3
  exact ⟨Pexp37,Pexp19,Pexp14,Pexp6,Pexp5,Pexp3⟩
def constantChart18Survivors:Finset ℕ:={1,4,10,11,12,13,15,16,17,18,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42}
def constantChart18Index:Fin 31→ℕ:=![1,4,10,11,12,13,15,16,17,18,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42]
theorem constantChart18_rank_excluded (x:ℕ→E) (hinit0:x 0=0) (hinit2:x 2=1)
    (hz0:evalR 41 x chartPacked031Value202=0) (hz1:evalR 41 x chart22Val798=0) (hz6:evalR 41 x chart22Val800=0) (hz8:evalR 41 x chartPacked054Value801=0) (hz3:evalR 41 x chartPacked054Value799=0) (hz2:evalR 41 x chartPacked054Value678=0) (hz7:evalR 41 x chartPacked054Value681=0)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels x)):False:=by
  let z:Fin 31→E:=x∘constantChart18Index
  let F:=IntermediateField.adjoin ℚ (Set.range z)
  have hS (j:ℕ) (hj:j∈constantChart18Survivors):x j∈F:=by
    simp [constantChart18Survivors] at hj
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
  obtain ⟨H37,H19,H14,H6,H5,H3⟩:=constantChart18_recover x hinit0 hinit2 hz0 hz1 hz6 hz8 hz3 hz2
  have known37:x 37∈F:=secondExpandedSolution_mem F constantChart18Survivors x hS 41 37 constantChart18Extra836 (by decide +kernel) H37
  have known19:x 19∈F:=secondExpandedSolution_mem F constantChart18Survivors x hS 41 19 chartPacked054Value832 (by decide +kernel) H19
  have known14:x 14∈F:=secondExpandedSolution_mem F constantChart18Survivors x hS 41 14 chartPacked054Value825 (by decide +kernel) H14
  have known6:x 6∈F:=secondExpandedSolution_mem F constantChart18Survivors x hS 41 6 chartPacked054Value823 (by decide +kernel) H6
  have known5:x 5∈F:=secondExpandedSolution_mem F constantChart18Survivors x hS 41 5 chartPacked054Value814 (by decide +kernel) H5
  have known3:x 3∈F:=secondExpandedSolution_mem F constantChart18Survivors x hS 41 3 chartPacked054Value12 (by decide +kernel) H3
  have known1:x 1∈F:=hS 1 (by decide)
  have known4:x 4∈F:=hS 4 (by decide)
  have known10:x 10∈F:=hS 10 (by decide)
  have known11:x 11∈F:=hS 11 (by decide)
  have known12:x 12∈F:=hS 12 (by decide)
  have known13:x 13∈F:=hS 13 (by decide)
  have known15:x 15∈F:=hS 15 (by decide)
  have known16:x 16∈F:=hS 16 (by decide)
  have known17:x 17∈F:=hS 17 (by decide)
  have known18:x 18∈F:=hS 18 (by decide)
  have known21:x 21∈F:=hS 21 (by decide)
  have known22:x 22∈F:=hS 22 (by decide)
  have known23:x 23∈F:=hS 23 (by decide)
  have known24:x 24∈F:=hS 24 (by decide)
  have known25:x 25∈F:=hS 25 (by decide)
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
  have H0 : constantChart18Rows0.map (evalR 41 x)=constantChart18Rows0.map (evalR 41 x):=rfl
  have d0:=secondChartDivisorCheck_sound 41 0 (by decide) x chartPacked054Value12 chartPacked031Value13 (by decide +kernel)
  rw [hinit0,show evalR 41 x chartPacked054Value12=0 from rfl,sub_zero] at d0
  have H1:=H0.trans (constantChart18Step0 x d0)
  have d1:=secondChartDivisorCheck_sound 41 2 (by decide) x chartPacked054Value50 chart22Val281 (by decide +kernel)
  have hone1:evalR 41 x chartPacked054Value50=1:=by
    rw [show chartPacked054Value50=[(0,1)] from by decide +kernel]
    simp [evalR,MultiplicationBudget.BReflection.TransferBase64.evalMKey_zero]
  rw [hinit2,hone1,sub_self] at d1
  have H2:=H1.trans (constantChart18Step1 x d1)
  have hr2:=congrArg (fun a:List E=>a.getD 0 0) H2
  change evalR 41 x chartPacked031Value202=evalR 41 x chart22Val107 at hr2
  have hrow2:evalR 41 x chart22Val107=0:=hr2.symm.trans hz0
  obtain ⟨_,d2⟩:=secondChartPivotCheck_sound 41 3 (by decide) x (2/3) chart22Val107 chartPacked054Value12 chart22Val120 (by decide +kernel) hrow2
  have H3:=H2.trans (constantChart18Step2 x d2)
  have hr3:=congrArg (fun a:List E=>a.getD 1 0) H3
  change evalR 41 x chart22Val798=evalR 41 x chart22Val727 at hr3
  have hrow3:evalR 41 x chart22Val727=0:=hr3.symm.trans hz1
  obtain ⟨_,d3⟩:=secondChartPivotCheck_sound 41 5 (by decide) x (2/1) chart22Val727 chartPacked054Value814 chart22Val815 (by decide +kernel) hrow3
  have H4:=H3.trans (constantChart18Step3 x d3)
  have hr4:=congrArg (fun a:List E=>a.getD 6 0) H4
  change evalR 41 x chart22Val800=evalR 41 x chart22Val731 at hr4
  have hrow4:evalR 41 x chart22Val731=0:=hr4.symm.trans hz6
  obtain ⟨_,d4⟩:=secondChartPivotCheck_sound 41 6 (by decide) x (1/1) chart22Val731 chartPacked054Value823 chart22Val731 (by decide +kernel) hrow4
  have H5:=H4.trans (constantChart18Step4 x d4)
  have hr5:=congrArg (fun a:List E=>a.getD 8 0) H5
  change evalR 41 x chartPacked054Value801=evalR 41 x chartPacked054Value824 at hr5
  have hrow5:evalR 41 x chartPacked054Value824=0:=hr5.symm.trans hz8
  obtain ⟨_,d5⟩:=secondChartPivotCheck_sound 41 14 (by decide) x (-1/3) chartPacked054Value824 chartPacked054Value825 chartPacked054Value826 (by decide +kernel) hrow5
  have H6:=H5.trans (constantChart18Step5 x d5)
  have hr6:=congrArg (fun a:List E=>a.getD 3 0) H6
  change evalR 41 x chartPacked054Value799=evalR 41 x chartPacked054Value828 at hr6
  have hrow6:evalR 41 x chartPacked054Value828=0:=hr6.symm.trans hz3
  obtain ⟨_,d6⟩:=secondChartPivotCheck_sound 41 19 (by decide) x (1/3) chartPacked054Value828 chartPacked054Value832 chartPacked054Value833 (by decide +kernel) hrow6
  have H7:=H6.trans (constantChart18Step6 x d6)
  have hr7:=congrArg (fun a:List E=>a.getD 2 0) H7
  change evalR 41 x chartPacked054Value678=evalR 41 x chartPacked054Value834 at hr7
  have hrow7:evalR 41 x chartPacked054Value834=0:=hr7.symm.trans hz2
  obtain ⟨_,d7⟩:=secondChartPivotCheck_sound 41 37 (by decide) x (1/1) chartPacked054Value834 constantChart18Extra836 chartPacked054Value834 (by decide +kernel) hrow7
  have H8:=H7.trans (constantChart18Step7 x d7)
  have hrfin:=congrArg (fun a:List E=>a.getD 7 0) H8
  change evalR 41 x chartPacked054Value681=evalR 41 x chartPacked054Value835 at hrfin
  have hzero:evalR 41 x chartPacked054Value835=0:=hrfin.symm.trans hz7
  let idx:ℕ→Fin 31:=fun j=> (![ 0,0,0,0,1,0,0,0,0,0,2,3,4,5,0,6,7,8,9,0,0,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,26,27,28,29,30 ] : Fin 43→Fin 31) ⟨j%43,Nat.mod_lt _ (by decide)⟩
  have hxy (j:ℕ) (hj:j∈constantChart18Survivors):(z∘idx) j=x j:=by
    simp [constantChart18Survivors] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact secondResidual_rank_excluded_digits (biScalarLabels x) z hAI hrec (by decide) constantChart18Survivors idx x hxy 41 chartPacked054Value835 (by decide +kernel) hzero 33554496 (by decide +kernel)
#print axioms constantChart18_recover
#print axioms constantChart18_rank_excluded
end
end MultiplicationBudget.BReflection.QuarterRank
