import SecondFiniteChart0InputBridge
import SecondFiniteChartRetained1
import SecondFiniteChartRetained2
import SecondFiniteChartRetained3
namespace MultiplicationBudget.BReflection.QuarterRank
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.Semilinear
noncomputable section
variable {E:Type} [Field E] [Algebra ℚ E]
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
private theorem chartRetainedExpr0 (x:ℕ→E):evalR 41 x (scaleRat (-2) biProjectedRow1)=(algebraMap ℚ E (-2)*evalR 41 x biProjectedRow1):=by
  rw [evalR_scale]
private theorem chartRetainedExpr1 (x:ℕ→E):evalR 41 x (mulRat (secondChartVar 0) (secondChartVar 3))=(x 0*x 3):=by
  rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) (secondChartVar 0) (secondChartVar 3) (by decide +kernel) (by decide +kernel)]
  rw [secondChartVar_eval 41 0 (by decide) x]
  rw [secondChartVar_eval 41 3 (by decide) x]
private theorem chartRetainedExpr2 (x:ℕ→E):evalR 41 x (mulRat (secondChartVar 1) (secondChartVar 2))=(x 1*x 2):=by
  rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) (secondChartVar 1) (secondChartVar 2) (by decide +kernel) (by decide +kernel)]
  rw [secondChartVar_eval 41 1 (by decide) x]
  rw [secondChartVar_eval 41 2 (by decide) x]
private theorem chartRetainedExpr3 (x:ℕ→E):evalR 41 x (mergeRat (mulRat (secondChartVar 0) (secondChartVar 3)) (mulRat (secondChartVar 1) (secondChartVar 2)))=((x 0*x 3)+(x 1*x 2)):=by
  rw [evalR_merge]
  rw [chartRetainedExpr1 x]
  rw [chartRetainedExpr2 x]
private theorem chartRetainedExpr4 (x:ℕ→E):evalR 41 x (scaleRat (3) (mergeRat (mulRat (secondChartVar 0) (secondChartVar 3)) (mulRat (secondChartVar 1) (secondChartVar 2))))=(algebraMap ℚ E (3)*((x 0*x 3)+(x 1*x 2))):=by
  rw [evalR_scale]
  rw [chartRetainedExpr3 x]
private theorem chartRetainedExpr5 (x:ℕ→E):evalR 41 x (mulRat (secondChartVar 0) (secondChartVar 1))=(x 0*x 1):=by
  rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) (secondChartVar 0) (secondChartVar 1) (by decide +kernel) (by decide +kernel)]
  rw [secondChartVar_eval 41 0 (by decide) x]
  rw [secondChartVar_eval 41 1 (by decide) x]
private theorem chartRetainedExpr6 (x:ℕ→E):evalR 41 x (mulRat (mulRat (secondChartVar 0) (secondChartVar 1)) (secondChartVar 6))=((x 0*x 1)*x 6):=by
  rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) (mulRat (secondChartVar 0) (secondChartVar 1)) (secondChartVar 6) (by decide +kernel) (by decide +kernel)]
  rw [chartRetainedExpr5 x]
  rw [secondChartVar_eval 41 6 (by decide) x]
private theorem chartRetainedExpr7 (x:ℕ→E):evalR 41 x (scaleRat (80) (mulRat (mulRat (secondChartVar 0) (secondChartVar 1)) (secondChartVar 6)))=(algebraMap ℚ E (80)*((x 0*x 1)*x 6)):=by
  rw [evalR_scale]
  rw [chartRetainedExpr6 x]
private theorem chartRetainedExpr8 (x:ℕ→E):evalR 41 x (mergeRat (scaleRat (3) (mergeRat (mulRat (secondChartVar 0) (secondChartVar 3)) (mulRat (secondChartVar 1) (secondChartVar 2)))) (scaleRat (80) (mulRat (mulRat (secondChartVar 0) (secondChartVar 1)) (secondChartVar 6))))=((algebraMap ℚ E (3)*((x 0*x 3)+(x 1*x 2)))+(algebraMap ℚ E (80)*((x 0*x 1)*x 6))):=by
  rw [evalR_merge]
  rw [chartRetainedExpr4 x]
  rw [chartRetainedExpr7 x]
private theorem chartRetainedExpr9 (x:ℕ→E):evalR 41 x (mergeRat (scaleRat (-2) biProjectedRow1) (mergeRat (scaleRat (3) (mergeRat (mulRat (secondChartVar 0) (secondChartVar 3)) (mulRat (secondChartVar 1) (secondChartVar 2)))) (scaleRat (80) (mulRat (mulRat (secondChartVar 0) (secondChartVar 1)) (secondChartVar 6)))))=((algebraMap ℚ E (-2)*evalR 41 x biProjectedRow1)+((algebraMap ℚ E (3)*((x 0*x 3)+(x 1*x 2)))+(algebraMap ℚ E (80)*((x 0*x 1)*x 6)))):=by
  rw [evalR_merge]
  rw [chartRetainedExpr0 x]
  rw [chartRetainedExpr8 x]
theorem chartRetainedPoleInput10 (x:ℕ→E):evalR 41 x chartPacked005Value10=((algebraMap ℚ E (-2)*evalR 41 x biProjectedRow1)+((algebraMap ℚ E (3)*((x 0*x 3)+(x 1*x 2)))+(algebraMap ℚ E (80)*((x 0*x 1)*x 6)))):=by
  have h:(mergeRat (scaleRat (-2) biProjectedRow1) (mergeRat (scaleRat (3) (mergeRat (mulRat (secondChartVar 0) (secondChartVar 3)) (mulRat (secondChartVar 1) (secondChartVar 2)))) (scaleRat (80) (mulRat (mulRat (secondChartVar 0) (secondChartVar 1)) (secondChartVar 6)))))=chartPacked005Value10:=by decide +kernel
  rw [←h,chartRetainedExpr9 x]
private theorem chartRetainedExpr10 (x:ℕ→E):evalR 41 x (mulRat (secondChartVar 4) biProjectedRow2)=(x 4*evalR 41 x biProjectedRow2):=by
  rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) (secondChartVar 4) biProjectedRow2 (by decide +kernel) (by decide +kernel)]
  rw [secondChartVar_eval 41 4 (by decide) x]
private theorem chartRetainedExpr11 (x:ℕ→E):evalR 41 x (scaleRat (-1/2) (mulRat (secondChartVar 4) biProjectedRow2))=(algebraMap ℚ E (-1/2)*(x 4*evalR 41 x biProjectedRow2)):=by
  rw [evalR_scale]
  rw [chartRetainedExpr10 x]
private theorem chartRetainedExpr12 (x:ℕ→E):evalR 41 x (mergeRat biProjectedRow1 (scaleRat (-1/2) (mulRat (secondChartVar 4) biProjectedRow2)))=(evalR 41 x biProjectedRow1+(algebraMap ℚ E (-1/2)*(x 4*evalR 41 x biProjectedRow2))):=by
  rw [evalR_merge]
  rw [chartRetainedExpr11 x]
theorem chartRetainedUInput10 (x:ℕ→E):evalR 41 x chartPacked019Value157=(evalR 41 x biProjectedRow1+(algebraMap ℚ E (-1/2)*(x 4*evalR 41 x biProjectedRow2))):=by
  have h:(mergeRat biProjectedRow1 (scaleRat (-1/2) (mulRat (secondChartVar 4) biProjectedRow2)))=chartPacked019Value157:=by decide +kernel
  rw [←h,chartRetainedExpr12 x]
private theorem chartRetainedExpr13 (x:ℕ→E):evalR 41 x (mulRat (secondChartVar 4) (secondChartVar 4))=(x 4*x 4):=by
  rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) (secondChartVar 4) (secondChartVar 4) (by decide +kernel) (by decide +kernel)]
  rw [secondChartVar_eval 41 4 (by decide) x]
private theorem chartRetainedExpr14 (x:ℕ→E):evalR 41 x (mulRat (mulRat (secondChartVar 4) (secondChartVar 4)) biProjectedRow2)=((x 4*x 4)*evalR 41 x biProjectedRow2):=by
  rw [evalR_mul 41 x (d1:=10) (d2:=10) (by decide) (mulRat (secondChartVar 4) (secondChartVar 4)) biProjectedRow2 (by decide +kernel) (by decide +kernel)]
  rw [chartRetainedExpr13 x]
private theorem chartRetainedExpr15 (x:ℕ→E):evalR 41 x (scaleRat (1/3) (mulRat (mulRat (secondChartVar 4) (secondChartVar 4)) biProjectedRow2))=(algebraMap ℚ E (1/3)*((x 4*x 4)*evalR 41 x biProjectedRow2)):=by
  rw [evalR_scale]
  rw [chartRetainedExpr14 x]
private theorem chartRetainedExpr16 (x:ℕ→E):evalR 41 x (mergeRat biProjectedRow0 (scaleRat (1/3) (mulRat (mulRat (secondChartVar 4) (secondChartVar 4)) biProjectedRow2)))=(evalR 41 x biProjectedRow0+(algebraMap ℚ E (1/3)*((x 4*x 4)*evalR 41 x biProjectedRow2))):=by
  rw [evalR_merge]
  rw [chartRetainedExpr15 x]
theorem chartRetainedUInput11 (x:ℕ→E):evalR 41 x chartPacked019Value158=(evalR 41 x biProjectedRow0+(algebraMap ℚ E (1/3)*((x 4*x 4)*evalR 41 x biProjectedRow2))):=by
  have h:(mergeRat biProjectedRow0 (scaleRat (1/3) (mulRat (mulRat (secondChartVar 4) (secondChartVar 4)) biProjectedRow2)))=chartPacked019Value158:=by decide +kernel
  rw [←h,chartRetainedExpr16 x]
def chartRetainedUEtaReplacement:RP:=decodeRatChunks [(2,0x1000000020000000000000000000000000000000000000000000000000000010000000000010000000001000000f0000000000000000000000000000000000000000000000000000000000000000001000041)]
def chartRetainedUEtaDivisor:RP:=decodeRatChunks [(3,0x1000000020000000000000000000000000000000000000000010000000000000000000000000000000001000000030000000000000000000000000000000000000000000000000000010000000000010000000001000000f1000000000000000000000000000000000000000000000000000000000000000001000041)]
theorem chartRetainedUEta_zero (x:ℕ→E) (heta:x 20=x 4*evalR 41 x biProjectedRow2):evalR 41 x chartRetainedUEtaDivisor=0:=by
  have H:(mulRat (secondChartVar 4) biProjectedRow2)=chartRetainedUEtaReplacement:=by decide +kernel
  have hr:= chartRetainedExpr10 x
  rw [H] at hr
  have hd:=secondChartDivisorCheck_sound 41 20 (by decide) x chartRetainedUEtaReplacement chartRetainedUEtaDivisor (by decide +kernel)
  rw [hr,←heta,sub_self] at hd
  exact hd
def chartRetainedUEtaQuotient3:RP:=decodeRatChunks [(5,0x600000002000000000001000000000000000000000000000000000000000000000000000000000000000300000005000000000000000000000000000000000003000000000000000000000000000000000000000200000002000000000000000000000000000000000002000000000000000040000000000000000000000300000003000000000000000000000000000000000001000000000040000000000000000000000000000300000003000000000000000000000000000000000000000000000000000000000000040000000000)]
theorem chartRetainedUInput3 (x:ℕ→E) (heta:x 20=x 4*evalR 41 x biProjectedRow2):evalR 41 x biProjectedRow3=evalR 41 x chartPacked019Value154:=by
  exact secondIdealCheck_preserve 41 x biProjectedRow3 chartPacked019Value154 chartRetainedUEtaDivisor chartRetainedUEtaQuotient3 (by decide +kernel) (chartRetainedUEta_zero x heta)
theorem chartRetainedUInput4 (x:ℕ→E):evalR 41 x biProjectedRow4=evalR 41 x chartPacked012Value4:=by
  have h:biProjectedRow4=chartPacked012Value4:=by decide +kernel
  rw [h]
theorem chartRetainedUInput5 (x:ℕ→E):evalR 41 x biProjectedRow5=evalR 41 x chartPacked012Value5:=by
  have h:biProjectedRow5=chartPacked012Value5:=by decide +kernel
  rw [h]
def chartRetainedUEtaQuotient6:RP:=decodeRatChunks [(12,0x600000003000000000001000000000000000000000001000000000000000000000000000000000000000600000002000000000000000001000000000000000000000000000000000000000000000000000000000600000002000000000000000000000000000000000004000000000000000000000000000000000000000600000003000000000000000000000000000000000003000000000000000040000000000000000000000600000002000000000000000000000000000000000002000000000040000000000000000000000000000100000002000000000000000000000000000000000002000000000000000000000000000040000000000100000003000000000000000000000000000000000001000000000000000040000000000040000000000300000004000000000000000000000000000000000001000000000000000000000000040000000000000300000003000000000000000000000000000000000000000000000040000000000000000040000000000300000002000000000000000000000000000000000000000000000000000080000000000040000000000300000003000000000000000000000000000000000000000000000000000040000000040000000000000200000002000000000000000000000000000000000000000000000000000000000000000080000000)]
theorem chartRetainedUInput6 (x:ℕ→E) (heta:x 20=x 4*evalR 41 x biProjectedRow2):evalR 41 x biProjectedRow6=evalR 41 x chartPacked019Value155:=by
  exact secondIdealCheck_preserve 41 x biProjectedRow6 chartPacked019Value155 chartRetainedUEtaDivisor chartRetainedUEtaQuotient6 (by decide +kernel) (chartRetainedUEta_zero x heta)
theorem chartRetainedUInput7 (x:ℕ→E):evalR 41 x biProjectedRow7=evalR 41 x chartPacked012Value7:=by
  have h:biProjectedRow7=chartPacked012Value7:=by decide +kernel
  rw [h]
theorem chartRetainedUInput8 (x:ℕ→E):evalR 41 x biProjectedRow8=evalR 41 x chartPacked012Value8:=by
  have h:biProjectedRow8=chartPacked012Value8:=by decide +kernel
  rw [h]
def chartRetainedUEtaQuotient9:RP:=decodeRatChunks [(16,0x60000000300000000000000000100000000000000000100000000000000000000000000000000000000060000000200000000000000000000000100000000000000000000000000000000000000000000000000060000000300000000000000000000000000000000000500000000000000000000000000000000000000060000000200000000000000000000000000000000000400000000000000004000000000000000000000060000000300000000000000000000000000000000000300000000004000000000000000000000000000030000000f00000000000000000000000000000000000300000000000000000000000000004000000000020000000a000000000000000000000000000000000002000000000000000040000000000040000000000100000003000000000000000000000000000000000002000000000000000000000000040000000000000300000005000000000000000000000000000000000001000000000040000000000000000040000000000300000005000000000000000000000000000000000001000000000000000080000000000040000000000300000004000000000000000000000000000000000001000000000000000040000000040000000000000200000006000000000000000000000000000000000001000000000000000000000000000080000000000300000002000000000000000000000000000000000000000000000040000040000000000040000000000300000003000000000000000000000000000000000000000000000040000000000000040000000000000200000003000000000000000000000000000000000000000000000000000040000000000080000000000300000004000000000000000000000000000000000000000000000000000000000000040040000000),
  (2,0x600000002000000000001000000000000000000000002000000000000000000000000000000000000000600000003000000000001000000000000000000000000000000000000000000000000000040000000)]
theorem chartRetainedUInput9 (x:ℕ→E) (heta:x 20=x 4*evalR 41 x biProjectedRow2):evalR 41 x biProjectedRow9=evalR 41 x chartPacked019Value156:=by
  exact secondIdealCheck_preserve 41 x biProjectedRow9 chartPacked019Value156 chartRetainedUEtaDivisor chartRetainedUEtaQuotient9 (by decide +kernel) (chartRetainedUEta_zero x heta)
theorem chartRetained1_original_rows_excluded (x:ℕ→E) (hf:x 2=8*x 0*x 6) (hg:x 3=8*x 1*x 6)
    (heta:x 20=6*evalR 41 x biProjectedRow1)
    (hH:evalR 41 x biProjectedRow2=0)
    (h10:algebraMap ℚ E (-2)*evalR 41 x biProjectedRow1+ (algebraMap ℚ E 3*(x 0*x 3+x 1*x 2)+algebraMap ℚ E 80*(x 0*x 1*x 6))=0)
    (h3:evalR 41 x biProjectedRow3=0)
    (h4:evalR 41 x biProjectedRow4=0)
    (h5:evalR 41 x biProjectedRow5=0)
    (h6:evalR 41 x biProjectedRow6=0)
    (h7:evalR 41 x biProjectedRow7=0)
    (h8:evalR 41 x biProjectedRow8=0)
    (h9:evalR 41 x biProjectedRow9=0)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels x)):False:=by
  have hsame2:chartPacked004Value2=chartBatch000Value2:=by decide +kernel
  have hrow2:evalR 41 x chartPacked004Value2=0:=by rw [hsame2];exact (chartZeroInput2 x).symm.trans hH
  have hrow10:evalR 41 x chartPacked005Value10=0:= (chartRetainedPoleInput10 x).trans h10
  have hsame3:chartPacked004Value3=chartBatch000Value3:=by decide +kernel
  have hrow3:evalR 41 x chartPacked004Value3=0:=by rw [hsame3];exact (chartZeroInput3 x heta).symm.trans h3
  have hsame4:chartPacked004Value4=chartBatch000Value4:=by decide +kernel
  have hrow4:evalR 41 x chartPacked004Value4=0:=by rw [hsame4];exact (chartZeroInput4 x).symm.trans h4
  have hsame5:chartPacked004Value5=chartBatch000Value5:=by decide +kernel
  have hrow5:evalR 41 x chartPacked004Value5=0:=by rw [hsame5];exact (chartZeroInput5 x).symm.trans h5
  have hsame6:chartPacked004Value6=chartBatch000Value6:=by decide +kernel
  have hrow6:evalR 41 x chartPacked004Value6=0:=by rw [hsame6];exact (chartZeroInput6 x heta).symm.trans h6
  have hsame7:chartPacked004Value7=chartBatch000Value7:=by decide +kernel
  have hrow7:evalR 41 x chartPacked004Value7=0:=by rw [hsame7];exact (chartZeroInput7 x).symm.trans h7
  have hsame8:chartPacked004Value8=chartBatch000Value8:=by decide +kernel
  have hrow8:evalR 41 x chartPacked004Value8=0:=by rw [hsame8];exact (chartZeroInput8 x).symm.trans h8
  have hsame9:chartPacked005Value9=chartPacked000Value9:=by decide +kernel
  have hrow9:evalR 41 x chartPacked005Value9=0:=by rw [hsame9];exact (chartZeroInput9 x heta).symm.trans h9
  exact chartRetained1_rank_excluded x hrow2 hrow10 hrow3 hrow4 hrow5 hrow6 hrow7 hrow8 hrow9 hf hg hAI
#print axioms chartRetained1_original_rows_excluded
theorem chartRetained2_original_rows_excluded (x:ℕ→E) (hf0:x 2=0) (hg0:x 3=0)
    (heta:x 20=6*evalR 41 x biProjectedRow1)
    (hH:evalR 41 x biProjectedRow2=0)
    (h10:algebraMap ℚ E (-2)*evalR 41 x biProjectedRow1+ (algebraMap ℚ E 3*(x 0*x 3+x 1*x 2)+algebraMap ℚ E 80*(x 0*x 1*x 6))=0)
    (h3:evalR 41 x biProjectedRow3=0)
    (h4:evalR 41 x biProjectedRow4=0)
    (h5:evalR 41 x biProjectedRow5=0)
    (h6:evalR 41 x biProjectedRow6=0)
    (h7:evalR 41 x biProjectedRow7=0)
    (h8:evalR 41 x biProjectedRow8=0)
    (h9:evalR 41 x biProjectedRow9=0)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels x)):False:=by
  have hsame2:chartPacked012Value2=chartBatch000Value2:=by decide +kernel
  have hrow2:evalR 41 x chartPacked012Value2=0:=by rw [hsame2];exact (chartZeroInput2 x).symm.trans hH
  have hsame10:chartPacked013Value10=chartPacked005Value10:=by decide +kernel
  have hrow10:evalR 41 x chartPacked013Value10=0:=by rw [hsame10];exact (chartRetainedPoleInput10 x).trans h10
  have hsame3:chartPacked012Value3=chartBatch000Value3:=by decide +kernel
  have hrow3:evalR 41 x chartPacked012Value3=0:=by rw [hsame3];exact (chartZeroInput3 x heta).symm.trans h3
  have hsame4:chartPacked012Value4=chartBatch000Value4:=by decide +kernel
  have hrow4:evalR 41 x chartPacked012Value4=0:=by rw [hsame4];exact (chartZeroInput4 x).symm.trans h4
  have hsame5:chartPacked012Value5=chartBatch000Value5:=by decide +kernel
  have hrow5:evalR 41 x chartPacked012Value5=0:=by rw [hsame5];exact (chartZeroInput5 x).symm.trans h5
  have hsame6:chartPacked012Value6=chartBatch000Value6:=by decide +kernel
  have hrow6:evalR 41 x chartPacked012Value6=0:=by rw [hsame6];exact (chartZeroInput6 x heta).symm.trans h6
  have hsame7:chartPacked012Value7=chartBatch000Value7:=by decide +kernel
  have hrow7:evalR 41 x chartPacked012Value7=0:=by rw [hsame7];exact (chartZeroInput7 x).symm.trans h7
  have hsame8:chartPacked012Value8=chartBatch000Value8:=by decide +kernel
  have hrow8:evalR 41 x chartPacked012Value8=0:=by rw [hsame8];exact (chartZeroInput8 x).symm.trans h8
  have hsame9:chartPacked013Value9=chartPacked000Value9:=by decide +kernel
  have hrow9:evalR 41 x chartPacked013Value9=0:=by rw [hsame9];exact (chartZeroInput9 x heta).symm.trans h9
  exact chartRetained2_rank_excluded x hf0 hg0 hrow2 hrow10 hrow3 hrow4 hrow5 hrow6 hrow7 hrow8 hrow9 hAI
#print axioms chartRetained2_original_rows_excluded
theorem chartRetained3_original_rows_excluded (x:ℕ→E) (hf0:x 2=0) (hg0:x 3=0)
    (heta:x 20=x 4*evalR 41 x biProjectedRow2)
    (h10:evalR 41 x biProjectedRow1+algebraMap ℚ E (-1/2)*(x 4*evalR 41 x biProjectedRow2)=0)
    (h11:evalR 41 x biProjectedRow0+algebraMap ℚ E (1/3)*(x 4*x 4*evalR 41 x biProjectedRow2)=0)
    (h3:evalR 41 x biProjectedRow3=0)
    (h4:evalR 41 x biProjectedRow4=0)
    (h5:evalR 41 x biProjectedRow5=0)
    (h6:evalR 41 x biProjectedRow6=0)
    (h7:evalR 41 x biProjectedRow7=0)
    (h8:evalR 41 x biProjectedRow8=0)
    (h9:evalR 41 x biProjectedRow9=0)
    (hAI:AlgebraicIndependent ℚ (biScalarLabels x)):False:=by
  exact chartRetained3_rank_excluded x hf0 hg0 ((chartRetainedUInput10 x).trans h10) ((chartRetainedUInput11 x).trans h11) ((chartRetainedUInput3 x heta).symm.trans h3) ((chartRetainedUInput4 x).symm.trans h4) ((chartRetainedUInput5 x).symm.trans h5) ((chartRetainedUInput6 x heta).symm.trans h6) ((chartRetainedUInput7 x).symm.trans h7) ((chartRetainedUInput8 x).symm.trans h8) ((chartRetainedUInput9 x heta).symm.trans h9) hAI
#print axioms chartRetained3_original_rows_excluded
end
end MultiplicationBudget.BReflection.QuarterRank
