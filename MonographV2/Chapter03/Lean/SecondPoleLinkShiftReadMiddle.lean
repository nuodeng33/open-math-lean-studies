import SecondPoleLinkShiftFold
import SecondPoleLinkShiftTable

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
variable {E : Type} [Field E] [CharZero E]

theorem disp_valid_4 : dispValid biProjectedRow4=true := by decide +kernel

theorem disp_norm_4 : dispFold biProjectedRow4=dispList4 := by decide +kernel

theorem disp_read_4 (x : ℕ→E) :
    evalR 41 (dispSubstitute x) biProjectedRow4=evalR 41 x dispList4 :=
  disp_fold_apply x biProjectedRow4 dispList4 disp_valid_4 disp_norm_4

#print axioms disp_valid_4
#print axioms disp_norm_4
#print axioms disp_read_4

theorem disp_valid_5 : dispValid biProjectedRow5=true := by decide +kernel

theorem disp_norm_5 : dispFold biProjectedRow5=dispList5 := by decide +kernel

theorem disp_read_5 (x : ℕ→E) :
    evalR 41 (dispSubstitute x) biProjectedRow5=evalR 41 x dispList5 :=
  disp_fold_apply x biProjectedRow5 dispList5 disp_valid_5 disp_norm_5

#print axioms disp_valid_5
#print axioms disp_norm_5
#print axioms disp_read_5

theorem disp_valid_C : dispValid dispSourceC=true := by decide +kernel

theorem disp_norm_C : dispFold dispSourceC=dispListC := by decide +kernel

theorem disp_read_C (x : ℕ→E) :
    evalR 41 (dispSubstitute x) dispSourceC=evalR 41 x dispListC :=
  disp_fold_apply x dispSourceC dispListC disp_valid_C disp_norm_C

#print axioms disp_valid_C
#print axioms disp_norm_C
#print axioms disp_read_C
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
