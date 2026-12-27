import SecondPoleLinkShiftFold
import SecondPoleLinkShiftTable

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
variable {E : Type} [Field E] [CharZero E]

theorem disp_valid_3 : dispValid biProjectedRow3=true := by decide +kernel

theorem disp_norm_3 : dispFold biProjectedRow3=dispList3 := by decide +kernel

theorem disp_read_3 (x : ℕ→E) :
    evalR 41 (dispSubstitute x) biProjectedRow3=evalR 41 x dispList3 :=
  disp_fold_apply x biProjectedRow3 dispList3 disp_valid_3 disp_norm_3

#print axioms disp_valid_3
#print axioms disp_norm_3
#print axioms disp_read_3

theorem disp_valid_8 : dispValid biProjectedRow8=true := by decide +kernel

theorem disp_norm_8 : dispFold biProjectedRow8=dispList8 := by decide +kernel

theorem disp_read_8 (x : ℕ→E) :
    evalR 41 (dispSubstitute x) biProjectedRow8=evalR 41 x dispList8 :=
  disp_fold_apply x biProjectedRow8 dispList8 disp_valid_8 disp_norm_8

#print axioms disp_valid_8
#print axioms disp_norm_8
#print axioms disp_read_8
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
