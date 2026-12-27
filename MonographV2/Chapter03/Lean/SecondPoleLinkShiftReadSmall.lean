import SecondPoleLinkShiftFold
import SecondPoleLinkShiftTable

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000
variable {E : Type} [Field E] [CharZero E]

theorem disp_valid_0 : dispValid biProjectedRow0=true := by decide +kernel

theorem disp_norm_0 : dispFold biProjectedRow0=dispList0 := by decide +kernel

theorem disp_read_0 (x : ℕ→E) :
    evalR 41 (dispSubstitute x) biProjectedRow0=evalR 41 x dispList0 :=
  disp_fold_apply x biProjectedRow0 dispList0 disp_valid_0 disp_norm_0

#print axioms disp_valid_0
#print axioms disp_norm_0
#print axioms disp_read_0

theorem disp_valid_1 : dispValid biProjectedRow1=true := by decide +kernel

theorem disp_norm_1 : dispFold biProjectedRow1=dispList1 := by decide +kernel

theorem disp_read_1 (x : ℕ→E) :
    evalR 41 (dispSubstitute x) biProjectedRow1=evalR 41 x dispList1 :=
  disp_fold_apply x biProjectedRow1 dispList1 disp_valid_1 disp_norm_1

#print axioms disp_valid_1
#print axioms disp_norm_1
#print axioms disp_read_1

theorem disp_valid_J : dispValid chartPacked044Value681=true := by decide +kernel

theorem disp_norm_J : dispFold chartPacked044Value681=dispListJ := by decide +kernel

theorem disp_read_J (x : ℕ→E) :
    evalR 41 (dispSubstitute x) chartPacked044Value681=evalR 41 x dispListJ :=
  disp_fold_apply x chartPacked044Value681 dispListJ disp_valid_J disp_norm_J

#print axioms disp_valid_J
#print axioms disp_norm_J
#print axioms disp_read_J

theorem disp_valid_P : dispValid dispSourceP=true := by decide +kernel

theorem disp_norm_P : dispFold dispSourceP=dispListP := by decide +kernel

theorem disp_read_P (x : ℕ→E) :
    evalR 41 (dispSubstitute x) dispSourceP=evalR 41 x dispListP :=
  disp_fold_apply x dispSourceP dispListP disp_valid_P disp_norm_P

#print axioms disp_valid_P
#print axioms disp_norm_P
#print axioms disp_read_P

theorem disp_valid_B : dispValid dispSourceB=true := by decide +kernel

theorem disp_norm_B : dispFold dispSourceB=dispListB := by decide +kernel

theorem disp_read_B (x : ℕ→E) :
    evalR 41 (dispSubstitute x) dispSourceB=evalR 41 x dispListB :=
  disp_fold_apply x dispSourceB dispListB disp_valid_B disp_norm_B

#print axioms disp_valid_B
#print axioms disp_norm_B
#print axioms disp_read_B

theorem disp_valid_D : dispValid dispSourceD=true := by decide +kernel

theorem disp_norm_D : dispFold dispSourceD=dispListD := by decide +kernel

theorem disp_read_D (x : ℕ→E) :
    evalR 41 (dispSubstitute x) dispSourceD=evalR 41 x dispListD :=
  disp_fold_apply x dispSourceD dispListD disp_valid_D disp_norm_D

#print axioms disp_valid_D
#print axioms disp_norm_D
#print axioms disp_read_D
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
