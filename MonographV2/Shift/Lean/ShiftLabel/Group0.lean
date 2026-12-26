import ShiftLabel.Coeff
import ShiftLabel.Reduced

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

variable {E : Type*} [CommRing E] [Algebra ℚ E]

theorem decomp0 : rawResidue0 =
    (mergeRat (mulTermRat 281474976710656 1 (cr 0)) (mulTermRat 1 1 (cr 1))) := by decide +kernel
theorem term0 (x : ℕ → E) : evalR 41 x (mulTermRat 281474976710656 1 (cr 0)) =
    x 8 * cv x 0 := by
  have h : evalMKey x 41 0 281474976710656 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281474976710656) (by decide +kernel) 1 (cr 0)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term1 (x : ℕ → E) : evalR 41 x (mulTermRat 1 1 (cr 1)) =
    x 0 * cv x 1 := by
  have h : evalMKey x 41 0 1 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=1) (by decide +kernel) 1 (cr 1)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem grouped0 (x : ℕ → E) : evalR 41 x rawResidue0 =
    x 8 * cv x 0 +
      x 0 * cv x 1 := by
  rw [decomp0]
  simp only [evalR_merge, term0, term1]

#print axioms grouped0


end
end MultiplicationBudget.Ch3Shift
