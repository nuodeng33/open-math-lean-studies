import ShiftLabel.Coeff
import ShiftLabel.Reduced

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

variable {E : Type*} [CommRing E] [Algebra ℚ E]

theorem decomp10 : step5r10 =
    (mergeRat (mergeRat (mulTermRat 0 1 (cr 2)) (mulTermRat 1073741824 1 (cr 3))) (mergeRat (mulTermRat 281474976710656 1 (cr 4)) (mulTermRat 1 1 (cr 5)))) := by decide +kernel
theorem term2 (x : ℕ → E) : evalR 41 x (mulTermRat 0 1 (cr 2)) =
    cv x 2 := by
  have h : evalMKey x 41 0 0 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=0) (by decide +kernel) 1 (cr 2)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term3 (x : ℕ → E) : evalR 41 x (mulTermRat 1073741824 1 (cr 3)) =
    x 5 * cv x 3 := by
  have h : evalMKey x 41 0 1073741824 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=1073741824) (by decide +kernel) 1 (cr 3)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term4 (x : ℕ → E) : evalR 41 x (mulTermRat 281474976710656 1 (cr 4)) =
    x 8 * cv x 4 := by
  have h : evalMKey x 41 0 281474976710656 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281474976710656) (by decide +kernel) 1 (cr 4)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term5 (x : ℕ → E) : evalR 41 x (mulTermRat 1 1 (cr 5)) =
    x 0 * cv x 5 := by
  have h : evalMKey x 41 0 1 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=1) (by decide +kernel) 1 (cr 5)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem grouped10 (x : ℕ → E) : evalR 41 x step5r10 =
    cv x 2 +
      x 5 * cv x 3 +
      x 8 * cv x 4 +
      x 0 * cv x 5 := by
  rw [decomp10]
  simp only [evalR_merge, term2, term3, term4, term5, add_assoc]

#print axioms grouped10


end
end MultiplicationBudget.Ch3Shift
