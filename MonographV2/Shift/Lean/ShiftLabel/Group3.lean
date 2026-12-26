import ShiftLabel.Coeff
import ShiftLabel.Reduced

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

variable {E : Type*} [CommRing E] [Algebra ℚ E]

theorem decomp3 : step6r3 =
    (mergeRat (mergeRat (mergeRat (mulTermRat 0 1 (cr 6)) (mulTermRat 68719476736 1 (cr 7))) (mergeRat (mulTermRat 1073741824 1 (cr 8)) (mergeRat (mulTermRat 69793218560 1 (cr 9)) (mulTermRat 2147483648 1 (cr 10))))) (mergeRat (mergeRat (mulTermRat 70866960384 1 (cr 11)) (mulTermRat 281474976710656 1 (cr 12))) (mergeRat (mulTermRat 281543696187392 1 (cr 13)) (mergeRat (mulTermRat 1 1 (cr 14)) (mulTermRat 68719476737 1 (cr 15)))))) := by decide +kernel
theorem term6 (x : ℕ → E) : evalR 41 x (mulTermRat 0 1 (cr 6)) =
    cv x 6 := by
  have h : evalMKey x 41 0 0 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=0) (by decide +kernel) 1 (cr 6)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term7 (x : ℕ → E) : evalR 41 x (mulTermRat 68719476736 1 (cr 7)) =
    x 6 * cv x 7 := by
  have h : evalMKey x 41 0 68719476736 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=68719476736) (by decide +kernel) 1 (cr 7)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term8 (x : ℕ → E) : evalR 41 x (mulTermRat 1073741824 1 (cr 8)) =
    x 5 * cv x 8 := by
  have h : evalMKey x 41 0 1073741824 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=1073741824) (by decide +kernel) 1 (cr 8)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term9 (x : ℕ → E) : evalR 41 x (mulTermRat 69793218560 1 (cr 9)) =
    x 5 * x 6 * cv x 9 := by
  have h : evalMKey x 41 0 69793218560 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=69793218560) (by decide +kernel) 1 (cr 9)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term10 (x : ℕ → E) : evalR 41 x (mulTermRat 2147483648 1 (cr 10)) =
    x 5 ^ 2 * cv x 10 := by
  have h : evalMKey x 41 0 2147483648 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 2 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=2147483648) (by decide +kernel) 1 (cr 10)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term11 (x : ℕ → E) : evalR 41 x (mulTermRat 70866960384 1 (cr 11)) =
    x 5 ^ 2 * x 6 * cv x 11 := by
  have h : evalMKey x 41 0 70866960384 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 2 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=70866960384) (by decide +kernel) 1 (cr 11)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term12 (x : ℕ → E) : evalR 41 x (mulTermRat 281474976710656 1 (cr 12)) =
    x 8 * cv x 12 := by
  have h : evalMKey x 41 0 281474976710656 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281474976710656) (by decide +kernel) 1 (cr 12)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term13 (x : ℕ → E) : evalR 41 x (mulTermRat 281543696187392 1 (cr 13)) =
    x 8 * x 6 * cv x 13 := by
  have h : evalMKey x 41 0 281543696187392 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281543696187392) (by decide +kernel) 1 (cr 13)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term14 (x : ℕ → E) : evalR 41 x (mulTermRat 1 1 (cr 14)) =
    x 0 * cv x 14 := by
  have h : evalMKey x 41 0 1 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=1) (by decide +kernel) 1 (cr 14)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term15 (x : ℕ → E) : evalR 41 x (mulTermRat 68719476737 1 (cr 15)) =
    x 0 * x 6 * cv x 15 := by
  have h : evalMKey x 41 0 68719476737 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=68719476737) (by decide +kernel) 1 (cr 15)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem grouped3 (x : ℕ → E) : evalR 41 x step6r3 =
    cv x 6 +
      x 6 * cv x 7 +
      x 5 * cv x 8 +
      x 5 * x 6 * cv x 9 +
      x 5 ^ 2 * cv x 10 +
      x 5 ^ 2 * x 6 * cv x 11 +
      x 8 * cv x 12 +
      x 8 * x 6 * cv x 13 +
      x 0 * cv x 14 +
      x 0 * x 6 * cv x 15 := by
  rw [decomp3]
  simp only [evalR_merge, term6, term7, term8, term9, term10, term11, term12, term13, term14, term15, add_assoc]

#print axioms grouped3


end
end MultiplicationBudget.Ch3Shift
