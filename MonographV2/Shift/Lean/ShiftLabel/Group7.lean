import ShiftLabel.Coeff
import ShiftLabel.Reduced

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

variable {E : Type*} [CommRing E] [Algebra ℚ E]

theorem decomp7 : step6r7 =
    (mergeRat (mergeRat (mergeRat (mergeRat (mulTermRat 0 1 (cr 16)) (mulTermRat 68719476736 1 (cr 17))) (mergeRat (mulTermRat 1073741824 1 (cr 18)) (mergeRat (mulTermRat 69793218560 1 (cr 19)) (mulTermRat 2147483648 1 (cr 20))))) (mergeRat (mergeRat (mulTermRat 70866960384 1 (cr 21)) (mergeRat (mulTermRat 3221225472 1 (cr 22)) (mulTermRat 71940702208 1 (cr 23)))) (mergeRat (mulTermRat 4294967296 1 (cr 24)) (mergeRat (mulTermRat 281474976710656 1 (cr 25)) (mulTermRat 281543696187392 1 (cr 26)))))) (mergeRat (mergeRat (mergeRat (mulTermRat 281476050452480 1 (cr 27)) (mulTermRat 281544769929216 1 (cr 28))) (mergeRat (mulTermRat 281477124194304 1 (cr 29)) (mergeRat (mulTermRat 562949953421312 1 (cr 30)) (mulTermRat 1 1 (cr 31))))) (mergeRat (mergeRat (mulTermRat 68719476737 1 (cr 32)) (mergeRat (mulTermRat 1073741825 1 (cr 33)) (mulTermRat 69793218561 1 (cr 34)))) (mergeRat (mulTermRat 2147483649 1 (cr 35)) (mergeRat (mulTermRat 281474976710657 1 (cr 36)) (mulTermRat 2 1 (cr 37))))))) := by decide +kernel
theorem term16 (x : ℕ → E) : evalR 41 x (mulTermRat 0 1 (cr 16)) =
    cv x 16 := by
  have h : evalMKey x 41 0 0 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=0) (by decide +kernel) 1 (cr 16)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term17 (x : ℕ → E) : evalR 41 x (mulTermRat 68719476736 1 (cr 17)) =
    x 6 * cv x 17 := by
  have h : evalMKey x 41 0 68719476736 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=68719476736) (by decide +kernel) 1 (cr 17)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term18 (x : ℕ → E) : evalR 41 x (mulTermRat 1073741824 1 (cr 18)) =
    x 5 * cv x 18 := by
  have h : evalMKey x 41 0 1073741824 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=1073741824) (by decide +kernel) 1 (cr 18)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term19 (x : ℕ → E) : evalR 41 x (mulTermRat 69793218560 1 (cr 19)) =
    x 5 * x 6 * cv x 19 := by
  have h : evalMKey x 41 0 69793218560 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=69793218560) (by decide +kernel) 1 (cr 19)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term20 (x : ℕ → E) : evalR 41 x (mulTermRat 2147483648 1 (cr 20)) =
    x 5 ^ 2 * cv x 20 := by
  have h : evalMKey x 41 0 2147483648 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 2 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=2147483648) (by decide +kernel) 1 (cr 20)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term21 (x : ℕ → E) : evalR 41 x (mulTermRat 70866960384 1 (cr 21)) =
    x 5 ^ 2 * x 6 * cv x 21 := by
  have h : evalMKey x 41 0 70866960384 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 2 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=70866960384) (by decide +kernel) 1 (cr 21)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term22 (x : ℕ → E) : evalR 41 x (mulTermRat 3221225472 1 (cr 22)) =
    x 5 ^ 3 * cv x 22 := by
  have h : evalMKey x 41 0 3221225472 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 3 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=3221225472) (by decide +kernel) 1 (cr 22)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term23 (x : ℕ → E) : evalR 41 x (mulTermRat 71940702208 1 (cr 23)) =
    x 5 ^ 3 * x 6 * cv x 23 := by
  have h : evalMKey x 41 0 71940702208 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 3 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=71940702208) (by decide +kernel) 1 (cr 23)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term24 (x : ℕ → E) : evalR 41 x (mulTermRat 4294967296 1 (cr 24)) =
    x 5 ^ 4 * cv x 24 := by
  have h : evalMKey x 41 0 4294967296 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 4 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=4294967296) (by decide +kernel) 1 (cr 24)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term25 (x : ℕ → E) : evalR 41 x (mulTermRat 281474976710656 1 (cr 25)) =
    x 8 * cv x 25 := by
  have h : evalMKey x 41 0 281474976710656 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281474976710656) (by decide +kernel) 1 (cr 25)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term26 (x : ℕ → E) : evalR 41 x (mulTermRat 281543696187392 1 (cr 26)) =
    x 8 * x 6 * cv x 26 := by
  have h : evalMKey x 41 0 281543696187392 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281543696187392) (by decide +kernel) 1 (cr 26)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term27 (x : ℕ → E) : evalR 41 x (mulTermRat 281476050452480 1 (cr 27)) =
    x 8 * x 5 * cv x 27 := by
  have h : evalMKey x 41 0 281476050452480 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281476050452480) (by decide +kernel) 1 (cr 27)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term28 (x : ℕ → E) : evalR 41 x (mulTermRat 281544769929216 1 (cr 28)) =
    x 8 * x 5 * x 6 * cv x 28 := by
  have h : evalMKey x 41 0 281544769929216 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281544769929216) (by decide +kernel) 1 (cr 28)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term29 (x : ℕ → E) : evalR 41 x (mulTermRat 281477124194304 1 (cr 29)) =
    x 8 * x 5 ^ 2 * cv x 29 := by
  have h : evalMKey x 41 0 281477124194304 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 2 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281477124194304) (by decide +kernel) 1 (cr 29)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term30 (x : ℕ → E) : evalR 41 x (mulTermRat 562949953421312 1 (cr 30)) =
    x 8 ^ 2 * cv x 30 := by
  have h : evalMKey x 41 0 562949953421312 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 2 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=562949953421312) (by decide +kernel) 1 (cr 30)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term31 (x : ℕ → E) : evalR 41 x (mulTermRat 1 1 (cr 31)) =
    x 0 * cv x 31 := by
  have h : evalMKey x 41 0 1 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=1) (by decide +kernel) 1 (cr 31)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term32 (x : ℕ → E) : evalR 41 x (mulTermRat 68719476737 1 (cr 32)) =
    x 0 * x 6 * cv x 32 := by
  have h : evalMKey x 41 0 68719476737 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=68719476737) (by decide +kernel) 1 (cr 32)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term33 (x : ℕ → E) : evalR 41 x (mulTermRat 1073741825 1 (cr 33)) =
    x 0 * x 5 * cv x 33 := by
  have h : evalMKey x 41 0 1073741825 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=1073741825) (by decide +kernel) 1 (cr 33)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term34 (x : ℕ → E) : evalR 41 x (mulTermRat 69793218561 1 (cr 34)) =
    x 0 * x 5 * x 6 * cv x 34 := by
  have h : evalMKey x 41 0 69793218561 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 1 * (x 6 ^ 1 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=69793218561) (by decide +kernel) 1 (cr 34)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term35 (x : ℕ → E) : evalR 41 x (mulTermRat 2147483649 1 (cr 35)) =
    x 0 * x 5 ^ 2 * cv x 35 := by
  have h : evalMKey x 41 0 2147483649 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 2 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=2147483649) (by decide +kernel) 1 (cr 35)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term36 (x : ℕ → E) : evalR 41 x (mulTermRat 281474976710657 1 (cr 36)) =
    x 0 * x 8 * cv x 36 := by
  have h : evalMKey x 41 0 281474976710657 = x 0 ^ 1 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=281474976710657) (by decide +kernel) 1 (cr 36)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem term37 (x : ℕ → E) : evalR 41 x (mulTermRat 2 1 (cr 37)) =
    x 0 ^ 2 * cv x 37 := by
  have h : evalMKey x 41 0 2 = x 0 ^ 2 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 0 * (evalMKey x 32 9 0))))))))) := rfl
  rw [evalR_mulTerm 41 x (d1:=4) (d2:=10) (by decide) (m:=2) (by decide +kernel) 1 (cr 37)
    (by decide +kernel), h, evalMKey_zero,map_one]
  unfold cv
  ring

theorem grouped7 (x : ℕ → E) : evalR 41 x step6r7 =
    cv x 16 +
      x 6 * cv x 17 +
      x 5 * cv x 18 +
      x 5 * x 6 * cv x 19 +
      x 5 ^ 2 * cv x 20 +
      x 5 ^ 2 * x 6 * cv x 21 +
      x 5 ^ 3 * cv x 22 +
      x 5 ^ 3 * x 6 * cv x 23 +
      x 5 ^ 4 * cv x 24 +
      x 8 * cv x 25 +
      x 8 * x 6 * cv x 26 +
      x 8 * x 5 * cv x 27 +
      x 8 * x 5 * x 6 * cv x 28 +
      x 8 * x 5 ^ 2 * cv x 29 +
      x 8 ^ 2 * cv x 30 +
      x 0 * cv x 31 +
      x 0 * x 6 * cv x 32 +
      x 0 * x 5 * cv x 33 +
      x 0 * x 5 * x 6 * cv x 34 +
      x 0 * x 5 ^ 2 * cv x 35 +
      x 0 * x 8 * cv x 36 +
      x 0 ^ 2 * cv x 37 := by
  rw [decomp7]
  simp only [evalR_merge, term16, term17, term18, term19, term20, term21, term22, term23, term24, term25, term26, term27, term28, term29, term30, term31, term32, term33, term34, term35, term36, term37, add_assoc]

#print axioms grouped7


end
end MultiplicationBudget.Ch3Shift
