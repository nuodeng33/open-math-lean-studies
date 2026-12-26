import FirstRank.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

variable {E : Type} [Field E]

theorem zero_h [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (_hy : z.y = 0) (_hf : z.f = 0) :
    z.h = 0 := by
  have he := H.r13
  rw [row13,hm] at he
  linear_combination he/3

theorem zero_j [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 0) :
    z.j = 0 := by
  have he := H.r12
  rw [row12,hm,hy,zero_h z H hm hy hf] at he
  linear_combination he

theorem zero_w [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 0) :
    z.w = 0 := by
  have he := H.r11
  rw [row11,hm,hy,zero_h z H hm hy hf,zero_j z H hm hy hf] at he
  linear_combination he/2

theorem zero_x [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 0) :
    z.x = 0 := by
  have he := H.r10
  rw [row10,hm,hy,hf,zero_h z H hm hy hf,zero_j z H hm hy hf,zero_w z H hm hy hf] at he
  linear_combination he

theorem zero_o [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 0) :
    z.o = 0 := by
  have he := H.r6
  rw [row6,hm,hy,hf,zero_h z H hm hy hf,zero_j z H hm hy hf,zero_w z H hm hy hf,zero_x z H hm hy hf] at he
  linear_combination he

theorem zero_rho [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 0) :
    z.rho = 0 := by
  have he := H.r0
  rw [row0,hf,zero_j z H hm hy hf,zero_x z H hm hy hf,zero_o z H hm hy hf] at he
  linear_combination he

#print axioms zero_h
#print axioms zero_j
#print axioms zero_w
#print axioms zero_x
#print axioms zero_o
#print axioms zero_rho

end
end MultiplicationBudget.BReflection.FirstRank
