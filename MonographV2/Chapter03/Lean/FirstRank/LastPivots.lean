import FirstRank.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

variable {E : Type} [Field E]

theorem last_h [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (_hy : z.y = 0) (_hf : z.f = 1) :
    z.h = 0 := by
  have he := H.r13
  rw [row13,hm] at he
  linear_combination he/3

theorem last_j [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.j = 0 := by
  have he := H.r12
  rw [row12,hm,hy,last_h z H hm hy hf] at he
  linear_combination he

theorem last_w [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.w = 0 := by
  have he := H.r11
  rw [row11,hm,hy,last_h z H hm hy hf,last_j z H hm hy hf] at he
  linear_combination he/2

theorem last_x [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.x = -2 := by
  have he := H.r10
  rw [row10,hm,hy,hf,last_h z H hm hy hf,last_j z H hm hy hf,last_w z H hm hy hf] at he
  linear_combination he

theorem last_a [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.a = 0 := by
  have he := H.r8
  rw [row8,hm,hy,hf,last_h z H hm hy hf,last_j z H hm hy hf,last_w z H hm hy hf,last_x z H hm hy hf] at he
  linear_combination he

theorem last_o [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.o = -z.p := by
  have he := H.r6
  rw [row6,hm,hy,hf,last_h z H hm hy hf,last_j z H hm hy hf,last_w z H hm hy hf,last_x z H hm hy hf,last_a z H hm hy hf] at he
  linear_combination he

theorem last_q [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.q = -z.A*z.p + z.K*z.p := by
  have he := H.r5
  rw [row5,hm,hy,hf,last_h z H hm hy hf,last_j z H hm hy hf,last_w z H hm hy hf,last_x z H hm hy hf,last_a z H hm hy hf,last_o z H hm hy hf] at he
  linear_combination he

theorem last_b [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.b = z.A^2*z.p - z.A*z.K*z.p - z.B*z.p + z.M*z.p := by
  have he := H.r4
  rw [row4,hm,hy,hf,last_h z H hm hy hf,last_j z H hm hy hf,last_w z H hm hy hf,last_x z H hm hy hf,last_a z H hm hy hf,last_o z H hm hy hf,last_q z H hm hy hf] at he
  linear_combination he

theorem last_r [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.r = -z.A^2*z.B*z.p + z.A*z.B*z.K*z.p + z.A*z.C1*z.p + z.B^2*z.p - z.B*z.M*z.p - z.C0*z.p - z.C1*z.K*z.p + z.I*z.p := by
  have he := H.r2
  rw [row2,hm,hy,hf,last_h z H hm hy hf,last_j z H hm hy hf,last_w z H hm hy hf,last_x z H hm hy hf,last_a z H hm hy hf,last_o z H hm hy hf,last_q z H hm hy hf,last_b z H hm hy hf] at he
  linear_combination he

theorem last_s [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.s = -z.A^2*z.C1*z.p + z.A*z.C0*z.p + z.A*z.C1*z.K*z.p + z.B*z.C1*z.p - z.C0*z.K*z.p - z.C1*z.M*z.p + z.J*z.p := by
  have he := H.r1
  rw [row1,hf,last_h z H hm hy hf,last_j z H hm hy hf,last_w z H hm hy hf,last_x z H hm hy hf,last_a z H hm hy hf,last_o z H hm hy hf,last_q z H hm hy hf,last_b z H hm hy hf] at he
  linear_combination he

theorem last_rho [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 0) (hf : z.f = 1) :
    z.rho = -z.A^2*z.C0*z.p + z.A*z.C0*z.K*z.p + z.B*z.C0*z.p - z.C0*z.M*z.p + z.L*z.p - z.t := by
  have he := H.r0
  rw [row0,hf,last_j z H hm hy hf,last_x z H hm hy hf,last_a z H hm hy hf,last_o z H hm hy hf,last_b z H hm hy hf] at he
  linear_combination he

#print axioms last_h
#print axioms last_j
#print axioms last_w
#print axioms last_x
#print axioms last_a
#print axioms last_o
#print axioms last_q
#print axioms last_b
#print axioms last_r
#print axioms last_s
#print axioms last_rho

end
end MultiplicationBudget.BReflection.FirstRank
