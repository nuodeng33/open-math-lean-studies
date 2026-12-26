import FirstRank.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

variable {E : Type} [Field E]

theorem middle_h [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (_hy : z.y = 1) :
    z.h = 0 := by
  have he := H.r13
  rw [row13,hm] at he
  linear_combination he/3

theorem middle_j [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.j = -2 := by
  have he := H.r12
  rw [row12,hm,hy,middle_h z H hm hy] at he
  linear_combination he

theorem middle_w [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.w = -z.A + z.K := by
  have he := H.r11
  rw [row11,hm,hy,middle_h z H hm hy,middle_j z H hm hy] at he
  linear_combination he/2

theorem middle_x [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.x = 2*z.A^2 - 2*z.A*z.K - 2*z.B + 2*z.M + 3*z.a - 2*z.f := by
  have he := H.r10
  rw [row10,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy] at he
  linear_combination he

theorem middle_N [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.N = z.A^3 - z.A^2*z.K - 2*z.A*z.B + z.A*z.M + z.B*z.K + z.C1 := by
  have he := H.r9
  rw [row9,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy,middle_x z H hm hy] at he
  linear_combination -he/2

theorem middle_p [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.p = 2*z.A^2*z.B - z.A^2*z.a - 2*z.A*z.B*z.K - 2*z.A*z.C1 + z.A*z.K*z.a - 2*z.B^2 + 2*z.B*z.M + z.B*z.a + 2*z.C0 + 2*z.C1*z.K - 2*z.I - z.M*z.a + z.a*z.f := by
  have he := H.r8
  rw [row8,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy,middle_x z H hm hy,middle_N z H hm hy] at he
  linear_combination -he

theorem middle_q [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.q = -2*z.A^3*z.a + 2*z.A^2*z.C1 + 3*z.A^2*z.K*z.a + 2*z.A*z.B*z.a - 2*z.A*z.C0 - 2*z.A*z.C1*z.K - z.A*z.K^2*z.a - 2*z.A*z.M*z.a + 2*z.A*z.a*z.f - 2*z.B*z.C1 - z.B*z.K*z.a + 2*z.C0*z.K + 2*z.C1*z.M - 2*z.J + z.K*z.M*z.a - z.K*z.a*z.f := by
  have he := H.r7
  rw [row7,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy,middle_x z H hm hy,middle_N z H hm hy,middle_p z H hm hy] at he
  linear_combination -he

theorem middle_o [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.o = 2*z.A^4*z.B - 4*z.A^3*z.B*z.K - 2*z.A^3*z.C1 - z.A^3*z.K*z.a - 4*z.A^2*z.B^2 + 2*z.A^2*z.B*z.K^2 + 4*z.A^2*z.B*z.M + 2*z.A^2*z.B*z.a - 2*z.A^2*z.B*z.f + 4*z.A^2*z.C1*z.K - 2*z.A^2*z.I + 2*z.A^2*z.K^2*z.a - 2*z.A^2*z.M*z.a + z.A^2*z.a*z.f + 4*z.A*z.B^2*z.K + 2*z.A*z.B*z.C1 - 4*z.A*z.B*z.K*z.M - z.A*z.B*z.K*z.a + 2*z.A*z.B*z.K*z.f - 2*z.A*z.C1*z.K^2 - 2*z.A*z.C1*z.M + z.A*z.C1*z.a + 2*z.A*z.C1*z.f + 2*z.A*z.I*z.K - z.A*z.K^3*z.a + z.A*z.K*z.M*z.a + 2*z.B^3 - 4*z.B^2*z.M - 2*z.B^2*z.a + 2*z.B^2*z.f - 2*z.B*z.C1*z.K + 2*z.B*z.I - z.B*z.K^2*z.a + 2*z.B*z.M^2 + 4*z.B*z.M*z.a - 2*z.B*z.M*z.f - 4*z.B*z.a*z.f - z.C0*z.a - 2*z.C0*z.f + 2*z.C1*z.K*z.M - z.C1*z.K*z.a - 2*z.C1*z.K*z.f - 2*z.I*z.M + z.I*z.a + 2*z.I*z.f + z.K^2*z.M*z.a - z.K^2*z.a*z.f + 2*z.L - 2*z.M^2*z.a + 3*z.M*z.a*z.f - z.a*z.f^2 + z.b := by
  have he := H.r6
  rw [row6,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy,middle_x z H hm hy,middle_N z H hm hy,middle_p z H hm hy,middle_q z H hm hy] at he
  linear_combination he

theorem middle_r [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.r = -2*z.A^3*z.J - 2*z.A^2*z.B*z.I - 2*z.A^2*z.C0*z.M + 2*z.A^2*z.C0*z.a - 2*z.A^2*z.C1*z.N + 2*z.A^2*z.J*z.K + z.A^2*z.b + 2*z.A*z.B*z.C1*z.a + 2*z.A*z.B*z.I*z.K + 4*z.A*z.B*z.J + z.A*z.B*z.q + 2*z.A*z.C0*z.K*z.M - 2*z.A*z.C0*z.K*z.a + 2*z.A*z.C0*z.N + 2*z.A*z.C1*z.I + 2*z.A*z.C1*z.K*z.N - 2*z.A*z.C1*z.a*z.f + z.A*z.C1*z.p - 2*z.A*z.J*z.M + z.A*z.J*z.a - z.A*z.K*z.b - z.A*z.f*z.q + 2*z.B^2*z.I - z.B^2*z.a*z.f + 2*z.B*z.C0*z.M - 2*z.B*z.C0*z.a - 2*z.B*z.C1*z.K*z.a + 2*z.B*z.C1*z.N - 2*z.B*z.I*z.M + z.B*z.I*z.a - 2*z.B*z.J*z.K - z.B*z.K*z.q - z.B*z.b - z.B*z.f*z.p - 2*z.C0*z.I - 2*z.C0*z.K*z.N - 2*z.C0*z.M^2 + z.C0*z.M*z.a - 2*z.C0*z.a*z.f - z.C0*z.p - z.C1^2*z.a - 2*z.C1*z.I*z.K - 2*z.C1*z.J - z.C1*z.K*z.p - 2*z.C1*z.M*z.N + z.C1*z.N*z.a - z.C1*z.q + 2*z.I^2 + 2*z.I*z.p + 4*z.J*z.N + 2*z.L*z.M + z.L*z.a + 2*z.M*z.b - z.M*z.o + 2*z.N*z.q - z.b*z.f := by
  have he := H.r4
  rw [row4,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy,middle_x z H hm hy] at he
  linear_combination he

theorem middle_s [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.s = -2*z.A^3*z.L - 2*z.A^2*z.B*z.J - 2*z.A^2*z.C0*z.N - 2*z.A^2*z.C1*z.I + 2*z.A^2*z.K*z.L + 2*z.A*z.B*z.C0*z.a + 2*z.A*z.B*z.J*z.K + 4*z.A*z.B*z.L + z.A*z.B*z.b + 2*z.A*z.C0*z.I + 2*z.A*z.C0*z.K*z.N - 2*z.A*z.C0*z.a*z.f + z.A*z.C0*z.p + z.A*z.C1^2*z.a + 2*z.A*z.C1*z.I*z.K + 2*z.A*z.C1*z.J + z.A*z.C1*z.q - 2*z.A*z.L*z.M + z.A*z.L*z.a - z.A*z.b*z.f + z.A*z.r + 2*z.B^2*z.J - 2*z.B*z.C0*z.K*z.a + 2*z.B*z.C0*z.N + 2*z.B*z.C1*z.I - 2*z.B*z.C1*z.a*z.f - 2*z.B*z.J*z.M + z.B*z.J*z.a - 2*z.B*z.K*z.L - z.B*z.K*z.b - z.B*z.f*z.q - 2*z.C0*z.C1*z.a - 2*z.C0*z.I*z.K - 2*z.C0*z.J - z.C0*z.K*z.p - 2*z.C0*z.M*z.N + z.C0*z.N*z.a - z.C0*z.q - z.C1^2*z.K*z.a - 2*z.C1*z.I*z.M + z.C1*z.I*z.a - 2*z.C1*z.J*z.K - z.C1*z.K*z.q - 2*z.C1*z.L - z.C1*z.b - z.C1*z.f*z.p + 4*z.I*z.J + 2*z.I*z.q + 2*z.J*z.p - z.K*z.r + 4*z.L*z.N + 2*z.N*z.b - z.N*z.o := by
  have he := H.r3
  rw [row3,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy,middle_x z H hm hy] at he
  linear_combination he

theorem middle_t [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.t = -2*z.A^2*z.B*z.L - 2*z.A^2*z.C0*z.I - 2*z.A^2*z.C1*z.J + 2*z.A*z.B*z.K*z.L + 2*z.A*z.C0*z.C1*z.a + 2*z.A*z.C0*z.I*z.K + 2*z.A*z.C0*z.J + z.A*z.C0*z.q + 2*z.A*z.C1*z.J*z.K + 2*z.A*z.C1*z.L + z.A*z.C1*z.b + z.A*z.s + 2*z.B^2*z.L + 2*z.B*z.C0*z.I - 2*z.B*z.C0*z.a*z.f + 2*z.B*z.C1*z.J - 2*z.B*z.L*z.M + z.B*z.L*z.a - z.B*z.b*z.f - z.C0^2*z.a - 2*z.C0*z.C1*z.K*z.a - 2*z.C0*z.I*z.M + z.C0*z.I*z.a - 2*z.C0*z.J*z.K - z.C0*z.K*z.q - 2*z.C0*z.L - z.C0*z.b - z.C0*z.f*z.p - z.C1^2*z.a*z.f - 2*z.C1*z.J*z.M + z.C1*z.J*z.a - 2*z.C1*z.K*z.L - z.C1*z.K*z.b - z.C1*z.f*z.q + 4*z.I*z.L + 2*z.I*z.b - z.I*z.o + 2*z.J^2 + 2*z.J*z.q - z.K*z.s + 2*z.L*z.p - z.f*z.r := by
  have he := H.r2
  rw [row2,hm,hy,middle_h z H hm hy,middle_j z H hm hy,middle_w z H hm hy,middle_x z H hm hy] at he
  linear_combination he

theorem middle_rho [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 0) (hy : z.y = 1) :
    z.rho = -2*z.A^2*z.C0*z.L + 2*z.A*z.C0*z.K*z.L + 2*z.B*z.C0*z.L - z.C0^2*z.a*z.f - 2*z.C0*z.L*z.M + z.C0*z.L*z.a - z.C0*z.b*z.f + 2*z.L^2 + 2*z.L*z.b - z.L*z.o - z.f*z.t + 2*z.g := by
  have he := H.r0
  rw [row0,middle_j z H hm hy,middle_x z H hm hy] at he
  linear_combination he

#print axioms middle_h
#print axioms middle_j
#print axioms middle_w
#print axioms middle_x
#print axioms middle_N
#print axioms middle_p
#print axioms middle_q
#print axioms middle_o
#print axioms middle_r
#print axioms middle_s
#print axioms middle_t
#print axioms middle_rho

end
end MultiplicationBudget.BReflection.FirstRank
