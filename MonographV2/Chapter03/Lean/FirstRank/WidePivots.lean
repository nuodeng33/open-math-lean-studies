import FirstRank.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

variable {E : Type} [Field E]

theorem wide_h [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.h = -4*z.A + 2*z.K := by
  have he := H.r13
  rw [row13,hm] at he
  linear_combination he/3

theorem wide_j [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.j = -10*z.A^2 - 8*z.A*z.K - 2*z.A*z.h - 2*z.B + 6*z.K^2 - 4*z.K*z.h + 2*z.M + 3*z.a - 2*z.y := by
  have he := H.r12
  rw [row12,hm] at he
  linear_combination he

theorem wide_w [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.w = (-10*z.A^2*z.K - 10*z.A*z.B + 4*z.A*z.K^2 - 2*z.A*z.K*z.h - 12*z.A*z.M - 3*z.A*z.a - 2*z.A*z.y + 2*z.B*z.K - 2*z.B*z.h - 2*z.C1 - z.K^2*z.h + 8*z.K*z.M + 6*z.K*z.a - 2*z.K*z.j - 2*z.K*z.y - 4*z.M*z.h + 2*z.N - 3*z.a*z.h)/2 := by
  have he := H.r11
  rw [row11,hm] at he
  linear_combination he/2

theorem wide_x [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.x = -10*z.A^2*z.M - 11*z.A^2*z.a - 10*z.A*z.B*z.K - 10*z.A*z.C1 + 4*z.A*z.K*z.M + 8*z.A*z.K*z.a - 2*z.A*z.K*z.y - 2*z.A*z.M*z.h - 12*z.A*z.N - 4*z.A*z.a*z.h - 2*z.A*z.w + 4*z.B*z.K^2 - 2*z.B*z.K*z.h - 2*z.B*z.M + 2*z.B*z.a - 2*z.B*z.y - 2*z.C0 + 2*z.C1*z.K - 2*z.C1*z.h + 2*z.I - z.K^2*z.j - 2*z.K*z.M*z.h + 8*z.K*z.N - 2*z.K*z.a*z.h - 2*z.K*z.w + 2*z.M^2 + 4*z.M*z.a - 2*z.M*z.j - 2*z.M*z.y - 4*z.N*z.h - 2*z.a*z.j - z.a*z.y - 2*z.f + z.p := by
  have he := H.r10
  rw [row10,hm] at he
  linear_combination he

theorem wide_q [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.q = 5*z.A^3*z.a - 2*z.A^2*z.K*z.a + 10*z.A^2*z.N + z.A^2*z.a*z.h + 10*z.A*z.B*z.M + 12*z.A*z.B*z.a + 10*z.A*z.C0 + 10*z.A*z.C1*z.K + 12*z.A*z.I - 4*z.A*z.K*z.N + 2*z.A*z.K*z.a*z.h + 2*z.A*z.K*z.w - 4*z.A*z.M*z.a + 2*z.A*z.M*z.y + 2*z.A*z.N*z.h + 2*z.A*z.a*z.j + 2*z.A*z.a*z.y + 2*z.A*z.f + 6*z.A*z.p + z.A*z.x - 4*z.B*z.K*z.M - 8*z.B*z.K*z.a + 2*z.B*z.K*z.y + 2*z.B*z.M*z.h + 2*z.B*z.N + 4*z.B*z.a*z.h + 2*z.B*z.w - 2*z.C0*z.K + 2*z.C0*z.h - 4*z.C1*z.K^2 + 2*z.C1*z.K*z.h + 2*z.C1*z.M - 2*z.C1*z.a + 2*z.C1*z.y - 8*z.I*z.K + 4*z.I*z.h - 2*z.J + 2*z.K*z.M*z.j + 2*z.K*z.N*z.h + 2*z.K*z.a*z.j + 2*z.K*z.f - 4*z.K*z.p + z.K*z.x + z.M^2*z.h - 4*z.M*z.N + 2*z.M*z.a*z.h + 2*z.M*z.w - 4*z.N*z.a + 2*z.N*z.j + 2*z.N*z.y + z.a*z.w + 2*z.h*z.p := by
  have he := H.r9
  rw [row9,hm] at he
  linear_combination -he

theorem wide_b [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.b = 10*z.A^2*z.B*z.a + 10*z.A^2*z.I + z.A^2*z.a*z.y + 5*z.A^2*z.p - 4*z.A*z.B*z.K*z.a + 10*z.A*z.B*z.N + 2*z.A*z.B*z.a*z.h + 10*z.A*z.C0*z.K + 10*z.A*z.C1*z.M + 12*z.A*z.C1*z.a - 4*z.A*z.I*z.K + 2*z.A*z.I*z.h + 12*z.A*z.J + 2*z.A*z.K*z.a*z.j + 2*z.A*z.K*z.f - 2*z.A*z.K*z.p + z.A*z.K*z.x + 2*z.A*z.M*z.a*z.h + 2*z.A*z.M*z.w - 4*z.A*z.N*z.a + 2*z.A*z.N*z.y + 2*z.A*z.a*z.w + z.A*z.h*z.p + 6*z.A*z.q + z.B^2*z.a + 2*z.B*z.I - 4*z.B*z.K*z.N + 2*z.B*z.K*z.a*z.h + 2*z.B*z.K*z.w - 4*z.B*z.M*z.a + 2*z.B*z.M*z.y + 2*z.B*z.N*z.h + 2*z.B*z.a*z.j + 2*z.B*z.a*z.y + 2*z.B*z.f + z.B*z.p + z.B*z.x - 4*z.C0*z.K^2 + 2*z.C0*z.K*z.h + 2*z.C0*z.M - 2*z.C0*z.a + 2*z.C0*z.y - 4*z.C1*z.K*z.M - 8*z.C1*z.K*z.a + 2*z.C1*z.K*z.y + 2*z.C1*z.M*z.h + 2*z.C1*z.N + 4*z.C1*z.a*z.h + 2*z.C1*z.w + 2*z.I*z.K*z.h - 4*z.I*z.M - 4*z.I*z.a + 2*z.I*z.j + 2*z.I*z.y - 8*z.J*z.K + 4*z.J*z.h + 2*z.K*z.N*z.j + z.K*z.h*z.p - 4*z.K*z.q - 2*z.L + z.M^2*z.j + 2*z.M*z.N*z.h + 2*z.M*z.a*z.j + 2*z.M*z.f - 2*z.M*z.p + z.M*z.x - 2*z.N^2 + 2*z.N*z.a*z.h + 2*z.N*z.w + z.a*z.f + 2*z.h*z.q + z.j*z.p + z.p*z.y := by
  have he := H.r8
  rw [row8,hm] at he
  linear_combination -he

theorem wide_r [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.r = -10*z.A^2*z.C0*z.a - 10*z.A^2*z.L - z.A^2*z.a*z.f - 5*z.A^2*z.b - 10*z.A*z.B*z.C1*z.a - 10*z.A*z.B*z.J - 2*z.A*z.B*z.a*z.w - 5*z.A*z.B*z.q + 4*z.A*z.C0*z.K*z.a - 10*z.A*z.C0*z.N - 2*z.A*z.C0*z.a*z.h - 10*z.A*z.C1*z.I - 2*z.A*z.C1*z.a*z.y - 5*z.A*z.C1*z.p - 2*z.A*z.I*z.a*z.h - 2*z.A*z.I*z.w + 4*z.A*z.J*z.a - 2*z.A*z.J*z.y + 4*z.A*z.K*z.L + 2*z.A*z.K*z.b - 2*z.A*z.L*z.h - 2*z.A*z.N*z.a*z.j - 2*z.A*z.N*z.f - z.A*z.N*z.x - z.A*z.b*z.h - z.A*z.p*z.w - z.A*z.q*z.y - z.B^2*z.a*z.y - 2*z.B*z.C0*z.a + 4*z.B*z.C1*z.K*z.a - 2*z.B*z.C1*z.a*z.h + 4*z.B*z.I*z.a - 2*z.B*z.I*z.y + 4*z.B*z.J*z.K - 2*z.B*z.J*z.h + 2*z.B*z.K*z.q - 2*z.B*z.L - 2*z.B*z.M*z.a*z.j - 2*z.B*z.M*z.f - z.B*z.M*z.x - 2*z.B*z.N*z.a*z.h - 2*z.B*z.N*z.w - 2*z.B*z.a*z.f - z.B*z.b - z.B*z.h*z.q - z.B*z.p*z.y - 2*z.C0*z.I + 4*z.C0*z.K*z.N - 2*z.C0*z.K*z.a*z.h - 2*z.C0*z.K*z.w + 4*z.C0*z.M*z.a - 2*z.C0*z.M*z.y - 2*z.C0*z.N*z.h - 2*z.C0*z.a*z.j - 2*z.C0*z.a*z.y - 2*z.C0*z.f - z.C0*z.p - z.C0*z.x - z.C1^2*z.a + 4*z.C1*z.I*z.K - 2*z.C1*z.I*z.h - 2*z.C1*z.J - 2*z.C1*z.K*z.a*z.j - 2*z.C1*z.K*z.f + 2*z.C1*z.K*z.p - z.C1*z.K*z.x - 2*z.C1*z.M*z.a*z.h - 2*z.C1*z.M*z.w + 4*z.C1*z.N*z.a - 2*z.C1*z.N*z.y - 2*z.C1*z.a*z.w - z.C1*z.h*z.p - z.C1*z.q + 2*z.I^2 - 2*z.I*z.M*z.j - 2*z.I*z.N*z.h - 2*z.I*z.a*z.j - 2*z.I*z.f + 2*z.I*z.p - z.I*z.x - 2*z.J*z.K*z.j - 2*z.J*z.M*z.h + 4*z.J*z.N - 2*z.J*z.a*z.h - 2*z.J*z.w - 2*z.K*z.L*z.h - z.K*z.b*z.h - z.K*z.j*z.q + 4*z.L*z.M + 4*z.L*z.a - 2*z.L*z.j - 2*z.L*z.y + 2*z.M*z.b - z.M*z.h*z.q - z.M*z.j*z.p - z.N^2*z.j - z.N*z.h*z.p + 2*z.N*z.q - z.b*z.j - z.b*z.y - z.f*z.p - z.o - z.q*z.w := by
  have he := H.r6
  rw [row6,hm] at he
  linear_combination he

theorem wide_s [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.s = -10*z.A*z.B*z.C0*z.a - 10*z.A*z.B*z.L - 2*z.A*z.B*z.a*z.f - 5*z.A*z.B*z.b - 10*z.A*z.C0*z.I - 2*z.A*z.C0*z.a*z.y - 5*z.A*z.C0*z.p - 5*z.A*z.C1^2*z.a - 10*z.A*z.C1*z.J - 2*z.A*z.C1*z.a*z.w - 5*z.A*z.C1*z.q - 2*z.A*z.I*z.a*z.j - 2*z.A*z.I*z.f - z.A*z.I*z.x - 2*z.A*z.J*z.a*z.h - 2*z.A*z.J*z.w + 4*z.A*z.L*z.a - 2*z.A*z.L*z.y - z.A*z.b*z.y - z.A*z.f*z.p - z.A*z.q*z.w - 5*z.A*z.r - z.B^2*z.a*z.w + 4*z.B*z.C0*z.K*z.a - 2*z.B*z.C0*z.a*z.h - 2*z.B*z.C1*z.a*z.y - 2*z.B*z.I*z.a*z.h - 2*z.B*z.I*z.w + 4*z.B*z.J*z.a - 2*z.B*z.J*z.y + 4*z.B*z.K*z.L + 2*z.B*z.K*z.b - 2*z.B*z.L*z.h - 2*z.B*z.N*z.a*z.j - 2*z.B*z.N*z.f - z.B*z.N*z.x - z.B*z.b*z.h - z.B*z.p*z.w - z.B*z.q*z.y - 2*z.C0*z.C1*z.a + 4*z.C0*z.I*z.K - 2*z.C0*z.I*z.h - 2*z.C0*z.J - 2*z.C0*z.K*z.a*z.j - 2*z.C0*z.K*z.f + 2*z.C0*z.K*z.p - z.C0*z.K*z.x - 2*z.C0*z.M*z.a*z.h - 2*z.C0*z.M*z.w + 4*z.C0*z.N*z.a - 2*z.C0*z.N*z.y - 2*z.C0*z.a*z.w - z.C0*z.h*z.p - z.C0*z.q + 2*z.C1^2*z.K*z.a - z.C1^2*z.a*z.h + 4*z.C1*z.I*z.a - 2*z.C1*z.I*z.y + 4*z.C1*z.J*z.K - 2*z.C1*z.J*z.h + 2*z.C1*z.K*z.q - 2*z.C1*z.L - 2*z.C1*z.M*z.a*z.j - 2*z.C1*z.M*z.f - z.C1*z.M*z.x - 2*z.C1*z.N*z.a*z.h - 2*z.C1*z.N*z.w - 2*z.C1*z.a*z.f - z.C1*z.b - z.C1*z.h*z.q - z.C1*z.p*z.y - z.I^2*z.h + 4*z.I*z.J - 2*z.I*z.N*z.j - z.I*z.h*z.p + 2*z.I*z.q - 2*z.J*z.M*z.j - 2*z.J*z.N*z.h - 2*z.J*z.a*z.j - 2*z.J*z.f + 2*z.J*z.p - z.J*z.x - 2*z.K*z.L*z.j - z.K*z.b*z.j - z.K*z.o + 2*z.K*z.r - 2*z.L*z.M*z.h + 4*z.L*z.N - 2*z.L*z.a*z.h - 2*z.L*z.w - z.M*z.b*z.h - z.M*z.j*z.q + 2*z.N*z.b - z.N*z.h*z.q - z.N*z.j*z.p - z.b*z.w - z.f*z.q - z.h*z.r := by
  have he := H.r5
  rw [row5,hm] at he
  linear_combination he

theorem wide_t [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.t = -10*z.A*z.C0*z.C1*z.a - 10*z.A*z.C0*z.J - 2*z.A*z.C0*z.a*z.w - 5*z.A*z.C0*z.q - 10*z.A*z.C1*z.L - 2*z.A*z.C1*z.a*z.f - 5*z.A*z.C1*z.b - 2*z.A*z.J*z.a*z.j - 2*z.A*z.J*z.f - z.A*z.J*z.x - 2*z.A*z.L*z.a*z.h - 2*z.A*z.L*z.w - z.A*z.b*z.w - z.A*z.f*z.q - 5*z.A*z.s - z.B^2*z.a*z.f - 2*z.B*z.C0*z.a*z.y - 2*z.B*z.C1*z.a*z.w - 2*z.B*z.I*z.a*z.j - 2*z.B*z.I*z.f - z.B*z.I*z.x - 2*z.B*z.J*z.a*z.h - 2*z.B*z.J*z.w + 4*z.B*z.L*z.a - 2*z.B*z.L*z.y - z.B*z.b*z.y - z.B*z.f*z.p - z.B*z.q*z.w - z.C0^2*z.a + 4*z.C0*z.C1*z.K*z.a - 2*z.C0*z.C1*z.a*z.h + 4*z.C0*z.I*z.a - 2*z.C0*z.I*z.y + 4*z.C0*z.J*z.K - 2*z.C0*z.J*z.h + 2*z.C0*z.K*z.q - 2*z.C0*z.L - 2*z.C0*z.M*z.a*z.j - 2*z.C0*z.M*z.f - z.C0*z.M*z.x - 2*z.C0*z.N*z.a*z.h - 2*z.C0*z.N*z.w - 2*z.C0*z.a*z.f - z.C0*z.b - z.C0*z.h*z.q - z.C0*z.p*z.y - z.C1^2*z.a*z.y - 2*z.C1*z.I*z.a*z.h - 2*z.C1*z.I*z.w + 4*z.C1*z.J*z.a - 2*z.C1*z.J*z.y + 4*z.C1*z.K*z.L + 2*z.C1*z.K*z.b - 2*z.C1*z.L*z.h - 2*z.C1*z.N*z.a*z.j - 2*z.C1*z.N*z.f - z.C1*z.N*z.x - z.C1*z.b*z.h - z.C1*z.p*z.w - z.C1*z.q*z.y - z.I^2*z.j - 2*z.I*z.J*z.h + 4*z.I*z.L + 2*z.I*z.b - z.I*z.h*z.q - z.I*z.j*z.p + 2*z.J^2 - 2*z.J*z.N*z.j - z.J*z.h*z.p + 2*z.J*z.q + 2*z.K*z.s - 2*z.L*z.M*z.j - 2*z.L*z.N*z.h - 2*z.L*z.a*z.j - 2*z.L*z.f + 2*z.L*z.p - z.L*z.x - z.M*z.b*z.j - z.M*z.o - z.N*z.b*z.h - z.N*z.j*z.q - z.b*z.f - z.h*z.s - z.r*z.y := by
  have he := H.r4
  rw [row4,hm] at he
  linear_combination he

theorem wide_g [CharZero E] (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.g = (2*z.B*z.C0*z.a*z.f + 2*z.B*z.L*z.a*z.j + 2*z.B*z.L*z.f + z.B*z.L*z.x + z.B*z.b*z.f + z.C0^2*z.a*z.y + 2*z.C0*z.C1*z.a*z.w + 2*z.C0*z.I*z.a*z.j + 2*z.C0*z.I*z.f + z.C0*z.I*z.x + 2*z.C0*z.J*z.a*z.h + 2*z.C0*z.J*z.w - 4*z.C0*z.L*z.a + 2*z.C0*z.L*z.y + z.C0*z.b*z.y + z.C0*z.f*z.p + z.C0*z.q*z.w + z.C1^2*z.a*z.f + 2*z.C1*z.J*z.a*z.j + 2*z.C1*z.J*z.f + z.C1*z.J*z.x + 2*z.C1*z.L*z.a*z.h + 2*z.C1*z.L*z.w + z.C1*z.b*z.w + z.C1*z.f*z.q + 2*z.I*z.L*z.j + z.I*z.b*z.j + z.I*z.o + z.J^2*z.j + 2*z.J*z.L*z.h + z.J*z.b*z.h + z.J*z.j*z.q - 2*z.L^2 - 2*z.L*z.b + z.L*z.h*z.q + z.L*z.j*z.p + z.f*z.r + z.s*z.w + z.t*z.y)/2 := by
  have he := H.r2
  rw [row2,hm] at he
  linear_combination -he/2

theorem wide_rho [CharZero E] (z : Point E) (H : Kernel z) (_hm : z.m = 1) :
    z.rho = -z.C0^2*z.a*z.f - 2*z.C0*z.L*z.a*z.j - 2*z.C0*z.L*z.f - z.C0*z.L*z.x - z.C0*z.b*z.f - z.L^2*z.j - z.L*z.b*z.j - z.L*z.o - z.f*z.t - z.g*z.j := by
  have he := H.r0
  rw [row0] at he
  linear_combination he

#print axioms wide_h
#print axioms wide_j
#print axioms wide_w
#print axioms wide_x
#print axioms wide_q
#print axioms wide_b
#print axioms wide_r
#print axioms wide_s
#print axioms wide_t
#print axioms wide_g
#print axioms wide_rho

end
end MultiplicationBudget.BReflection.FirstRank
