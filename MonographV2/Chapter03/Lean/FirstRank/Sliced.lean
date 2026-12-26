import FirstRank.WidePivots

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

variable {E : Type} [Field E] [CharZero E]

/-- The thirteen homogeneous slice equations in Section 3.5. -/
structure Sliced (z : Point E) (u : E) : Prop where
  eqB : z.B = 2*u^2
  eqC1 : z.C1 = 3*u^3
  eqC0 : z.C0 = 5*u^4
  eqM : z.M = z.K^2 + 7*u^2
  eqN : z.N = z.A^3 + z.K^3 + 11*u^3
  eqI : z.I = 13*u^4
  eqJ : z.J = 17*u^5
  eqL : z.L = z.K^6 + 19*u^6
  eqa : z.a = z.K^2 + 23*u^2
  eqp : z.p = z.A^4 + 29*u^4
  eqy : z.y = 31*u^2
  eqf : z.f = 37*u^4
  eqo : z.o = z.A^8 + 41*u^8

theorem slice_h (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    z.h = -4*z.A + 2*z.K := by
  have he := wide_h z H hm
  linear_combination he

theorem slice_j (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.j = -2*z.A^2 + 4*z.A*z.K + 3*z.K^2 + 17*u^2 := by
  have he := wide_j z H hm
  rw [S.eqB, S.eqM, S.eqa, S.eqy, slice_h z H hm] at he
  linear_combination he

theorem slice_w (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.w = (2*z.A^3 + 2*z.A^2*z.K + 9*z.A*z.K^2 + 169*z.A*u^2 - 6*z.K^3 - 100*z.K*u^2 + 16*u^3)/2 := by
  have he := wide_w z H hm
  rw [S.eqB, S.eqC1, S.eqM, S.eqN, S.eqa, S.eqy, slice_h z H hm, slice_j z u H hm S] at he
  linear_combination he

theorem slice_x (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.x = 3*z.A^4 - 4*z.A^3*z.K + 2*z.A^2*z.K^2 + 52*z.A^2*u^2 - 3*z.A*z.K^3 - 135*z.A*z.K*u^2 + 22*z.A*u^3 - 11*z.K^4 - 230*z.K^2*u^2 - 22*z.K*u^3 - 1514*u^4 := by
  have he := wide_x z H hm
  rw [S.eqB, S.eqC1, S.eqC0, S.eqM, S.eqN, S.eqI, S.eqa, S.eqp, S.eqy, S.eqf, slice_h z H hm, slice_j z u H hm S, slice_w z u H hm S] at he
  linear_combination he

theorem slice_q (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.q = (-2*z.A^5 + 2*z.A^4*z.K + 4*z.A^3*z.K^2 + 8*z.A^3*u^2 + 2*z.A^2*z.K^3 + 14*z.A^2*z.K*u^2 + 7*z.A*z.K^4 + 362*z.A*z.K^2*u^2 + 44*z.A*z.K*u^3 + 4565*z.A*u^4 - 254*z.K^3*u^2 + 48*z.K^2*u^3 - 3188*z.K*u^4 + 328*u^5)/2 := by
  have he := wide_q z H hm
  rw [S.eqB, S.eqC1, S.eqC0, S.eqM, S.eqN, S.eqI, S.eqJ, S.eqa, S.eqp, S.eqy, S.eqf, slice_h z H hm, slice_j z u H hm S, slice_w z u H hm S, slice_x z u H hm S] at he
  linear_combination he

theorem slice_b (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.b = z.A^6 - z.A^5*z.K - z.A^4*z.K^2 + 18*z.A^4*u^2 + 2*z.A^3*z.K^3 + 28*z.A^3*z.K*u^2 + 6*z.A^3*u^3 + 2*z.A^2*z.K^4 + 8*z.A^2*z.K^2*u^2 - 38*z.A^2*z.K*u^3 - 491*z.A^2*u^4 - 7*z.A*z.K^5 - 9*z.A*z.K^3*u^2 - 28*z.A*z.K^2*u^3 + 791*z.A*z.K*u^4 - 512*z.A*u^5 + 2*z.K^6 - 2*z.K^4*u^2 + 26*z.K^3*u^3 - 649*z.K^2*u^4 + 314*z.K*u^5 - 770*u^6 := by
  have he := wide_b z H hm
  rw [S.eqB, S.eqC1, S.eqC0, S.eqM, S.eqN, S.eqI, S.eqJ, S.eqL, S.eqa, S.eqp, S.eqy, S.eqf, slice_h z H hm, slice_j z u H hm S, slice_w z u H hm S, slice_x z u H hm S, slice_q z u H hm S] at he
  linear_combination he

theorem slice_r (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.r = (4*z.A^8 - 16*z.A^7*z.K + 96*z.A^6*u^2 + 10*z.A^5*z.K^3 - 258*z.A^5*z.K*u^2 + 68*z.A^5*u^3 - 14*z.A^4*z.K^4 + 32*z.A^4*z.K^2*u^2 - 232*z.A^4*z.K*u^3 + 4974*z.A^4*u^4 - 72*z.A^3*z.K^5 - 736*z.A^3*z.K^3*u^2 - 40*z.A^3*z.K^2*u^3 - 808*z.A^3*z.K*u^4 - 2344*z.A^3*u^5 - 83*z.A^2*z.K^6 - 5603*z.A^2*z.K^4*u^2 + 148*z.A^2*z.K^3*u^3 - 112377*z.A^2*z.K^2*u^4 - 2620*z.A^2*z.K*u^5 - 785601*z.A^2*u^6 + 88*z.A*z.K^7 + 3900*z.A*z.K^5*u^2 - 166*z.A*z.K^4*u^3 + 83734*z.A*z.K^3*u^4 + 4836*z.A*z.K^2*u^5 + 642438*z.A*z.K*u^6 + 89774*z.A*u^7 - 44*z.K^8 - 196*z.K^6*u^2 - 372*z.K^5*u^3 - 1388*z.K^4*u^4 - 8644*z.K^3*u^5 - 14968*z.K^2*u^6 - 72032*z.K*u^7 + 110448*u^8)/4 := by
  have he := wide_r z H hm
  rw [S.eqB, S.eqC1, S.eqC0, S.eqM, S.eqN, S.eqI, S.eqJ, S.eqL, S.eqa, S.eqp, S.eqy, S.eqf, S.eqo, slice_h z H hm, slice_j z u H hm S, slice_w z u H hm S, slice_x z u H hm S, slice_q z u H hm S, slice_b z u H hm S] at he
  linear_combination he

theorem slice_s (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.s = (-2*z.A^9 + 10*z.A^8*z.K - 8*z.A^7*z.K^2 - 76*z.A^7*u^2 - 7*z.A^6*z.K^3 + 283*z.A^6*z.K*u^2 - 34*z.A^6*u^3 + 37*z.A^5*z.K^4 + 887*z.A^5*z.K^2*u^2 + 172*z.A^5*z.K*u^3 + 6818*z.A^5*u^4 - 22*z.A^4*z.K^5 - 2324*z.A^4*z.K^3*u^2 - 190*z.A^4*z.K^2*u^3 - 28202*z.A^4*z.K*u^4 - 236*z.A^4*u^5 - 14*z.A^3*z.K^6 + 1719*z.A^3*z.K^4*u^2 + 44*z.A^3*z.K^3*u^3 + 32356*z.A^3*z.K^2*u^4 + 4896*z.A^3*z.K*u^5 + 156819*z.A^3*u^6 + 38*z.A^2*z.K^7 + 1193*z.A^2*z.K^5*u^2 + 576*z.A^2*z.K^4*u^3 - 1537*z.A^2*z.K^3*u^4 + 13290*z.A^2*z.K^2*u^5 - 161898*z.A^2*z.K*u^6 + 148268*z.A^2*u^7 - 25*z.A*z.K^8 - 3172*z.A*z.K^6*u^2 - 432*z.A*z.K^5*u^3 - 47253*z.A*z.K^4*u^4 - 19794*z.A*z.K^3*u^5 - 160171*z.A*z.K^2*u^6 - 227530*z.A*z.K*u^7 - 881079*z.A*u^8 - 8*z.K^9 + 1258*z.K^7*u^2 - 110*z.K^6*u^3 + 25612*z.K^5*u^4 + 3812*z.K^4*u^5 + 151698*z.K^3*u^6 + 50176*z.K^2*u^7 + 641378*z.K*u^8 - 62528*u^9)/2 := by
  have he := wide_s z H hm
  rw [S.eqB, S.eqC1, S.eqC0, S.eqM, S.eqN, S.eqI, S.eqJ, S.eqL, S.eqa, S.eqp, S.eqy, S.eqf, S.eqo, slice_h z H hm, slice_j z u H hm S, slice_w z u H hm S, slice_x z u H hm S, slice_q z u H hm S, slice_b z u H hm S, slice_r z u H hm S] at he
  linear_combination he

theorem slice_t (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.t = (8*z.A^10 - 20*z.A^9*z.K + 14*z.A^8*z.K^2 + 42*z.A^8*u^2 + 28*z.A^7*z.K^3 + 344*z.A^7*z.K*u^2 + 136*z.A^7*u^3 - 84*z.A^6*z.K^4 - 988*z.A^6*z.K^2*u^2 - 616*z.A^6*z.K*u^3 - 9712*z.A^6*u^4 - 132*z.A^5*z.K^5 - 478*z.A^5*z.K^3*u^2 + 338*z.A^5*z.K^2*u^3 + 23246*z.A^5*z.K*u^4 - 4578*z.A^5*u^5 + 102*z.A^4*z.K^6 - 3798*z.A^4*z.K^4*u^2 + 260*z.A^4*z.K^3*u^3 - 96908*z.A^4*z.K^2*u^4 + 14840*z.A^4*z.K*u^5 - 531544*z.A^4*u^6 - 66*z.A^3*z.K^7 + 4002*z.A^3*z.K^5*u^2 - 1808*z.A^3*z.K^4*u^3 + 62446*z.A^3*z.K^3*u^4 - 13276*z.A^3*z.K^2*u^5 + 166614*z.A^3*z.K*u^6 + 40684*z.A^3*u^7 - 142*z.A^2*z.K^8 + 3351*z.A^2*z.K^6*u^2 - 956*z.A^2*z.K^5*u^3 + 233791*z.A^2*z.K^4*u^4 - 24508*z.A^2*z.K^3*u^5 + 3942521*z.A^2*z.K^2*u^6 + 9800*z.A^2*z.K*u^7 + 25164487*z.A^2*u^8 + 126*z.A*z.K^9 - 4530*z.A*z.K^7*u^2 + 978*z.A*z.K^6*u^3 - 193266*z.A*z.K^5*u^4 + 7930*z.A*z.K^4*u^5 - 2986864*z.A*z.K^3*u^6 - 512040*z.A*z.K^2*u^7 - 20158434*z.A*z.K*u^8 - 4943948*z.A*u^9 - 60*z.K^10 + 2584*z.K^8*u^2 - 1012*z.K^7*u^3 + 44960*z.K^6*u^4 + 15648*z.K^5*u^5 + 188824*z.K^4*u^6 + 613736*z.K^3*u^7 + 564912*z.K^2*u^8 + 3848192*z.K*u^9 - 2924024*u^10)/4 := by
  have he := wide_t z H hm
  rw [S.eqB, S.eqC1, S.eqC0, S.eqM, S.eqN, S.eqI, S.eqJ, S.eqL, S.eqa, S.eqp, S.eqy, S.eqf, S.eqo, slice_h z H hm, slice_j z u H hm S, slice_w z u H hm S, slice_x z u H hm S, slice_q z u H hm S, slice_b z u H hm S, slice_r z u H hm S, slice_s z u H hm S] at he
  linear_combination he

theorem slice_g (z : Point E) (u : E) (H : Kernel z) (hm : z.m = 1) (S : Sliced z u) :
    z.g = (-4*z.A^12 + 16*z.A^11*z.K - 14*z.A^10*z.K^2 - 242*z.A^10*u^2 + 72*z.A^9*z.K^3 + 1684*z.A^9*z.K*u^2 - 88*z.A^9*u^3 - 72*z.A^8*z.K^4 - 262*z.A^8*z.K^2*u^2 + 436*z.A^8*z.K*u^3 + 2170*z.A^8*u^4 + 15*z.A^7*z.K^5 + 614*z.A^7*z.K^3*u^2 - 440*z.A^7*z.K^2*u^3 + 23043*z.A^7*z.K*u^4 - 2124*z.A^7*u^5 + 303*z.A^6*z.K^6 + 9424*z.A^6*z.K^4*u^2 + 1270*z.A^6*z.K^3*u^3 + 160667*z.A^6*z.K^2*u^4 + 26158*z.A^6*z.K*u^5 + 1166302*z.A^6*u^6 - 372*z.A^5*z.K^7 - 31924*z.A^5*z.K^5*u^2 - 880*z.A^5*z.K^4*u^3 - 729354*z.A^5*z.K^3*u^4 + 10530*z.A^5*z.K^2*u^5 - 4742802*z.A^5*z.K*u^6 + 230874*z.A^5*u^7 + 28*z.A^4*z.K^8 + 28337*z.A^4*z.K^6*u^2 + 1556*z.A^4*z.K^5*u^3 + 767753*z.A^4*z.K^4*u^4 + 33196*z.A^4*z.K^3*u^5 + 6061453*z.A^4*z.K^2*u^6 + 716284*z.A^4*z.K*u^7 + 8578489*z.A^4*u^8 + 344*z.A^3*z.K^9 + 2035*z.A^3*z.K^7*u^2 + 3564*z.A^3*z.K^6*u^3 - 98640*z.A^3*z.K^5*u^4 + 122722*z.A^3*z.K^4*u^5 - 3991673*z.A^3*z.K^3*u^6 + 2787516*z.A^3*z.K^2*u^7 - 38462882*z.A^3*z.K*u^8 + 28009762*z.A^3*u^9 - 533*z.A^2*z.K^10 - 48537*z.A^2*z.K^8*u^2 - 7406*z.A^2*z.K^7*u^3 - 953838*z.A^2*z.K^6*u^4 - 397182*z.A^2*z.K^5*u^5 - 928813*z.A^2*z.K^4*u^6 - 8190048*z.A^2*z.K^3*u^7 + 101309107*z.A^2*z.K^2*u^8 - 54300240*z.A^2*z.K*u^9 + 606451598*z.A^2*u^10 + 162*z.A*z.K^11 + 39000*z.A*z.K^9*u^2 + 1590*z.A*z.K^8*u^3 + 944476*z.A*z.K^7*u^4 + 163834*z.A*z.K^6*u^5 + 5489304*z.A*z.K^5*u^6 + 3874162*z.A*z.K^4*u^7 - 37653836*z.A*z.K^3*u^8 + 11862512*z.A*z.K^2*u^9 - 410601034*z.A*z.K*u^10 - 171597094*z.A*u^11 + 24*z.K^12 - 9648*z.K^10*u^2 + 420*z.K^9*u^3 - 208128*z.K^8*u^4 - 25172*z.K^7*u^5 - 2072856*z.K^6*u^6 + 199500*z.K^5*u^7 - 13077836*z.K^4*u^8 + 16319604*z.K^3*u^9 - 46359680*z.K^2*u^10 + 130953072*z.K*u^11 - 88716984*u^12)/8 := by
  have he := wide_g z H hm
  rw [S.eqB, S.eqC1, S.eqC0, S.eqI, S.eqJ, S.eqL, S.eqa, S.eqp, S.eqy, S.eqf, S.eqo, slice_h z H hm, slice_j z u H hm S, slice_w z u H hm S, slice_x z u H hm S, slice_q z u H hm S, slice_b z u H hm S, slice_r z u H hm S, slice_s z u H hm S, slice_t z u H hm S] at he
  linear_combination he

#print axioms slice_g

end
end MultiplicationBudget.BReflection.FirstRank
