import SecondPoleLinkPeakExtraHighSix

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]
variable [CharZero K] {x : Raw K} {Y T V W P L : ℕ→K}
namespace Source
variable (h : Source x Y T V W P L)
include h

theorem solveP15 : P 5=71/96*x.y 22*x.y 30*x.y 29*x.z^2+3/4*x.y 22*x.y 30*x.b*x.z^2+3/4*x.y 22*x.y 29*x.a*x.z
      - 2/3*x.y 22*x.y 27*x.z^2- 6*x.y 22*x.a*x.b*x.z+15/32*x.y 21*x.y 30^2*x.z^2
      +1/2*x.y 21*x.y 30*x.a*x.z- x.y 21*x.y 28- 2*x.y 21*x.a^2+x.y 21*x.d- 3/8*x.y 20*x.y 29
      - x.y 20*x.b- 3/8*x.y 19*x.y 30*x.z^2- x.y 19*x.a*x.z+x.y 17
      +935915/3145728*x.y 30^6*x.y 29*x.z^6- 529/131072*x.y 30^6*x.b*x.z^6
      +35777/65536*x.y 30^5*x.y 29*x.a*x.z^5- 10735/32768*x.y 30^5*x.y 27*x.z^6
      +823/8192*x.y 30^5*x.a*x.b*x.z^5- 169631/98304*x.y 30^4*x.y 29*x.y 28*x.z^4
      - 28499/49152*x.y 30^4*x.y 29*x.a^2*x.z^4+7319/24576*x.y 30^4*x.y 29*x.d*x.z^4
      +3203/12288*x.y 30^4*x.y 28*x.b*x.z^4- 7219/12288*x.y 30^4*x.y 27*x.a*x.z^5
      +355/1024*x.y 30^4*x.y 25*x.z^4+13865/2048*x.y 30^4*x.a^2*x.b*x.z^4
      - 1795/1024*x.y 30^4*x.b*x.d*x.z^4+125/1024*x.y 30^4*x.g*x.z^4
      - 7733/3072*x.y 30^3*x.y 29*x.y 28*x.a*x.z^3+8539/6144*x.y 30^3*x.y 29*x.y 26*x.z^4
      - 2771/1536*x.y 30^3*x.y 29*x.a^3*x.z^3+333/256*x.y 30^3*x.y 29*x.a*x.d*x.z^3
      - 425/3072*x.y 30^3*x.y 29*x.f*x.z^3+1211/768*x.y 30^3*x.y 28*x.y 27*x.z^4
      - 149/128*x.y 30^3*x.y 28*x.a*x.b*x.z^3+631/768*x.y 30^3*x.y 27*x.a^2*x.z^4
      - 103/384*x.y 30^3*x.y 27*x.d*x.z^4+325/768*x.y 30^3*x.y 26*x.b*x.z^4
      +73/96*x.y 30^3*x.y 25*x.a*x.z^3- 595/1536*x.y 30^3*x.y 23*x.z^4
      - 10357/192*x.y 30^3*x.a^3*x.b*x.z^3+217/32*x.y 30^3*x.a*x.b*x.d*x.z^3
      - 25/96*x.y 30^3*x.a*x.g*x.z^3- 17/128*x.y 30^3*x.b*x.f*x.z^3+37/768*x.y 30^3*x.e*x.z^3
      +1309/512*x.y 30^2*x.y 29*x.y 28^2*x.z^2- 53/768*x.y 30^2*x.y 29*x.y 28*x.a^2*x.z^2
      - 713/768*x.y 30^2*x.y 29*x.y 28*x.d*x.z^2+1207/768*x.y 30^2*x.y 29*x.y 26*x.a*x.z^3
      - 1747/1536*x.y 30^2*x.y 29*x.y 24*x.z^2- 441/256*x.y 30^2*x.y 29*x.a^4*x.z^2
      +699/64*x.y 30^2*x.y 29*x.a^2*x.d*x.z^2- 317/384*x.y 30^2*x.y 29*x.a*x.f*x.z^2
      - 13/16*x.y 30^2*x.y 29*x.d^2*x.z^2- 283/192*x.y 30^2*x.y 28^2*x.b*x.z^2
      +191/96*x.y 30^2*x.y 28*x.y 27*x.a*x.z^3- 251/192*x.y 30^2*x.y 28*x.y 25*x.z^2
      - 1621/32*x.y 30^2*x.y 28*x.a^2*x.b*x.z^2+343/32*x.y 30^2*x.y 28*x.b*x.d*x.z^2
      - 61/96*x.y 30^2*x.y 28*x.g*x.z^2- 59/48*x.y 30^2*x.y 27*x.y 26*x.z^4
      +39/32*x.y 30^2*x.y 27*x.a^3*x.z^3- 19/16*x.y 30^2*x.y 27*x.a*x.d*x.z^3
      +9/64*x.y 30^2*x.y 27*x.f*x.z^3- 45/32*x.y 30^2*x.y 26*x.a*x.b*x.z^3
      - 11/8*x.y 30^2*x.y 25*x.a^2*x.z^2+15/64*x.y 30^2*x.y 25*x.d*x.z^2
      - 27/64*x.y 30^2*x.y 24*x.b*x.z^2- 57/64*x.y 30^2*x.y 23*x.a*x.z^3
      - 879/32*x.y 30^2*x.a^4*x.b*x.z^2+1395/8*x.y 30^2*x.a^2*x.b*x.d*x.z^2
      - 5/8*x.y 30^2*x.a^2*x.g*x.z^2- 133/16*x.y 30^2*x.a*x.b*x.f*x.z^2+43/32*x.y 30^2*x.a*x.e*x.z^2
      - 99/8*x.y 30^2*x.b*x.d^2*x.z^2+21/32*x.y 30^2*x.d*x.g*x.z^2
      +79/32*x.y 30*x.y 29*x.y 28^2*x.a*x.z- 89/32*x.y 30*x.y 29*x.y 28*x.y 26*x.z^2
      +17/16*x.y 30*x.y 29*x.y 28*x.a^3*x.z- 25/16*x.y 30*x.y 29*x.y 28*x.a*x.d*x.z
      +23/96*x.y 30*x.y 29*x.y 28*x.f*x.z- 271/96*x.y 30*x.y 29*x.y 26*x.a^2*x.z^2
      +131/96*x.y 30*x.y 29*x.y 26*x.d*x.z^2- 89/96*x.y 30*x.y 29*x.y 24*x.a*x.z
      +179/48*x.y 30*x.y 29*x.a^5*x.z+35/12*x.y 30*x.y 29*x.a^3*x.d*x.z
      - 9/16*x.y 30*x.y 29*x.a^2*x.f*x.z- 5*x.y 30*x.y 29*x.a*x.d^2*x.z
      +25/48*x.y 30*x.y 29*x.d*x.f*x.z- 19/12*x.y 30*x.y 28^2*x.y 27*x.z^2
      +13/4*x.y 30*x.y 28^2*x.a*x.b*x.z+1/12*x.y 30*x.y 28*x.y 27*x.a^2*x.z^2
      +7/12*x.y 30*x.y 28*x.y 27*x.d*x.z^2- 3/4*x.y 30*x.y 28*x.y 26*x.b*x.z^2
      - 25/12*x.y 30*x.y 28*x.y 25*x.a*x.z+13/12*x.y 30*x.y 28*x.y 23*x.z^2
      +339/2*x.y 30*x.y 28*x.a^3*x.b*x.z- 43/2*x.y 30*x.y 28*x.a*x.b*x.d*x.z
      +5/6*x.y 30*x.y 28*x.a*x.g*x.z+5/12*x.y 30*x.y 28*x.b*x.f*x.z- 1/6*x.y 30*x.y 28*x.e*x.z
      - x.y 30*x.y 27*x.y 26*x.a*x.z^3+11/12*x.y 30*x.y 27*x.y 24*x.z^2
      +47/24*x.y 30*x.y 27*x.a^4*x.z^2- 19/2*x.y 30*x.y 27*x.a^2*x.d*x.z^2
      +3/4*x.y 30*x.y 27*x.a*x.f*x.z^2+5/8*x.y 30*x.y 27*x.d^2*x.z^2+11/12*x.y 30*x.y 26*x.y 25*x.z^2
      - 59/4*x.y 30*x.y 26*x.a^2*x.b*x.z^2- 5/4*x.y 30*x.y 26*x.b*x.d*x.z^2
      +5/12*x.y 30*x.y 26*x.g*x.z^2- 2*x.y 30*x.y 25*x.a^3*x.z+13/4*x.y 30*x.y 25*x.a*x.d*x.z
      - 1/4*x.y 30*x.y 25*x.f*x.z+15/4*x.y 30*x.y 24*x.a*x.b*x.z+21/8*x.y 30*x.y 23*x.a^2*x.z^2
      - 1/2*x.y 30*x.y 23*x.d*x.z^2+551/2*x.y 30*x.a^5*x.b*x.z- 438*x.y 30*x.a^3*x.b*x.d*x.z
      +2*x.y 30*x.a^3*x.g*x.z+45/2*x.y 30*x.a^2*x.b*x.f*x.z- 11/4*x.y 30*x.a^2*x.e*x.z
      +6*x.y 30*x.a*x.b*x.d^2*x.z- 1/2*x.y 30*x.a*x.d*x.g*x.z+1/2*x.y 30*x.b*x.d*x.f*x.z
      - 1/4*x.y 30*x.d*x.e*x.z- 7/12*x.y 29*x.y 28^3+21/8*x.y 29*x.y 28^2*x.a^2
      - 25/12*x.y 29*x.y 28*x.y 26*x.a*x.z+4/3*x.y 29*x.y 28*x.y 24+17/24*x.y 29*x.y 28*x.a^4
      - 59/4*x.y 29*x.y 28*x.a^2*x.d+13/12*x.y 29*x.y 28*x.a*x.f+13/8*x.y 29*x.y 28*x.d^2
      +11/24*x.y 29*x.y 26^2*x.z^2- 1/4*x.y 29*x.y 26*x.a^3*x.z+11/4*x.y 29*x.y 26*x.a*x.d*x.z
      - 1/4*x.y 29*x.y 26*x.f*x.z+7/8*x.y 29*x.y 24*x.a^2- 5/4*x.y 29*x.y 24*x.d- 13/12*x.y 29*x.a^6
      - 11/2*x.y 29*x.a^4*x.d+1/6*x.y 29*x.a^3*x.f+12*x.y 29*x.a^2*x.d^2- 3/2*x.y 29*x.a*x.d*x.f
      - x.y 29*x.d^3+1/24*x.y 29*x.f^2+2*x.y 28^3*x.b- 2/3*x.y 28^2*x.y 27*x.a*x.z+2/3*x.y 28^2*x.y 25
      +95*x.y 28^2*x.a^2*x.b- 16*x.y 28^2*x.b*x.d+2/3*x.y 28^2*x.g+4/3*x.y 28*x.y 27*x.y 26*x.z^2
      +10/3*x.y 28*x.y 27*x.a^3*x.z- 2*x.y 28*x.y 27*x.a*x.d*x.z- 2*x.y 28*x.y 26*x.a*x.b*x.z
      - x.y 28*x.y 25*x.a^2+2*x.y 28*x.y 23*x.a*x.z+305*x.y 28*x.a^4*x.b- 546*x.y 28*x.a^2*x.b*x.d
      +2*x.y 28*x.a^2*x.g+26*x.y 28*x.a*x.b*x.f- 4*x.y 28*x.a*x.e+39*x.y 28*x.b*x.d^2
      - 2*x.y 28*x.d*x.g+4/3*x.y 27*x.y 26*x.a^2*x.z^2- 2/3*x.y 27*x.y 26*x.d*x.z^2
      +2/3*x.y 27*x.y 24*x.a*x.z- 7/3*x.y 27*x.a^5*x.z- 28/3*x.y 27*x.a^3*x.d*x.z+x.y 27*x.a^2*x.f*x.z
      +7*x.y 27*x.a*x.d^2*x.z- 2/3*x.y 27*x.d*x.f*x.z+1/3*x.y 26^2*x.b*x.z^2+2/3*x.y 26*x.y 25*x.a*x.z
      - 2/3*x.y 26*x.y 23*x.z^2- 26/3*x.y 26*x.a^3*x.b*x.z+18*x.y 26*x.a*x.b*x.d*x.z
      - 2/3*x.y 26*x.a*x.g*x.z- 2/3*x.y 26*x.b*x.f*x.z+1/3*x.y 26*x.e*x.z- 2/3*x.y 25*x.y 24
      +4/3*x.y 25*x.a^4+7*x.y 25*x.a^2*x.d- 2/3*x.y 25*x.a*x.f- x.y 25*x.d^2+13*x.y 24*x.a^2*x.b
      +2*x.y 24*x.b*x.d- 2/3*x.y 24*x.g- 1/3*x.y 23*x.a^3*x.z- 4*x.y 23*x.a*x.d*x.z+1/3*x.y 23*x.f*x.z
      - 182/3*x.a^6*x.b- 876*x.a^4*x.b*x.d- 4/3*x.a^4*x.g+236/3*x.a^3*x.b*x.f- 10/3*x.a^3*x.e
      +744*x.a^2*x.b*x.d^2- 6*x.a^2*x.d*x.g- 68*x.a*x.b*x.d*x.f+10*x.a*x.d*x.e- 32*x.b*x.d^3+x.b*x.f^2
      +2*x.d^2*x.g- 2/3*x.e*x.f := by
  have j := h.eq15
  rw [h.tag15,h.p10,h.solveP11,h.solveP12,h.solveP13,h.p9,h.solveT10,h.solveT11,h.raw2,h.raw3,h.raw4,h.solveT5,h.solveT6,h.solveT7,h.solveT9,h.solveV2,h.solveV3,h.solveV4,h.solveV5,h.solveV6,h.solveV7,h.solveV8] at j
  linear_combination -j

#print axioms solveP15

end Source

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
