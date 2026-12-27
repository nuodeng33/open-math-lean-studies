import SecondPoleLinkPeakExtraShape

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]
variable [CharZero K] {x : Raw K} {Y T V W P L : ℕ→K}
namespace Source
variable (h : Source x Y T V W P L)
include h

theorem solveP12 : P 8= -5/8*x.y 22*x.y 30*x.z^2+x.y 22*x.a*x.z+x.y 20- 4339/98304*x.y 30^6*x.z^6+119/4096*x.y 30^5*x.a*x.z^5
      +3157/12288*x.y 30^4*x.y 28*x.z^4+35/64*x.y 30^4*x.a^2*x.z^4+185/1024*x.y 30^4*x.d*x.z^4
      - 23/128*x.y 30^3*x.y 28*x.a*x.z^3- 177/512*x.y 30^3*x.y 26*x.z^4- 9/32*x.y 30^3*x.a^3*x.z^3
      +9/32*x.y 30^3*x.a*x.d*x.z^3- 19/768*x.y 30^3*x.f*x.z^3- 21/64*x.y 30^2*x.y 28^2*x.z^2
      - 91/32*x.y 30^2*x.y 28*x.a^2*x.z^2- 11/16*x.y 30^2*x.y 28*x.d*x.z^2
      +7/64*x.y 30^2*x.y 26*x.a*x.z^3+21/64*x.y 30^2*x.y 24*x.z^2+63/8*x.y 30^2*x.a^4*x.z^2
      +15/8*x.y 30^2*x.a^2*x.d*x.z^2- 17/32*x.y 30^2*x.a*x.f*x.z^2- 27/32*x.y 30^2*x.d^2*x.z^2
      +1/4*x.y 30*x.y 28^2*x.a*x.z+2/3*x.y 30*x.y 28*x.y 26*x.z^2+11/6*x.y 30*x.y 28*x.a^3*x.z
      - x.y 30*x.y 28*x.a*x.d*x.z+1/12*x.y 30*x.y 28*x.f*x.z+21/8*x.y 30*x.y 26*x.a^2*x.z^2
      +5/4*x.y 30*x.y 26*x.d*x.z^2- 1/4*x.y 30*x.y 24*x.a*x.z- 21*x.y 30*x.a^5*x.z
      - 6*x.y 30*x.a^3*x.d*x.z+5/4*x.y 30*x.a^2*x.f*x.z+9/2*x.y 30*x.a*x.d^2*x.z
      - 1/4*x.y 30*x.d*x.f*x.z+3*x.y 28^2*x.a^2- 25*x.y 28*x.a^4- 12*x.y 28*x.a^2*x.d+2*x.y 28*x.a*x.f
      +3*x.y 28*x.d^2- 1/3*x.y 26^2*x.z^2- 1/3*x.y 26*x.a^3*x.z- 2*x.y 26*x.a*x.d*x.z- 3*x.y 24*x.a^2
      - 2*x.y 24*x.d- 16/3*x.a^6+68*x.a^4*x.d- 6*x.a^3*x.f+18*x.a^2*x.d^2- 6*x.a*x.d*x.f- 4*x.d^3
      +1/3*x.f^2 := by
  have j := h.eq12
  rw [h.tag12,h.p10,h.solveT10,h.raw2,h.raw4,h.solveT6,h.solveV2,h.solveV4,h.solveV6,h.solveV8] at j
  linear_combination -j

#print axioms solveP12

theorem solveP13 : P 7= -5/8*x.y 22*x.y 29*x.z+x.y 22*x.b*x.z- 5/8*x.y 21*x.y 30*x.z+x.y 21*x.a+x.y 19*x.z
      - 87731/196608*x.y 30^5*x.y 29*x.z^5+399/8192*x.y 30^5*x.b*x.z^5
      +11081/24576*x.y 30^4*x.y 29*x.a*x.z^4+2965/6144*x.y 30^4*x.y 27*x.z^5
      - 1145/1024*x.y 30^4*x.a*x.b*x.z^4+4053/2048*x.y 30^3*x.y 29*x.y 28*x.z^3
      +175/512*x.y 30^3*x.y 29*x.a^2*x.z^3- 203/512*x.y 30^3*x.y 29*x.d*x.z^3
      - 49/256*x.y 30^3*x.y 28*x.b*x.z^3- 23/48*x.y 30^3*x.y 27*x.a*x.z^4
      - 835/1536*x.y 30^3*x.y 25*x.z^3+615/64*x.y 30^3*x.a^2*x.b*x.z^3- 35/64*x.y 30^3*x.b*x.d*x.z^3
      - 833/768*x.y 30^2*x.y 29*x.y 28*x.a*x.z^2- 759/512*x.y 30^2*x.y 29*x.y 26*x.z^3
      +221/192*x.y 30^2*x.y 29*x.a^3*x.z^2- 133/64*x.y 30^2*x.y 29*x.a*x.d*x.z^2
      - 105/64*x.y 30^2*x.y 28*x.y 27*x.z^3+271/32*x.y 30^2*x.y 28*x.a*x.b*x.z^2
      - 5/16*x.y 30^2*x.y 27*x.a^2*x.z^3+27/64*x.y 30^2*x.y 27*x.d*x.z^3
      +27/64*x.y 30^2*x.y 26*x.b*x.z^3+39/64*x.y 30^2*x.y 25*x.a*x.z^2+5/8*x.y 30^2*x.y 23*x.z^3
      +75/8*x.y 30^2*x.a^3*x.b*x.z^2- 225/8*x.y 30^2*x.a*x.b*x.d*x.z^2- 21/64*x.y 30^2*x.e*x.z^2
      - 7/4*x.y 30*x.y 29*x.y 28^2*x.z+7/32*x.y 30*x.y 29*x.y 28*x.a^2*x.z
      +21/32*x.y 30*x.y 29*x.y 28*x.d*x.z+137/96*x.y 30*x.y 29*x.y 26*x.a*x.z^2
      +101/96*x.y 30*x.y 29*x.y 24*x.z- 103/48*x.y 30*x.y 29*x.a^4*x.z
      - 21/8*x.y 30*x.y 29*x.a^2*x.d*x.z+7/8*x.y 30*x.y 29*x.d^2*x.z
      +7/12*x.y 30*x.y 28*x.y 27*x.a*x.z^2+4/3*x.y 30*x.y 28*x.y 25*x.z
      - 123/4*x.y 30*x.y 28*x.a^2*x.b*x.z+7/4*x.y 30*x.y 28*x.b*x.d*x.z
      +13/12*x.y 30*x.y 27*x.y 26*x.z^3- 2/3*x.y 30*x.y 27*x.a^3*x.z^2+9/4*x.y 30*x.y 27*x.a*x.d*x.z^2
      +9/4*x.y 30*x.y 26*x.a*x.b*x.z^2+5/8*x.y 30*x.y 25*x.a^2*x.z- 3/4*x.y 30*x.y 25*x.d*x.z
      - 3/4*x.y 30*x.y 24*x.b*x.z- x.y 30*x.y 23*x.a*x.z^2- 125/2*x.y 30*x.a^4*x.b*x.z
      +75*x.y 30*x.a^2*x.b*x.d*x.z+1/4*x.y 30*x.a*x.e*x.z+4/3*x.y 29*x.y 28*x.y 26*x.z
      - 19/12*x.y 29*x.y 28*x.a^3+7/4*x.y 29*x.y 28*x.a*x.d+1/8*x.y 29*x.y 26*x.a^2*x.z
      - 3/4*x.y 29*x.y 26*x.d*x.z- 3/4*x.y 29*x.y 24*x.a- 1/2*x.y 29*x.a^5+5*x.y 29*x.a^3*x.d
      +2/3*x.y 28^2*x.y 27*x.z- 16*x.y 28^2*x.a*x.b- x.y 28*x.y 27*x.a^2*x.z- x.y 28*x.y 23*x.z
      - 70*x.y 28*x.a^3*x.b+90*x.y 28*x.a*x.b*x.d+x.y 28*x.e- 2/3*x.y 27*x.y 26*x.a*x.z^2
      - 2/3*x.y 27*x.y 24*x.z+2/3*x.y 27*x.a^4*x.z+3*x.y 27*x.a^2*x.d*x.z- x.y 27*x.d^2*x.z
      - 2/3*x.y 26*x.y 25*x.z+3*x.y 26*x.a^2*x.b*x.z- 2*x.y 26*x.b*x.d*x.z- 1/3*x.y 25*x.a^3
      - 2*x.y 25*x.a*x.d- 2*x.y 24*x.a*x.b+x.y 23*x.d*x.z+12*x.a^5*x.b+200*x.a^3*x.b*x.d+3*x.a^2*x.e
      - 120*x.a*x.b*x.d^2- 2*x.d*x.e+2/3*x.f*x.g := by
  have j := h.eq13
  rw [h.tag13,h.p10,h.solveP11,h.p9,h.solveT10,h.solveT11,h.raw2,h.raw3,h.raw4,h.solveT5,h.solveT6,h.solveT7,h.solveT9,h.solveV2,h.solveV3,h.solveV4,h.solveV5,h.solveV6,h.solveV7,h.solveV8] at j
  linear_combination -j

#print axioms solveP13

theorem solveP14 : P 6=15/32*x.y 22*x.y 30^2*x.z^3+1/2*x.y 22*x.y 30*x.a*x.z^2- x.y 22*x.y 28*x.z- 2*x.y 22*x.a^2*x.z
      +x.y 22*x.d*x.z- 3/8*x.y 20*x.y 30*x.z- x.y 20*x.a+x.y 18*x.z+158413/3145728*x.y 30^7*x.z^7
      - 2769/131072*x.y 30^6*x.a*x.z^6- 39347/98304*x.y 30^5*x.y 28*x.z^5
      +8763/16384*x.y 30^5*x.a^2*x.z^5+769/8192*x.y 30^5*x.d*x.z^5
      +3827/12288*x.y 30^4*x.y 28*x.a*x.z^4+1217/3072*x.y 30^4*x.y 26*x.z^5
      - 3349/2048*x.y 30^4*x.a^3*x.z^4- 1443/1024*x.y 30^4*x.a*x.d*x.z^4+89/768*x.y 30^4*x.f*x.z^4
      +483/512*x.y 30^3*x.y 28^2*x.z^3- 925/256*x.y 30^3*x.y 28*x.a^2*x.z^3
      - 93/256*x.y 30^3*x.y 28*x.d*x.z^3+23/96*x.y 30^3*x.y 26*x.a*x.z^4
      - 709/1536*x.y 30^3*x.y 24*x.z^3- 2041/768*x.y 30^3*x.a^4*x.z^3+609/64*x.y 30^3*x.a^2*x.d*x.z^3
      - 11/32*x.y 30^3*x.a*x.f*x.z^3- 31/64*x.y 30^3*x.d^2*x.z^3- 271/192*x.y 30^2*x.y 28^2*x.a*x.z^2
      - 283/192*x.y 30^2*x.y 28*x.y 26*x.z^3+121/32*x.y 30^2*x.y 28*x.a^3*x.z^2
      +307/32*x.y 30^2*x.y 28*x.a*x.d*x.z^2- 59/96*x.y 30^2*x.y 28*x.f*x.z^2
      +1/8*x.y 30^2*x.y 26*x.a^2*x.z^3+47/64*x.y 30^2*x.y 26*x.d*x.z^3- 7/64*x.y 30^2*x.y 24*x.a*x.z^2
      - 307/32*x.y 30^2*x.a^5*x.z^2+33/8*x.y 30^2*x.a^3*x.d*x.z^2+3/4*x.y 30^2*x.a^2*x.f*x.z^2
      - 45/4*x.y 30^2*x.a*x.d^2*x.z^2+19/32*x.y 30^2*x.d*x.f*x.z^2- 7/12*x.y 30*x.y 28^3*x.z
      +49/8*x.y 30*x.y 28^2*x.a^2*x.z- 3/4*x.y 30*x.y 28*x.y 26*x.a*x.z^2+4/3*x.y 30*x.y 28*x.y 24*x.z
      +91/8*x.y 30*x.y 28*x.a^4*x.z- 127/4*x.y 30*x.y 28*x.a^2*x.d*x.z+7/6*x.y 30*x.y 28*x.a*x.f*x.z
      +13/8*x.y 30*x.y 28*x.d^2*x.z+11/24*x.y 30*x.y 26^2*x.z^3- 6*x.y 30*x.y 26*x.a^3*x.z^2
      - 3/4*x.y 30*x.y 26*x.a*x.d*x.z^2+5/12*x.y 30*x.y 26*x.f*x.z^2+3/8*x.y 30*x.y 24*x.a^2*x.z
      - 5/4*x.y 30*x.y 24*x.d*x.z+443/12*x.y 30*x.a^6*x.z- 67/2*x.y 30*x.a^4*x.d*x.z
      - 2*x.y 30*x.a^3*x.f*x.z+33*x.y 30*x.a^2*x.d^2*x.z- 3/2*x.y 30*x.a*x.d*x.f*x.z- x.y 30*x.d^3*x.z
      - 1/24*x.y 30*x.f^2*x.z+2*x.y 28^3*x.a+2/3*x.y 28^2*x.y 26*x.z+19/3*x.y 28^2*x.a^3
      - 16*x.y 28^2*x.a*x.d+2/3*x.y 28^2*x.f- x.y 28*x.y 26*x.a^2*x.z+45*x.y 28*x.a^5
      - 46*x.y 28*x.a^3*x.d- 2*x.y 28*x.a^2*x.f+39*x.y 28*x.a*x.d^2- 2*x.y 28*x.d*x.f
      +1/3*x.y 26^2*x.a*x.z^2- 2/3*x.y 26*x.y 24*x.z+4/3*x.y 26*x.a^4*x.z+7*x.y 26*x.a^2*x.d*x.z
      - 2/3*x.y 26*x.a*x.f*x.z- x.y 26*x.d^2*x.z+17/3*x.y 24*x.a^3+2*x.y 24*x.a*x.d- 2/3*x.y 24*x.f
      +22/3*x.a^7- 124*x.a^5*x.d+32/3*x.a^4*x.f+64*x.a^3*x.d^2+6*x.a^2*x.d*x.f- 32*x.a*x.d^3
      - x.a*x.f^2+2*x.d^2*x.f := by
  have j := h.eq14
  rw [h.tag14,h.p10,h.solveP12,h.solveT10,h.raw2,h.raw4,h.solveT6,h.solveV2,h.solveV4,h.solveV6,h.solveV8] at j
  linear_combination -j

#print axioms solveP14

end Source

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
