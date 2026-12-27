import SecondPoleLinkPeakExtraHighFive

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

def m0 (T V W P L : ℕ→K) :=
  -P 3-W 2*P 5-W 1*P 6-W 0*P 7+P 8*T 7+
    ((3*V 5+2*W 1)/4)*c0 V P+
    ((3*V 6+2*W 2)/4)*(d0 V P+W 2*(P 7-P 11*V 4)-P 11*L 6)

#print axioms m0
variable [CharZero K] {x : Raw K} {Y T V W P L : ℕ→K}
namespace Source
variable (h : Source x Y T V W P L)
include h

theorem solveP17 : P 3= -89/128*x.y 22*x.y 30^2*x.y 29*x.z^3- 19/16*x.y 22*x.y 30^2*x.b*x.z^3
      - 11/8*x.y 22*x.y 30*x.y 29*x.a*x.z^2+17/24*x.y 22*x.y 30*x.y 27*x.z^3
      - x.y 22*x.y 30*x.a*x.b*x.z^2+11/24*x.y 22*x.y 29*x.y 28*x.z- 1/2*x.y 22*x.y 29*x.a^2*x.z
      +3/4*x.y 22*x.y 29*x.d*x.z+3*x.y 22*x.y 28*x.b*x.z+x.y 22*x.y 27*x.a*x.z^2
      - 2/3*x.y 22*x.y 25*x.z+20*x.y 22*x.a^2*x.b*x.z- 6*x.y 22*x.b*x.d*x.z+1/3*x.y 22*x.g*x.z
      - 35/192*x.y 21*x.y 30^3*x.z^3- 11/8*x.y 21*x.y 30^2*x.a*x.z^2+11/24*x.y 21*x.y 30*x.y 28*x.z
      +x.y 21*x.y 30*x.a^2*x.z+3/4*x.y 21*x.y 30*x.d*x.z+3*x.y 21*x.y 28*x.a- 2/3*x.y 21*x.y 26*x.z
      +8/3*x.y 21*x.a^3- 6*x.y 21*x.a*x.d+1/3*x.y 21*x.f+23/48*x.y 20*x.y 30*x.y 29*x.z
      +1/2*x.y 20*x.y 30*x.b*x.z+1/2*x.y 20*x.y 29*x.a- 1/3*x.y 20*x.y 27*x.z+4*x.y 20*x.a*x.b
      +9/64*x.y 19*x.y 30^2*x.z^3+3/4*x.y 19*x.y 30*x.a*x.z^2+x.y 19*x.a^2*x.z- x.y 19*x.d*x.z
      - 3/8*x.y 18*x.y 29*x.z- x.y 18*x.b*x.z- 3/8*x.y 17*x.y 30*x.z- x.y 17*x.a+x.y 15*x.z
      - 231859/1572864*x.y 30^7*x.y 29*x.z^7- 33355/262144*x.y 30^7*x.b*x.z^7
      - 665759/786432*x.y 30^6*x.y 29*x.a*x.z^6+43277/262144*x.y 30^6*x.y 27*x.z^7
      - 10493/16384*x.y 30^6*x.a*x.b*x.z^6+67039/73728*x.y 30^5*x.y 29*x.y 28*x.z^5
      - 3595/16384*x.y 30^5*x.y 29*x.a^2*x.z^5+44155/65536*x.y 30^5*x.y 29*x.d*x.z^5
      +1537/1536*x.y 30^5*x.y 28*x.b*x.z^5+44335/49152*x.y 30^5*x.y 27*x.a*x.z^6
      - 3195/16384*x.y 30^5*x.y 25*x.z^5- 5285/4096*x.y 30^5*x.a^2*x.b*x.z^5
      - 2719/8192*x.y 30^5*x.b*x.d*x.z^5+129/4096*x.y 30^5*x.g*x.z^5
      +28825/6144*x.y 30^4*x.y 29*x.y 28*x.a*x.z^4- 167639/147456*x.y 30^4*x.y 29*x.y 26*x.z^5
      +35213/36864*x.y 30^4*x.y 29*x.a^3*x.z^4- 55457/24576*x.y 30^4*x.y 29*x.a*x.d*x.z^4
      +3415/24576*x.y 30^4*x.y 29*x.f*x.z^4- 15659/18432*x.y 30^4*x.y 28*x.y 27*x.z^5
      +2597/768*x.y 30^4*x.y 28*x.a*x.b*x.z^4+1339/4096*x.y 30^4*x.y 27*x.a^2*x.z^5
      - 8803/12288*x.y 30^4*x.y 27*x.d*x.z^5- 5791/6144*x.y 30^4*x.y 26*x.b*x.z^5
      - 1941/2048*x.y 30^4*x.y 25*x.a*x.z^4+415/2048*x.y 30^4*x.y 23*x.z^5
      - 37/96*x.y 30^4*x.a^3*x.b*x.z^4+9903/1024*x.y 30^4*x.a*x.b*x.d*x.z^4
      - 5/128*x.y 30^4*x.a*x.g*x.z^4- 47/1024*x.y 30^4*x.b*x.f*x.z^4- 1127/12288*x.y 30^4*x.e*x.z^4
      - 13279/9216*x.y 30^3*x.y 29*x.y 28^2*x.z^3+63/32*x.y 30^3*x.y 29*x.y 28*x.a^2*x.z^3
      - 9481/3072*x.y 30^3*x.y 29*x.y 28*x.d*x.z^3- 1621/512*x.y 30^3*x.y 29*x.y 26*x.a*x.z^4
      +6401/6144*x.y 30^3*x.y 29*x.y 24*x.z^3+247/64*x.y 30^3*x.y 29*x.a^4*x.z^3
      - 1921/512*x.y 30^3*x.y 29*x.a^2*x.d*x.z^3+331/768*x.y 30^3*x.y 29*x.a*x.f*x.z^3
      +925/1024*x.y 30^3*x.y 29*x.d^2*x.z^3- 895/384*x.y 30^3*x.y 28^2*x.b*x.z^3
      - 785/192*x.y 30^3*x.y 28*x.y 27*x.a*x.z^4+427/512*x.y 30^3*x.y 28*x.y 25*x.z^3
      +135/8*x.y 30^3*x.y 28*x.a^2*x.b*x.z^3+175/128*x.y 30^3*x.y 28*x.b*x.d*x.z^3
      - 55/384*x.y 30^3*x.y 28*x.g*x.z^3+2545/2304*x.y 30^3*x.y 27*x.y 26*x.z^5
      - 1757/1152*x.y 30^3*x.y 27*x.a^3*x.z^4+859/384*x.y 30^3*x.y 27*x.a*x.d*x.z^4
      - 17/128*x.y 30^3*x.y 27*x.f*x.z^4- 1469/192*x.y 30^3*x.y 26*x.a*x.b*x.z^4
      - 47/128*x.y 30^3*x.y 25*x.a^2*x.z^3+629/768*x.y 30^3*x.y 25*x.d*x.z^3
      +895/768*x.y 30^3*x.y 24*x.b*x.z^3+107/96*x.y 30^3*x.y 23*x.a*x.z^4
      +31217/192*x.y 30^3*x.a^4*x.b*x.z^3- 7635/64*x.y 30^3*x.a^2*x.b*x.d*x.z^3
      +75/32*x.y 30^3*x.a^2*x.g*x.z^3+113/32*x.y 30^3*x.a*x.b*x.f*x.z^3- 31/128*x.y 30^3*x.a*x.e*x.z^3
      +117/128*x.y 30^3*x.b*x.d^2*x.z^3- 77/768*x.y 30^3*x.d*x.g*x.z^3
      - 2537/384*x.y 30^2*x.y 29*x.y 28^2*x.a*x.z^2+1483/512*x.y 30^2*x.y 29*x.y 28*x.y 26*x.z^3
      +29/16*x.y 30^2*x.y 29*x.y 28*x.a^3*x.z^2+2207/384*x.y 30^2*x.y 29*x.y 28*x.a*x.d*x.z^2
      - 235/576*x.y 30^2*x.y 29*x.y 28*x.f*x.z^2- 53/128*x.y 30^2*x.y 29*x.y 26*x.a^2*x.z^3
      +1499/768*x.y 30^2*x.y 29*x.y 26*x.d*x.z^3+2213/768*x.y 30^2*x.y 29*x.y 24*x.a*x.z^2
      +1295/192*x.y 30^2*x.y 29*x.a^5*x.z^2- 5641/192*x.y 30^2*x.y 29*x.a^3*x.d*x.z^2
      +131/64*x.y 30^2*x.y 29*x.a^2*x.f*x.z^2+695/128*x.y 30^2*x.y 29*x.a*x.d^2*x.z^2
      - 307/768*x.y 30^2*x.y 29*x.d*x.f*x.z^2+259/288*x.y 30^2*x.y 28^2*x.y 27*x.z^3
      +5/48*x.y 30^2*x.y 28^2*x.a*x.b*x.z^2- 37/16*x.y 30^2*x.y 28*x.y 27*x.a^2*x.z^3
      +61/24*x.y 30^2*x.y 28*x.y 27*x.d*x.z^3+217/64*x.y 30^2*x.y 28*x.y 26*x.b*x.z^3
      +625/192*x.y 30^2*x.y 28*x.y 25*x.a*x.z^2- 43/64*x.y 30^2*x.y 28*x.y 23*x.z^3
      +559/6*x.y 30^2*x.y 28*x.a^3*x.b*x.z^2- 1353/16*x.y 30^2*x.y 28*x.a*x.b*x.d*x.z^2
      +49/48*x.y 30^2*x.y 28*x.a*x.g*x.z^2+25/24*x.y 30^2*x.y 28*x.b*x.f*x.z^2
      +67/192*x.y 30^2*x.y 28*x.e*x.z^2+235/96*x.y 30^2*x.y 27*x.y 26*x.a*x.z^4
      - 25/24*x.y 30^2*x.y 27*x.y 24*x.z^3- 167/192*x.y 30^2*x.y 27*x.a^4*x.z^3
      +157/32*x.y 30^2*x.y 27*x.a^2*x.d*x.z^3- 23/48*x.y 30^2*x.y 27*x.a*x.f*x.z^3
      - 67/64*x.y 30^2*x.y 27*x.d^2*x.z^3- 7/6*x.y 30^2*x.y 26*x.y 25*x.z^3
      +489/16*x.y 30^2*x.y 26*x.a^2*x.b*x.z^3- 65/32*x.y 30^2*x.y 26*x.b*x.d*x.z^3
      +37/192*x.y 30^2*x.y 26*x.g*x.z^3+51/16*x.y 30^2*x.y 25*x.a^3*x.z^2
      - 77/32*x.y 30^2*x.y 25*x.a*x.d*x.z^2+9/64*x.y 30^2*x.y 25*x.f*x.z^2
      +345/32*x.y 30^2*x.y 24*x.a*x.b*x.z^2- 1/16*x.y 30^2*x.y 23*x.a^2*x.z^3
      - 65/64*x.y 30^2*x.y 23*x.d*x.z^3- 265/4*x.y 30^2*x.a^5*x.b*x.z^2
      - 3513/8*x.y 30^2*x.a^3*x.b*x.d*x.z^2+3/2*x.y 30^2*x.a^3*x.g*x.z^2
      +215/8*x.y 30^2*x.a^2*x.b*x.f*x.z^2- 79/32*x.y 30^2*x.a^2*x.e*x.z^2
      +3027/16*x.y 30^2*x.a*x.b*x.d^2*x.z^2- 239/32*x.y 30^2*x.a*x.d*x.g*x.z^2
      - 235/32*x.y 30^2*x.b*x.d*x.f*x.z^2+5/8*x.y 30^2*x.d*x.e*x.z^2+3/16*x.y 30^2*x.f*x.g*x.z^2
      +35/96*x.y 30*x.y 29*x.y 28^3*x.z- 127/48*x.y 30*x.y 29*x.y 28^2*x.a^2*x.z
      +287/96*x.y 30*x.y 29*x.y 28^2*x.d*x.z+571/96*x.y 30*x.y 29*x.y 28*x.y 26*x.a*x.z^2
      - 57/32*x.y 30*x.y 29*x.y 28*x.y 24*x.z- 5/6*x.y 30*x.y 29*x.y 28*x.a^4*x.z
      - 17/16*x.y 30*x.y 29*x.y 28*x.a^2*x.d*x.z- 7/12*x.y 30*x.y 29*x.y 28*x.a*x.f*x.z
      - 15/8*x.y 30*x.y 29*x.y 28*x.d^2*x.z- 355/288*x.y 30*x.y 29*x.y 26^2*x.z^3
      +491/72*x.y 30*x.y 29*x.y 26*x.a^3*x.z^2- 129/16*x.y 30*x.y 29*x.y 26*x.a*x.d*x.z^2
      +67/144*x.y 30*x.y 29*x.y 26*x.f*x.z^2+131/96*x.y 30*x.y 29*x.y 24*x.a^2*x.z
      - 125/96*x.y 30*x.y 29*x.y 24*x.d*x.z- 407/36*x.y 30*x.y 29*x.a^6*x.z
      - 41/16*x.y 30*x.y 29*x.a^4*x.d*x.z+29/36*x.y 30*x.y 29*x.a^3*x.f*x.z
      +347/16*x.y 30*x.y 29*x.a^2*x.d^2*x.z- 65/48*x.y 30*x.y 29*x.a*x.d*x.f*x.z
      - 5/12*x.y 30*x.y 29*x.d^3*x.z- 1/96*x.y 30*x.y 29*x.f^2*x.z+17/12*x.y 30*x.y 28^3*x.b*x.z
      +23/6*x.y 30*x.y 28^2*x.y 27*x.a*x.z^2- 1/2*x.y 30*x.y 28^2*x.y 25*x.z
      - 95/2*x.y 30*x.y 28^2*x.a^2*x.b*x.z- 1/4*x.y 30*x.y 28^2*x.b*x.d*x.z
      +1/12*x.y 30*x.y 28^2*x.g*x.z- 5/3*x.y 30*x.y 28*x.y 27*x.y 26*x.z^3
      - 5/3*x.y 30*x.y 28*x.y 27*x.a^3*x.z^2- 8/3*x.y 30*x.y 28*x.y 27*x.a*x.d*x.z^2
      +2/9*x.y 30*x.y 28*x.y 27*x.f*x.z^2+99/4*x.y 30*x.y 28*x.y 26*x.a*x.b*x.z^2
      +25/8*x.y 30*x.y 28*x.y 25*x.a^2*x.z- 25/12*x.y 30*x.y 28*x.y 25*x.d*x.z
      - 41/12*x.y 30*x.y 28*x.y 24*x.b*x.z- 35/12*x.y 30*x.y 28*x.y 23*x.a*x.z^2
      - 576*x.y 30*x.y 28*x.a^4*x.b*x.z+757/2*x.y 30*x.y 28*x.a^2*x.b*x.d*x.z
      - 15/2*x.y 30*x.y 28*x.a^2*x.g*x.z- 34/3*x.y 30*x.y 28*x.a*x.b*x.f*x.z
      +3/4*x.y 30*x.y 28*x.a*x.e*x.z- 3*x.y 30*x.y 28*x.b*x.d^2*x.z+1/3*x.y 30*x.y 28*x.d*x.g*x.z
      +3/4*x.y 30*x.y 27*x.y 26*x.a^2*x.z^3- 7/6*x.y 30*x.y 27*x.y 26*x.d*x.z^3
      - 2*x.y 30*x.y 27*x.y 24*x.a*x.z^2- 97/12*x.y 30*x.y 27*x.a^5*x.z^2
      +41/2*x.y 30*x.y 27*x.a^3*x.d*x.z^2- 3/2*x.y 30*x.y 27*x.a^2*x.f*x.z^2
      - 29/4*x.y 30*x.y 27*x.a*x.d^2*x.z^2+1/2*x.y 30*x.y 27*x.d*x.f*x.z^2
      - 11/12*x.y 30*x.y 26^2*x.b*x.z^3- 4/3*x.y 30*x.y 26*x.y 25*x.a*x.z^2
      +9/8*x.y 30*x.y 26*x.y 23*x.z^3+73*x.y 30*x.y 26*x.a^3*x.b*x.z^2
      - 119/2*x.y 30*x.y 26*x.a*x.b*x.d*x.z^2+23/12*x.y 30*x.y 26*x.a*x.g*x.z^2
      +11/6*x.y 30*x.y 26*x.b*x.f*x.z^2- 2/3*x.y 30*x.y 26*x.e*x.z^2+7/6*x.y 30*x.y 25*x.y 24*x.z
      +9/4*x.y 30*x.y 25*x.a^4*x.z- 43/4*x.y 30*x.y 25*x.a^2*x.d*x.z+3/4*x.y 30*x.y 25*x.a*x.f*x.z
      +11/8*x.y 30*x.y 25*x.d^2*x.z- 161/4*x.y 30*x.y 24*x.a^2*x.b*x.z+19/4*x.y 30*x.y 24*x.b*x.d*x.z
      - 1/3*x.y 30*x.y 24*x.g*x.z- 4*x.y 30*x.y 23*x.a^3*x.z^2+21/4*x.y 30*x.y 23*x.a*x.d*x.z^2
      - 1/4*x.y 30*x.y 23*x.f*x.z^2- 1729/3*x.y 30*x.a^6*x.b*x.z+3381/2*x.y 30*x.a^4*x.b*x.d*x.z
      - 15*x.y 30*x.a^4*x.g*x.z- 290/3*x.y 30*x.a^3*x.b*x.f*x.z+43/6*x.y 30*x.a^3*x.e*x.z
      - 1029/2*x.y 30*x.a^2*x.b*x.d^2*x.z+91/4*x.y 30*x.a^2*x.d*x.g*x.z
      +55/2*x.y 30*x.a*x.b*x.d*x.f*x.z- 2*x.y 30*x.a*x.d*x.e*x.z- x.y 30*x.a*x.f*x.g*x.z
      - 4*x.y 30*x.b*x.d^3*x.z- 1/4*x.y 30*x.b*x.f^2*x.z+1/4*x.y 30*x.d^2*x.g*x.z
      +1/12*x.y 30*x.e*x.f*x.z+17/12*x.y 29*x.y 28^3*x.a- 1/2*x.y 29*x.y 28^2*x.y 26*x.z
      - 35/6*x.y 29*x.y 28^2*x.a^3- 1/4*x.y 29*x.y 28^2*x.a*x.d+1/12*x.y 29*x.y 28^2*x.f
      +19/8*x.y 29*x.y 28*x.y 26*x.a^2*x.z- 25/12*x.y 29*x.y 28*x.y 26*x.d*x.z
      - 41/12*x.y 29*x.y 28*x.y 24*x.a- 10*x.y 29*x.y 28*x.a^5+221/6*x.y 29*x.y 28*x.a^3*x.d
      - 3*x.y 29*x.y 28*x.a^2*x.f- 3*x.y 29*x.y 28*x.a*x.d^2+1/3*x.y 29*x.y 28*x.d*x.f
      - 1/4*x.y 29*x.y 26^2*x.a*x.z^2+7/6*x.y 29*x.y 26*x.y 24*x.z- 13/12*x.y 29*x.y 26*x.a^4*x.z
      - 23/4*x.y 29*x.y 26*x.a^2*x.d*x.z+1/2*x.y 29*x.y 26*x.a*x.f*x.z+11/8*x.y 29*x.y 26*x.d^2*x.z
      - 41/12*x.y 29*x.y 24*x.a^3+19/4*x.y 29*x.y 24*x.a*x.d- 1/3*x.y 29*x.y 24*x.f+1/3*x.y 29*x.a^7
      +65/2*x.y 29*x.a^5*x.d- 17/6*x.y 29*x.a^4*x.f- 79/2*x.y 29*x.a^3*x.d^2+23/4*x.y 29*x.a^2*x.d*x.f
      - 4*x.y 29*x.a*x.d^3- 1/4*x.y 29*x.a*x.f^2+1/4*x.y 29*x.d^2*x.f- 14*x.y 28^3*x.a*x.b
      +2/3*x.y 28^2*x.y 27*x.a^2*x.z- 4/3*x.y 28^2*x.y 27*x.d*x.z- 4/3*x.y 28^2*x.y 26*x.b*x.z
      - 4/3*x.y 28^2*x.y 25*x.a- 932/3*x.y 28^2*x.a^3*x.b+186*x.y 28^2*x.a*x.b*x.d
      - 10/3*x.y 28^2*x.a*x.g- 10/3*x.y 28^2*x.b*x.f- 8/3*x.y 28*x.y 27*x.y 26*x.a*x.z^2
      +2/3*x.y 28*x.y 27*x.y 24*x.z- 34/3*x.y 28*x.y 27*x.a^4*x.z+8*x.y 28*x.y 27*x.a^2*x.d*x.z
      +x.y 28*x.y 27*x.d^2*x.z+2/3*x.y 28*x.y 26*x.y 25*x.z- 15*x.y 28*x.y 26*x.a^2*x.b*x.z
      - 2*x.y 28*x.y 26*x.b*x.d*x.z+x.y 28*x.y 25*x.a^3- 2*x.y 28*x.y 25*x.a*x.d
      - 34*x.y 28*x.y 24*x.a*x.b- 3*x.y 28*x.y 23*x.a^2*x.z+2*x.y 28*x.y 23*x.d*x.z
      - 656*x.y 28*x.a^5*x.b+1940*x.y 28*x.a^3*x.b*x.d- 52/3*x.y 28*x.a^3*x.g
      - 104*x.y 28*x.a^2*x.b*x.f+9*x.y 28*x.a^2*x.e- 600*x.y 28*x.a*x.b*x.d^2+24*x.y 28*x.a*x.d*x.g
      +24*x.y 28*x.b*x.d*x.f- 2*x.y 28*x.d*x.e- 2/3*x.y 28*x.f*x.g+4/9*x.y 27*x.y 26^2*x.z^3
      - 26/9*x.y 27*x.y 26*x.a^3*x.z^2+4*x.y 27*x.y 26*x.a*x.d*x.z^2- 2/9*x.y 27*x.y 26*x.f*x.z^2
      - 8/3*x.y 27*x.y 24*x.a^2*x.z+2/3*x.y 27*x.y 24*x.d*x.z+13/9*x.y 27*x.a^6*x.z
      +31*x.y 27*x.a^4*x.d*x.z- 28/9*x.y 27*x.a^3*x.f*x.z- 19*x.y 27*x.a^2*x.d^2*x.z
      +4/3*x.y 27*x.a*x.d*x.f*x.z+1/3*x.y 27*x.d^3*x.z- 2/3*x.y 26^2*x.a*x.b*x.z^2
      +2/3*x.y 26*x.y 25*x.d*x.z+4/3*x.y 26*x.y 24*x.b*x.z+1/3*x.y 26*x.y 23*x.a*x.z^2
      - 158/3*x.y 26*x.a^4*x.b*x.z- 2*x.y 26*x.a^2*x.b*x.d*x.z- x.y 26*x.a^2*x.g*x.z
      +4/3*x.y 26*x.a*x.b*x.f*x.z+9*x.y 26*x.b*x.d^2*x.z- 2/3*x.y 26*x.d*x.g*x.z+4/3*x.y 25*x.y 24*x.a
      - 2*x.y 25*x.a^5- 26/3*x.y 25*x.a^3*x.d+x.y 25*x.a^2*x.f+9*x.y 25*x.a*x.d^2- 2/3*x.y 25*x.d*x.f
      - x.y 24*x.y 23*x.z- 334/3*x.y 24*x.a^3*x.b+82*x.y 24*x.a*x.b*x.d- 8/3*x.y 24*x.a*x.g
      - 8/3*x.y 24*x.b*x.f+x.y 24*x.e+2/3*x.y 23*x.a^4*x.z+7*x.y 23*x.a^2*x.d*x.z
      - 2/3*x.y 23*x.a*x.f*x.z- 2*x.y 23*x.d^2*x.z+160/3*x.a^7*x.b+1868*x.a^5*x.b*x.d
      - 532/3*x.a^4*x.b*x.f+3*x.a^4*x.e- 2700*x.a^3*x.b*x.d^2+146/3*x.a^3*x.d*x.g
      +282*x.a^2*x.b*x.d*x.f- 24*x.a^2*x.d*x.e- 4*x.a^2*x.f*x.g+560*x.a*x.b*x.d^3- 6*x.a*x.b*x.f^2
      - 34*x.a*x.d^2*x.g+2*x.a*x.e*x.f- 34*x.b*x.d^2*x.f+3*x.d^2*x.e+2*x.d*x.f*x.g := by
  have j := h.eq17
  rw [h.tag17,h.p10,h.solveP11,h.solveP12,h.solveP13,h.solveP14,h.solveP15,h.solveT10,h.solveT11,h.raw2,h.raw3,h.raw4,h.solveT5,h.solveT6,h.solveT7,h.solveT9,h.solveV2,h.solveV3,h.solveV4,h.solveV5,h.solveV6,h.solveV7,h.solveV8] at j
  linear_combination -j

#print axioms solveP17

end Source

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
