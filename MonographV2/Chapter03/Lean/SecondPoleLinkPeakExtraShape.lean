import SecondPoleLinkPeakExtraRelations

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

structure Raw (K : Type) where
  a : K
  b : K
  d : K
  z : K
  y : Fin 31→K
  f : K
  g : K
  e : K

structure Source (x : Raw K) (Y T V W P L : ℕ→K) : Prop where
  raw2 : T 10=3/8*x.y 30*x.z+x.a
  raw3 : T 9=3/8*x.y 29+x.b
  raw4 : T 8=x.d
  p9 : P 11=x.e
  p10 : P 10=0
  p11 : P 9=V 6*P 11
  l6 : L 6=x.f
  l7 : L 5=x.g
  tag2 : Y 30=x.y 30*x.z
  tag3 : Y 29=x.y 29
  tag4 : Y 28=x.y 28
  tag5 : Y 27=x.y 27*x.z
  tag6 : Y 26=x.y 26*x.z
  tag7 : Y 25=x.y 25
  tag8 : Y 24=x.y 24
  tag9 : Y 23=x.y 23*x.z
  tag10 : Y 22=x.y 22*x.z
  tag11 : Y 21=x.y 21
  tag12 : Y 20=x.y 20
  tag13 : Y 19=x.y 19*x.z
  tag14 : Y 18=x.y 18*x.z
  tag15 : Y 17=x.y 17
  tag16 : Y 16=x.y 16
  tag17 : Y 15=x.y 15*x.z
  eq2 : Y 30=2*T 10+V 6
  eq3 : Y 29=2*T 9+V 5
  eq4 : Y 28=T 10^2+2*T 10*V 6+2*T 8+V 4
  eq5 : Y 27=2*T 10*T 9+2*T 10*V 5+2*T 9*V 6+2*T 7+V 3
  eq6 : Y 26=T 10^2*V 6+2*T 10*T 8+2*T 10*V 4+2*T 8*V 6+2*T 6+V 2
  eq7 : Y 25=T 10^2*V 5+2*T 10*T 9*V 6+2*T 10*T 7+2*T 10*V 3+2*T 9*T 8+2*T 9*V 4+2*T 8*V 5+2*T 7*V 6+2*T 5+V 1
  eq8 : Y 24=T 10^2*V 4+2*T 10*T 8*V 6+2*T 10*T 6+2*T 10*V 2+T 8^2+2*T 8*V 4+2*T 6*V 6+V 0
  eq9 : Y 23=P 11+T 10^2*V 3+2*T 10*T 9*V 4+2*T 10*T 8*V 5+2*T 10*T 7*V 6+2*T 10*T 5+2*T 10*V 1+2*T 9*T 8*V 6
      +2*T 9*T 6+2*T 9*V 2+2*T 8*T 7+2*T 8*V 3+2*T 7*V 4+2*T 6*V 5+2*T 5*V 6+2*T 3
  eq10 : Y 22=P 10+2*T 2+T 10^2*V 2+2*T 10*T 8*V 4+2*T 10*T 6*V 6+2*T 10*V 0+T 8^2*V 6+2*T 8*T 6+2*T 8*V 2+2*T 6*V 4
  eq11 : Y 21=P 9+P 11*T 10+2*T 1+T 10^2*V 1+2*T 10*T 9*V 2+2*T 10*T 8*V 3+2*T 10*T 7*V 4+2*T 10*T 6*V 5
      +2*T 10*T 5*V 6+2*T 10*T 3+2*T 9*T 8*V 4+2*T 9*T 6*V 6+2*T 9*V 0+T 8^2*V 5+2*T 8*T 7*V 6
      +2*T 8*T 5+2*T 8*V 1+2*T 7*T 6+2*T 7*V 2+2*T 6*V 3+2*T 5*V 4+2*T 3*V 6
  eq12 : Y 20=P 10*T 10+P 8+2*T 2*T 10+2*T 2*V 6+T 10^2*V 0+2*T 10*T 8*V 2+2*T 10*T 6*V 4+T 8^2*V 4+2*T 8*T 6*V 6
      +2*T 8*V 0+T 6^2+2*T 6*V 2
  eq13 : Y 19=P 10*T 9+P 9*T 10+P 7+P 11*T 8+2*T 2*T 9+2*T 2*V 5+2*T 1*T 10+2*T 1*V 6+2*T 10*T 9*V 0+2*T 10*T 8*V 1
      +2*T 10*T 7*V 2+2*T 10*T 6*V 3+2*T 10*T 5*V 4+2*T 10*T 3*V 6+2*T 9*T 8*V 2+2*T 9*T 6*V 4
      +T 8^2*V 3+2*T 8*T 7*V 4+2*T 8*T 6*V 5+2*T 8*T 5*V 6+2*T 8*T 3+2*T 7*T 6*V 6+2*T 7*V 0+2*T 6*T 5
      +2*T 6*V 1+2*T 5*V 2+2*T 3*V 4
  eq14 : Y 18=P 10*T 8+P 8*T 10+P 6+2*T 2*T 10*V 6+2*T 2*T 8+2*T 2*V 4+2*T 10*T 8*V 0+2*T 10*T 6*V 2+T 8^2*V 2
      +2*T 8*T 6*V 4+T 6^2*V 6+2*T 6*V 0
  eq15 : Y 17=P 10*T 7+P 9*T 8+P 8*T 9+P 7*T 10+P 5+P 11*T 6+2*T 2*T 10*V 5+2*T 2*T 9*V 6+2*T 2*T 7+2*T 2*V 3
      +2*T 1*T 10*V 6+2*T 1*T 8+2*T 1*V 4+2*T 10*T 7*V 0+2*T 10*T 6*V 1+2*T 10*T 5*V 2+2*T 10*T 3*V 4
      +2*T 9*T 8*V 0+2*T 9*T 6*V 2+T 8^2*V 1+2*T 8*T 7*V 2+2*T 8*T 6*V 3+2*T 8*T 5*V 4+2*T 8*T 3*V 6
      +2*T 7*T 6*V 4+T 6^2*V 5+2*T 6*T 5*V 6+2*T 6*T 3+2*T 5*V 0+2*T 3*V 2
  eq16 : Y 16=P 10*T 6+P 8*T 8+P 6*T 10+P 4+2*T 2*T 10*V 4+2*T 2*T 8*V 6+2*T 2*T 6+2*T 2*V 2+2*T 10*T 6*V 0
      +T 8^2*V 0+2*T 8*T 6*V 2+T 6^2*V 4
  eq17 : Y 15=P 10*T 5+P 9*T 6+P 8*T 7+P 7*T 8+P 6*T 9+P 5*T 10+P 3+2*T 2*T 10*V 3+2*T 2*T 9*V 4+2*T 2*T 8*V 5
      +2*T 2*T 7*V 6+2*T 2*T 5+2*T 2*V 1+2*T 1*T 10*V 4+2*T 1*T 8*V 6+2*T 1*T 6+2*T 1*V 2
      +2*T 10*T 5*V 0+2*T 10*T 3*V 2+2*T 9*T 6*V 0+2*T 8*T 7*V 0+2*T 8*T 6*V 1+2*T 8*T 5*V 2
      +2*T 8*T 3*V 4+2*T 7*T 6*V 2+T 6^2*V 3+2*T 6*T 5*V 4+2*T 6*T 3*V 6+2*T 3*V 0
  lo2 : T 10=V 6+W 2
  lo3 : T 9=V 5+W 1
  lo4 : T 8=V 6*W 2+V 4+W 0
  lo5 : T 7=V 6*W 1+V 5*W 2+V 3
  lo6 : T 6=L 6+V 6*W 0+V 4*W 2+V 2
  lo7 : T 5=L 5+V 5*W 0+V 4*W 1+V 3*W 2+V 1
  lo8 : 0=L 4+V 4*W 0+V 2*W 2+V 0
  lo9 : T 3=L 3+V 3*W 0+V 2*W 1+V 1*W 2
  lo10 : T 2=L 2+V 2*W 0+V 0*W 2
  lo11 : T 1=L 1+V 1*W 0+V 0*W 1

#print axioms Raw
#print axioms Source

def c0 (V P : ℕ→K) : K :=
  - P 8*V 6+P 6

#print axioms c0

def d0 (V P : ℕ→K) : K :=
  - P 8*V 5+P 5- P 11*V 2

#print axioms d0

def c1 (V W L : ℕ→K) : K :=
  L 2+L 6*V 6*W 2- L 6*V 4- L 4*W 2

#print axioms c1

def d1 (V W P L : ℕ→K) : K :=
  L 1+L 6*V 5*W 2- L 6*V 3- L 5*V 4- L 4*W 1+L 3*V 6- L 3*W 2+P 11*V 6- P 11*W 2

#print axioms d1

def c2 (V W L : ℕ→K) : K :=
  L 6- V 6*W 2^2+V 6*W 0+V 4*W 2- V 2+W 2^3- 2*W 2*W 0

#print axioms c2

def d2 (V W L : ℕ→K) : K :=
  L 5+V 6^2*W 1+V 6*V 5*W 2- V 6*V 3- 4*V 6*W 2*W 1- V 5*W 2^2+V 5*W 0+V 4*W 1+V 3*W 2- V 1+3*W 2^2*W 1
      - 2*W 1*W 0

#print axioms d2

variable [CharZero K] {x : Raw K} {Y T V W P L : ℕ→K}
namespace Source
variable (h : Source x Y T V W P L)
include h

theorem solveV2 : V 6=1/4*x.y 30*x.z- 2*x.a := by
  have j := h.eq2
  rw [h.tag2,h.raw2] at j
  linear_combination -j

#print axioms solveV2

theorem solveW2 : W 2=1/8*x.y 30*x.z+3*x.a := by
  have l := h.lo2
  rw [h.raw2,h.solveV2] at l
  linear_combination -l

#print axioms solveW2

theorem solveV3 : V 5=1/4*x.y 29- 2*x.b := by
  have j := h.eq3
  rw [h.tag3,h.raw3] at j
  linear_combination -j

#print axioms solveV3

theorem solveW3 : W 1=1/8*x.y 29+3*x.b := by
  have l := h.lo3
  rw [h.raw3,h.solveV3] at l
  linear_combination -l

#print axioms solveW3

theorem solveV4 : V 4= -21/64*x.y 30^2*x.z^2+1/4*x.y 30*x.a*x.z+x.y 28+3*x.a^2- 2*x.d := by
  have j := h.eq4
  rw [h.tag4,h.raw2,h.raw4,h.solveV2] at j
  linear_combination -j

#print axioms solveV4

theorem solveW4 : W 0=19/64*x.y 30^2*x.z^2- 3/4*x.y 30*x.a*x.z- x.y 28+3*x.a^2+3*x.d := by
  have l := h.lo4
  rw [h.raw4,h.solveV2,h.solveV4,h.solveW2] at l
  linear_combination -l

#print axioms solveW4

theorem solveV5 : V 3= -25/96*x.y 30*x.y 29*x.z- 1/4*x.y 30*x.b*x.z- 1/4*x.y 29*x.a+1/3*x.y 27*x.z+10*x.a*x.b := by
  have j := h.eq5
  rw [h.tag5,h.raw2,h.raw3,h.solveV2,h.solveV3] at j
  have l := h.lo5
  rw [h.solveV2,h.solveV3,h.solveW2,h.solveW3] at l
  linear_combination -j/3-2*l/3

#print axioms solveV5

theorem solveT5 : T 7= -19/96*x.y 30*x.y 29*x.z+1/4*x.y 30*x.b*x.z+1/4*x.y 29*x.a+1/3*x.y 27*x.z- 2*x.a*x.b := by
  have j := h.eq5
  rw [h.tag5,h.raw2,h.raw3,h.solveV2,h.solveV3] at j
  have l := h.lo5
  rw [h.solveV2,h.solveV3,h.solveW2,h.solveW3] at l
  linear_combination -j/3+l/3

#print axioms solveT5

theorem solveV6 : V 2=37/768*x.y 30^3*x.z^3+43/32*x.y 30^2*x.a*x.z^2- 1/6*x.y 30*x.y 28*x.z- 11/4*x.y 30*x.a^2*x.z
      - 1/4*x.y 30*x.d*x.z- 4*x.y 28*x.a+1/3*x.y 26*x.z- 10/3*x.a^3+10*x.a*x.d- 2/3*x.f := by
  have j := h.eq6
  rw [h.tag6,h.raw2,h.raw4,h.solveV2,h.solveV4] at j
  have l := h.lo6
  rw [h.l6,h.solveV2,h.solveV4,h.solveW2,h.solveW4] at l
  linear_combination -j/3-2*l/3

#print axioms solveV6

theorem solveT6 : T 6=125/1536*x.y 30^3*x.z^3- 25/64*x.y 30^2*x.a*x.z^2- 7/24*x.y 30*x.y 28*x.z+5/8*x.y 30*x.a^2*x.z
      +1/4*x.y 30*x.d*x.z+x.y 28*x.a+1/3*x.y 26*x.z- 1/3*x.a^3- 2*x.a*x.d+1/3*x.f := by
  have j := h.eq6
  rw [h.tag6,h.raw2,h.raw4,h.solveV2,h.solveV4] at j
  have l := h.lo6
  rw [h.l6,h.solveV2,h.solveV4,h.solveW2,h.solveW4] at l
  linear_combination -j/3+l/3

#print axioms solveT6

theorem solveV7 : V 1=149/768*x.y 30^2*x.y 29*x.z^2+41/32*x.y 30^2*x.b*x.z^2+31/48*x.y 30*x.y 29*x.a*x.z
      - 1/4*x.y 30*x.y 27*x.z^2- 5/2*x.y 30*x.a*x.b*x.z- 1/6*x.y 29*x.y 28- 1/4*x.y 29*x.a^2
      - 1/4*x.y 29*x.d- 4*x.y 28*x.b- 2/3*x.y 27*x.a*x.z+1/3*x.y 25- 30*x.a^2*x.b+10*x.b*x.d- 2/3*x.g := by
  have j := h.eq7
  rw [h.tag7,h.raw2,h.raw3,h.raw4,h.solveT5,h.solveV2,h.solveV3,h.solveV4,h.solveV5] at j
  have l := h.lo7
  rw [h.l7,h.solveV3,h.solveV4,h.solveV5,h.solveW2,h.solveW3,h.solveW4] at l
  linear_combination -j/3-2*l/3

#print axioms solveV7

theorem solveT7 : T 5=299/1536*x.y 30^2*x.y 29*x.z^2- 21/64*x.y 30^2*x.b*x.z^2- 31/96*x.y 30*x.y 29*x.a*x.z
      - 5/24*x.y 30*x.y 27*x.z^2+1/4*x.y 30*x.a*x.b*x.z- 7/24*x.y 29*x.y 28+1/8*x.y 29*x.a^2
      +1/4*x.y 29*x.d+x.y 28*x.b+1/3*x.y 27*x.a*x.z+1/3*x.y 25+3*x.a^2*x.b- 2*x.b*x.d+1/3*x.g := by
  have j := h.eq7
  rw [h.tag7,h.raw2,h.raw3,h.raw4,h.solveT5,h.solveV2,h.solveV3,h.solveV4,h.solveV5] at j
  have l := h.lo7
  rw [h.l7,h.solveV3,h.solveV4,h.solveV5,h.solveW2,h.solveW3,h.solveW4] at l
  linear_combination -j/3+l/3

#print axioms solveT7

theorem solveV8 : V 0= -1127/12288*x.y 30^4*x.z^4- 31/128*x.y 30^3*x.a*x.z^3+67/192*x.y 30^2*x.y 28*x.z^2
      - 79/32*x.y 30^2*x.a^2*x.z^2+5/8*x.y 30^2*x.d*x.z^2+3/4*x.y 30*x.y 28*x.a*x.z
      - 2/3*x.y 30*x.y 26*x.z^2+43/6*x.y 30*x.a^3*x.z- 2*x.y 30*x.a*x.d*x.z+1/12*x.y 30*x.f*x.z
      +9*x.y 28*x.a^2- 2*x.y 28*x.d+x.y 24+3*x.a^4- 24*x.a^2*x.d+2*x.a*x.f+3*x.d^2 := by
  have j := h.eq8
  rw [h.tag8,h.raw2,h.raw4,h.solveT6,h.solveV2,h.solveV4,h.solveV6] at j
  linear_combination -j

#print axioms solveV8

theorem solveT9 : T 3= -1507/6144*x.y 30^3*x.y 29*x.z^3- 11/256*x.y 30^3*x.b*x.z^3- 67/768*x.y 30^2*x.y 29*x.a*x.z^2
      +107/384*x.y 30^2*x.y 27*x.z^3- 107/32*x.y 30^2*x.a*x.b*x.z^2+35/64*x.y 30*x.y 29*x.y 28*x.z
      - 11/32*x.y 30*x.y 29*x.a^2*x.z+1/32*x.y 30*x.y 29*x.d*x.z+1/8*x.y 30*x.y 28*x.b*x.z
      +1/24*x.y 30*x.y 27*x.a*x.z^2- 1/3*x.y 30*x.y 25*x.z+39/4*x.y 30*x.a^2*x.b*x.z
      - 1/4*x.y 30*x.b*x.d*x.z+1/24*x.y 30*x.g*x.z+1/8*x.y 29*x.y 28*x.a- 1/3*x.y 29*x.y 26*x.z
      +7/12*x.y 29*x.a^3- 1/4*x.y 29*x.a*x.d+1/24*x.y 29*x.f- 1/3*x.y 28*x.y 27*x.z+11*x.y 28*x.a*x.b
      +1/2*x.y 27*x.a^2*x.z+1/2*x.y 23*x.z+30*x.a^3*x.b- 30*x.a*x.b*x.d+x.a*x.g+x.b*x.f- 1/2*x.e := by
  have j := h.eq9
  rw [h.tag9,h.p9,h.raw2,h.raw3,h.raw4,h.solveT5,h.solveT6,h.solveT7,h.solveV2,h.solveV3,h.solveV4,h.solveV5,h.solveV6,h.solveV7] at j
  linear_combination -j/2

#print axioms solveT9

theorem solveT10 : T 2=1/2*x.y 22*x.z+1641/32768*x.y 30^5*x.z^5- 5/4096*x.y 30^4*x.a*x.z^4- 413/1536*x.y 30^3*x.y 28*x.z^3
      +205/256*x.y 30^3*x.a^2*x.z^3- 1/512*x.y 30^3*x.d*x.z^3+17/64*x.y 30^2*x.y 28*x.a*x.z^2
      +39/128*x.y 30^2*x.y 26*x.z^3+27/32*x.y 30^2*x.a^3*x.z^2- 153/64*x.y 30^2*x.a*x.d*x.z^2
      +3/32*x.y 30^2*x.f*x.z^2+7/24*x.y 30*x.y 28^2*x.z- 21/8*x.y 30*x.y 28*x.a^2*x.z
      +5/8*x.y 30*x.y 26*x.a*x.z^2- 3/8*x.y 30*x.y 24*x.z- 51/8*x.y 30*x.a^4*x.z
      +69/8*x.y 30*x.a^2*x.d*x.z- 1/2*x.y 30*x.a*x.f*x.z- x.y 28^2*x.a- 1/3*x.y 28*x.y 26*x.z
      - 23/3*x.y 28*x.a^3+8*x.y 28*x.a*x.d- 1/3*x.y 28*x.f- 1/2*x.y 26*x.a^2*x.z- x.y 24*x.a- x.a^5
      +21*x.a^3*x.d- 2*x.a^2*x.f- 12*x.a*x.d^2+x.d*x.f := by
  have j := h.eq10
  rw [h.tag10,h.p10,h.raw2,h.raw4,h.solveT6,h.solveV2,h.solveV4,h.solveV6,h.solveV8] at j
  linear_combination -j/2

#print axioms solveT10

theorem solveP11 : P 9=1/4*x.y 30*x.e*x.z- 2*x.a*x.e := by
  rw [h.p11,h.p9,h.solveV2]
  ring

#print axioms solveP11

theorem solveT11 : T 1=1/2*x.y 21+7213/32768*x.y 30^4*x.y 29*x.z^4- 29/4096*x.y 30^4*x.b*x.z^4
      - 857/3072*x.y 30^3*x.y 29*x.a*x.z^3- 721/3072*x.y 30^3*x.y 27*x.z^4
      +59/128*x.y 30^3*x.a*x.b*x.z^3- 189/256*x.y 30^2*x.y 29*x.y 28*x.z^2
      - 53/256*x.y 30^2*x.y 29*x.a^2*x.z^2- 1/512*x.y 30^2*x.y 29*x.d*x.z^2
      +9/32*x.y 30^2*x.y 28*x.b*x.z^2+119/384*x.y 30^2*x.y 27*x.a*x.z^3+101/384*x.y 30^2*x.y 25*x.z^2
      +21/32*x.y 30^2*x.a^2*x.b*x.z^2- 155/64*x.y 30^2*x.b*x.d*x.z^2+19/192*x.y 30^2*x.g*x.z^2
      +29/48*x.y 30*x.y 29*x.y 28*x.a*x.z+109/192*x.y 30*x.y 29*x.y 26*x.z^2
      - 61/48*x.y 30*x.y 29*x.a^3*x.z+1/32*x.y 30*x.y 29*x.a*x.d*x.z- 1/192*x.y 30*x.y 29*x.f*x.z
      +13/24*x.y 30*x.y 28*x.y 27*x.z^2- 3/2*x.y 30*x.y 28*x.a*x.b*x.z+7/16*x.y 30*x.y 27*x.a^2*x.z^2
      +5/8*x.y 30*x.y 26*x.b*x.z^2- 3/8*x.y 30*x.y 25*x.a*x.z- 5/16*x.y 30*x.y 23*x.z^2
      - 9/2*x.y 30*x.a^3*x.b*x.z+27/4*x.y 30*x.a*x.b*x.d*x.z- 1/4*x.y 30*x.a*x.g*x.z
      - 1/8*x.y 30*x.b*x.f*x.z+7/24*x.y 29*x.y 28^2- 1/4*x.y 29*x.y 28*x.a^2
      - 3/8*x.y 29*x.y 26*x.a*x.z- 3/8*x.y 29*x.y 24+5/8*x.y 29*x.a^4+15/8*x.y 29*x.a^2*x.d
      - 1/8*x.y 29*x.a*x.f- x.y 28^2*x.b- 1/3*x.y 28*x.y 27*x.a*x.z- 1/3*x.y 28*x.y 25
      - 6*x.y 28*x.a^2*x.b+8*x.y 28*x.b*x.d- 1/3*x.y 28*x.g- 1/3*x.y 27*x.y 26*x.z^2
      +5/6*x.y 27*x.a^3*x.z- x.y 26*x.a*x.b*x.z- 1/2*x.y 25*x.a^2- x.y 24*x.b+1/2*x.y 23*x.a*x.z
      +43*x.a^4*x.b+21*x.a^2*x.b*x.d+x.a^2*x.g- 3*x.a*x.b*x.f- 12*x.b*x.d^2+x.d*x.g := by
  have j := h.eq11
  rw [h.tag11,h.solveP11,h.p9,h.raw2,h.raw3,h.raw4,h.solveT5,h.solveT6,h.solveT7,h.solveT9,h.solveV2,h.solveV3,h.solveV4,h.solveV5,h.solveV6,h.solveV7,h.solveV8] at j
  linear_combination -j/2

#print axioms solveT11

theorem solveL8 : L 4=375/2048*x.y 30^4*x.z^4- 25/64*x.y 30^3*x.a*x.z^3- 61/64*x.y 30^2*x.y 28*x.z^2
      - 15/16*x.y 30^2*x.a^2*x.z^2+63/64*x.y 30^2*x.d*x.z^2+5/4*x.y 30*x.y 28*x.a*x.z
      +5/8*x.y 30*x.y 26*x.z^2+3*x.y 30*x.a^3*x.z- 3/4*x.y 30*x.a*x.d*x.z+x.y 28^2+3*x.y 28*x.a^2
      - 3*x.y 28*x.d- x.y 26*x.a*x.z- x.y 24- 2*x.a^4- 9*x.a^2*x.d+3*x.d^2 := by
  have l := h.lo8
  rw [h.solveV4,h.solveV6,h.solveV8,h.solveW2,h.solveW4] at l
  linear_combination -l

#print axioms solveL8

theorem solveL9 : L 3= -203/1024*x.y 30^3*x.y 29*x.z^3- 35/128*x.y 30^3*x.b*x.z^3- 133/128*x.y 30^2*x.y 29*x.a*x.z^2
      +27/128*x.y 30^2*x.y 27*x.z^3- 225/16*x.y 30^2*x.a*x.b*x.z^2+21/64*x.y 30*x.y 29*x.y 28*x.z
      - 21/16*x.y 30*x.y 29*x.a^2*x.z+7/8*x.y 30*x.y 29*x.d*x.z+7/8*x.y 30*x.y 28*x.b*x.z
      +9/8*x.y 30*x.y 27*x.a*x.z^2- 3/8*x.y 30*x.y 25*x.z+75/2*x.y 30*x.a^2*x.b*x.z+1/8*x.y 30*x.g*x.z
      +7/8*x.y 29*x.y 28*x.a- 3/8*x.y 29*x.y 26*x.z+5/2*x.y 29*x.a^3+1/8*x.y 29*x.f+45*x.y 28*x.a*x.b
      +3/2*x.y 27*x.a^2*x.z- x.y 27*x.d*x.z- x.y 26*x.b*x.z- x.y 25*x.a+1/2*x.y 23*x.z+100*x.a^3*x.b
      - 120*x.a*x.b*x.d+3*x.a*x.g+3*x.b*x.f- 1/2*x.e := by
  have l := h.lo9
  rw [h.solveT9,h.solveV5,h.solveV6,h.solveV7,h.solveW2,h.solveW3,h.solveW4] at l
  linear_combination -l

#print axioms solveL9

theorem solveL10 : L 2=1/2*x.y 22*x.z+387/8192*x.y 30^5*x.z^5- 15/256*x.y 30^4*x.a*x.z^4- 55/256*x.y 30^3*x.y 28*x.z^3
      +225/64*x.y 30^3*x.a^2*x.z^3- 77/512*x.y 30^3*x.d*x.z^3+49/32*x.y 30^2*x.y 28*x.a*x.z^2
      +37/128*x.y 30^2*x.y 26*x.z^3+9/4*x.y 30^2*x.a^3*x.z^2- 717/64*x.y 30^2*x.a*x.d*x.z^2
      +9/32*x.y 30^2*x.f*x.z^2+1/8*x.y 30*x.y 28^2*x.z- 45/4*x.y 30*x.y 28*x.a^2*x.z
      +1/2*x.y 30*x.y 28*x.d*x.z+23/8*x.y 30*x.y 26*x.a*x.z^2- 1/2*x.y 30*x.y 24*x.z
      - 45/2*x.y 30*x.a^4*x.z+273/8*x.y 30*x.a^2*x.d*x.z- 3/2*x.y 30*x.a*x.f*x.z+3/8*x.y 30*x.d^2*x.z
      - 5*x.y 28^2*x.a- 26*x.y 28*x.a^3+36*x.y 28*x.a*x.d- x.y 28*x.f- 3/2*x.y 26*x.a^2*x.z
      - x.y 26*x.d*x.z- 4*x.y 24*x.a+73*x.a^3*x.d- 6*x.a^2*x.f- 51*x.a*x.d^2+3*x.d*x.f := by
  have l := h.lo10
  rw [h.solveT10,h.solveV6,h.solveV8,h.solveW2,h.solveW4] at l
  linear_combination -l

#print axioms solveL10

theorem solveL11 : L 1=1/2*x.y 21+1069/6144*x.y 30^4*x.y 29*x.z^4- 115/1024*x.y 30^4*x.b*x.z^4
      - 151/512*x.y 30^3*x.y 29*x.a*x.z^3- 493/3072*x.y 30^3*x.y 27*x.z^4
      +185/64*x.y 30^3*x.a*x.b*x.z^3- 827/1536*x.y 30^2*x.y 29*x.y 28*x.z^2
      +5/64*x.y 30^2*x.y 29*x.a^2*x.z^2- 301/512*x.y 30^2*x.y 29*x.d*x.z^2
      +109/64*x.y 30^2*x.y 28*x.b*x.z^2+41/128*x.y 30^2*x.y 27*x.a*x.z^3+21/128*x.y 30^2*x.y 25*x.z^2
      +45/4*x.y 30^2*x.a^2*x.b*x.z^2- 711/64*x.y 30^2*x.b*x.d*x.z^2+19/64*x.y 30^2*x.g*x.z^2
      +33/32*x.y 30*x.y 29*x.y 28*x.a*x.z+125/192*x.y 30*x.y 29*x.y 26*x.z^2
      - 103/24*x.y 30*x.y 29*x.a^3*x.z- 59/32*x.y 30*x.y 29*x.a*x.d*x.z- 1/64*x.y 30*x.y 29*x.f*x.z
      +7/24*x.y 30*x.y 28*x.y 27*x.z^2- 37/4*x.y 30*x.y 28*x.a*x.b*x.z+11/16*x.y 30*x.y 27*x.a^2*x.z^2
      +3/4*x.y 30*x.y 27*x.d*x.z^2+21/8*x.y 30*x.y 26*x.b*x.z^2- 1/8*x.y 30*x.y 25*x.a*x.z
      - 5/16*x.y 30*x.y 23*x.z^2- 41*x.y 30*x.a^3*x.b*x.z+111/4*x.y 30*x.a*x.b*x.d*x.z
      - 3/4*x.y 30*x.a*x.g*x.z- 3/8*x.y 30*x.b*x.f*x.z+1/8*x.y 29*x.y 28^2- 9/8*x.y 29*x.y 28*x.a^2
      +1/2*x.y 29*x.y 28*x.d- 3/8*x.y 29*x.y 26*x.a*x.z- 1/2*x.y 29*x.y 24+x.y 29*x.a^4
      +51/8*x.y 29*x.a^2*x.d- 3/8*x.y 29*x.a*x.f+3/8*x.y 29*x.d^2- 5*x.y 28^2*x.b
      - x.y 28*x.y 27*x.a*x.z- 51*x.y 28*x.a^2*x.b+36*x.y 28*x.b*x.d- x.y 28*x.g
      - 1/3*x.y 27*x.y 26*x.z^2+17/6*x.y 27*x.a^3*x.z+2*x.y 27*x.a*x.d*x.z- x.y 26*x.a*x.b*x.z
      - 3/2*x.y 25*x.a^2- x.y 25*x.d- 4*x.y 24*x.b+1/2*x.y 23*x.a*x.z+124*x.a^4*x.b+153*x.a^2*x.b*x.d
      +3*x.a^2*x.g- 9*x.a*x.b*x.f- 51*x.b*x.d^2+3*x.d*x.g := by
  have l := h.lo11
  rw [h.solveT11,h.solveV7,h.solveV8,h.solveW3,h.solveW4] at l
  linear_combination -l

#print axioms solveL11

end Source

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
