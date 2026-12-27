import SecondPoleLinkPeakExtraRelations

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K : Type} [Field K]

variable [CharZero K]

structure Input (K : Type) where
  a : K
  b : K
  d : K
  z : K
  y : Fin 31→K

structure Source (x : Input K) (Y T V W : ℕ→K) (h : K) : Prop extends Relations Y T V W h where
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
  tag13 : Y 19=x.y 19*x.z
  raw2 : T 10=3/8*x.y 30*x.z+x.a
  raw3 : T 9=3/8*x.y 29+x.b
  raw4 : T 8=x.d

variable {x : Input K} {Y T V W : ℕ→K} {p : K}
namespace Source

theorem solutionV2 (h : Source x Y T V W p) : V 6=1/4*x.y 30*x.z- 2*x.a := by
  have e := h.y2
  rw [h.tag2,h.raw2] at e
  linear_combination -e

theorem solutionW2 (h : Source x Y T V W p) : W 2=1/8*x.y 30*x.z+3*x.a := by
  have l := h.l2
  rw [h.raw2,h.solutionV2] at l
  linear_combination -l

theorem solutionV3 (h : Source x Y T V W p) : V 5=1/4*x.y 29- 2*x.b := by
  have e := h.y3
  rw [h.tag3,h.raw3] at e
  linear_combination -e

theorem solutionW3 (h : Source x Y T V W p) : W 1=1/8*x.y 29+3*x.b := by
  have l := h.l3
  rw [h.raw3,h.solutionV3] at l
  linear_combination -l

theorem solutionV4 (h : Source x Y T V W p) : V 4= -21/64*x.y 30^2*x.z^2+1/4*x.y 30*x.a*x.z+x.y 28+3*x.a^2- 2*x.d := by
  have e := h.y4
  rw [h.tag4,h.raw2,h.raw4,h.solutionV2] at e
  linear_combination -e

theorem solutionW4 (h : Source x Y T V W p) : W 0=19/64*x.y 30^2*x.z^2- 3/4*x.y 30*x.a*x.z- x.y 28+3*x.a^2+3*x.d := by
  have l := h.l4
  rw [h.raw4,h.solutionV2,h.solutionV4,h.solutionW2] at l
  linear_combination -l

theorem solutionV5 (h : Source x Y T V W p) : V 3= -25/96*x.y 30*x.y 29*x.z- 1/4*x.y 30*x.b*x.z- 1/4*x.y 29*x.a+1/3*x.y 27*x.z+10*x.a*x.b := by
  have e := h.y5
  rw [h.tag5,h.raw2,h.raw3,h.solutionV2,h.solutionV3] at e
  have l := h.l5
  rw [h.solutionV2,h.solutionV3,h.solutionW2,h.solutionW3] at l
  linear_combination -e/3-2*l/3

theorem solutionT5 (h : Source x Y T V W p) : T 7= -19/96*x.y 30*x.y 29*x.z+1/4*x.y 30*x.b*x.z+1/4*x.y 29*x.a+1/3*x.y 27*x.z- 2*x.a*x.b := by
  have e := h.y5
  rw [h.tag5,h.raw2,h.raw3,h.solutionV2,h.solutionV3] at e
  have l := h.l5
  rw [h.solutionV2,h.solutionV3,h.solutionW2,h.solutionW3] at l
  linear_combination -e/3+l/3

theorem solutionV6 (h : Source x Y T V W p) : V 2=37/768*x.y 30^3*x.z^3+43/32*x.y 30^2*x.a*x.z^2- 1/6*x.y 30*x.y 28*x.z- 11/4*x.y 30*x.a^2*x.z- 1/4*x.y 30*x.d*x.z- 4*x.y 28*x.a
      +1/3*x.y 26*x.z- 10/3*x.a^3+10*x.a*x.d := by
  have e := h.y6
  rw [h.tag6,h.raw2,h.raw4,h.solutionV2,h.solutionV4] at e
  have l := h.l6
  rw [h.solutionV2,h.solutionV4,h.solutionW2,h.solutionW4] at l
  linear_combination -e/3-2*l/3

theorem solutionT6 (h : Source x Y T V W p) : T 6=125/1536*x.y 30^3*x.z^3- 25/64*x.y 30^2*x.a*x.z^2- 7/24*x.y 30*x.y 28*x.z+5/8*x.y 30*x.a^2*x.z+1/4*x.y 30*x.d*x.z+x.y 28*x.a
      +1/3*x.y 26*x.z- 1/3*x.a^3- 2*x.a*x.d := by
  have e := h.y6
  rw [h.tag6,h.raw2,h.raw4,h.solutionV2,h.solutionV4] at e
  have l := h.l6
  rw [h.solutionV2,h.solutionV4,h.solutionW2,h.solutionW4] at l
  linear_combination -e/3+l/3

theorem solutionV7 (h : Source x Y T V W p) : V 1=149/768*x.y 30^2*x.y 29*x.z^2+41/32*x.y 30^2*x.b*x.z^2+31/48*x.y 30*x.y 29*x.a*x.z- 1/4*x.y 30*x.y 27*x.z^2- 5/2*x.y 30*x.a*x.b*x.z
      - 1/6*x.y 29*x.y 28- 1/4*x.y 29*x.a^2- 1/4*x.y 29*x.d- 4*x.y 28*x.b- 2/3*x.y 27*x.a*x.z+1/3*x.y 25- 30*x.a^2*x.b+10*x.b*x.d := by
  have e := h.y7
  rw [h.tag7,h.raw2,h.raw3,h.raw4,h.solutionT5,h.solutionV2,h.solutionV3,h.solutionV4,h.solutionV5] at e
  have l := h.l7
  rw [h.solutionV3,h.solutionV4,h.solutionV5,h.solutionW2,h.solutionW3,h.solutionW4] at l
  linear_combination -e/3-2*l/3

theorem solutionT7 (h : Source x Y T V W p) : T 5=299/1536*x.y 30^2*x.y 29*x.z^2- 21/64*x.y 30^2*x.b*x.z^2- 31/96*x.y 30*x.y 29*x.a*x.z- 5/24*x.y 30*x.y 27*x.z^2+1/4*x.y 30*x.a*x.b*x.z
      - 7/24*x.y 29*x.y 28+1/8*x.y 29*x.a^2+1/4*x.y 29*x.d+x.y 28*x.b+1/3*x.y 27*x.a*x.z+1/3*x.y 25+3*x.a^2*x.b- 2*x.b*x.d := by
  have e := h.y7
  rw [h.tag7,h.raw2,h.raw3,h.raw4,h.solutionT5,h.solutionV2,h.solutionV3,h.solutionV4,h.solutionV5] at e
  have l := h.l7
  rw [h.solutionV3,h.solutionV4,h.solutionV5,h.solutionW2,h.solutionW3,h.solutionW4] at l
  linear_combination -e/3+l/3

theorem solutionV8 (h : Source x Y T V W p) : V 0= -1127/12288*x.y 30^4*x.z^4- 31/128*x.y 30^3*x.a*x.z^3+67/192*x.y 30^2*x.y 28*x.z^2- 79/32*x.y 30^2*x.a^2*x.z^2
      +5/8*x.y 30^2*x.d*x.z^2+3/4*x.y 30*x.y 28*x.a*x.z- 2/3*x.y 30*x.y 26*x.z^2+43/6*x.y 30*x.a^3*x.z- 2*x.y 30*x.a*x.d*x.z+9*x.y 28*x.a^2
      - 2*x.y 28*x.d+x.y 24+3*x.a^4- 24*x.a^2*x.d+3*x.d^2 := by
  have e := h.y8
  rw [h.tag8,h.raw2,h.raw4,h.solutionT6,h.solutionV2,h.solutionV4,h.solutionV6] at e
  linear_combination -e

theorem solutionT9 (h : Source x Y T V W p) : T 3= -1507/6144*x.y 30^3*x.y 29*x.z^3- 11/256*x.y 30^3*x.b*x.z^3- 67/768*x.y 30^2*x.y 29*x.a*x.z^2+107/384*x.y 30^2*x.y 27*x.z^3
      - 107/32*x.y 30^2*x.a*x.b*x.z^2+35/64*x.y 30*x.y 29*x.y 28*x.z- 11/32*x.y 30*x.y 29*x.a^2*x.z+1/32*x.y 30*x.y 29*x.d*x.z
      +1/8*x.y 30*x.y 28*x.b*x.z+1/24*x.y 30*x.y 27*x.a*x.z^2- 1/3*x.y 30*x.y 25*x.z+39/4*x.y 30*x.a^2*x.b*x.z- 1/4*x.y 30*x.b*x.d*x.z
      +1/8*x.y 29*x.y 28*x.a- 1/3*x.y 29*x.y 26*x.z+7/12*x.y 29*x.a^3- 1/4*x.y 29*x.a*x.d- 1/3*x.y 28*x.y 27*x.z+11*x.y 28*x.a*x.b
      +1/2*x.y 27*x.a^2*x.z+1/2*x.y 23*x.z+30*x.a^3*x.b- 30*x.a*x.b*x.d := by
  have e := h.y9
  rw [h.tag9,h.raw2,h.raw3,h.raw4,h.solutionT5,h.solutionT6,h.solutionT7,h.solutionV2,h.solutionV3,h.solutionV4,h.solutionV5,h.solutionV6,h.solutionV7] at e
  linear_combination -e/2

theorem solutionT10 (h : Source x Y T V W p) : T 2=1/2*x.y 22*x.z+1641/32768*x.y 30^5*x.z^5- 5/4096*x.y 30^4*x.a*x.z^4- 413/1536*x.y 30^3*x.y 28*x.z^3+205/256*x.y 30^3*x.a^2*x.z^3
      - 1/512*x.y 30^3*x.d*x.z^3+17/64*x.y 30^2*x.y 28*x.a*x.z^2+39/128*x.y 30^2*x.y 26*x.z^3+27/32*x.y 30^2*x.a^3*x.z^2
      - 153/64*x.y 30^2*x.a*x.d*x.z^2+7/24*x.y 30*x.y 28^2*x.z- 21/8*x.y 30*x.y 28*x.a^2*x.z+5/8*x.y 30*x.y 26*x.a*x.z^2
      - 3/8*x.y 30*x.y 24*x.z- 51/8*x.y 30*x.a^4*x.z+69/8*x.y 30*x.a^2*x.d*x.z- x.y 28^2*x.a- 1/3*x.y 28*x.y 26*x.z- 23/3*x.y 28*x.a^3
      +8*x.y 28*x.a*x.d- 1/2*x.y 26*x.a^2*x.z- x.y 24*x.a- x.a^5+21*x.a^3*x.d- 12*x.a*x.d^2 := by
  have e := h.y10
  rw [h.tag10,h.raw2,h.raw4,h.solutionT6,h.solutionV2,h.solutionV4,h.solutionV6,h.solutionV8] at e
  linear_combination -e/2

theorem solutionT11 (h : Source x Y T V W p) : T 1=1/2*x.y 21+7213/32768*x.y 30^4*x.y 29*x.z^4- 29/4096*x.y 30^4*x.b*x.z^4- 857/3072*x.y 30^3*x.y 29*x.a*x.z^3
      - 721/3072*x.y 30^3*x.y 27*x.z^4+59/128*x.y 30^3*x.a*x.b*x.z^3- 189/256*x.y 30^2*x.y 29*x.y 28*x.z^2
      - 53/256*x.y 30^2*x.y 29*x.a^2*x.z^2- 1/512*x.y 30^2*x.y 29*x.d*x.z^2+9/32*x.y 30^2*x.y 28*x.b*x.z^2
      +119/384*x.y 30^2*x.y 27*x.a*x.z^3+101/384*x.y 30^2*x.y 25*x.z^2+21/32*x.y 30^2*x.a^2*x.b*x.z^2- 155/64*x.y 30^2*x.b*x.d*x.z^2
      +29/48*x.y 30*x.y 29*x.y 28*x.a*x.z+109/192*x.y 30*x.y 29*x.y 26*x.z^2- 61/48*x.y 30*x.y 29*x.a^3*x.z+1/32*x.y 30*x.y 29*x.a*x.d*x.z
      +13/24*x.y 30*x.y 28*x.y 27*x.z^2- 3/2*x.y 30*x.y 28*x.a*x.b*x.z+7/16*x.y 30*x.y 27*x.a^2*x.z^2+5/8*x.y 30*x.y 26*x.b*x.z^2
      - 3/8*x.y 30*x.y 25*x.a*x.z- 5/16*x.y 30*x.y 23*x.z^2- 9/2*x.y 30*x.a^3*x.b*x.z+27/4*x.y 30*x.a*x.b*x.d*x.z+7/24*x.y 29*x.y 28^2
      - 1/4*x.y 29*x.y 28*x.a^2- 3/8*x.y 29*x.y 26*x.a*x.z- 3/8*x.y 29*x.y 24+5/8*x.y 29*x.a^4+15/8*x.y 29*x.a^2*x.d- x.y 28^2*x.b
      - 1/3*x.y 28*x.y 27*x.a*x.z- 1/3*x.y 28*x.y 25- 6*x.y 28*x.a^2*x.b+8*x.y 28*x.b*x.d- 1/3*x.y 27*x.y 26*x.z^2+5/6*x.y 27*x.a^3*x.z
      - x.y 26*x.a*x.b*x.z- 1/2*x.y 25*x.a^2- x.y 24*x.b+1/2*x.y 23*x.a*x.z+43*x.a^4*x.b+21*x.a^2*x.b*x.d- 12*x.b*x.d^2 := by
  have e := h.y11
  rw [h.tag11,h.raw2,h.raw3,h.raw4,h.solutionT5,h.solutionT6,h.solutionT7,h.solutionT9,h.solutionV2,h.solutionV3,h.solutionV4,h.solutionV5,h.solutionV6,h.solutionV7,h.solutionV8] at e
  linear_combination -e/2

#print axioms solutionV2
#print axioms solutionW2
#print axioms solutionV3
#print axioms solutionW3
#print axioms solutionV4
#print axioms solutionW4
#print axioms solutionV5
#print axioms solutionT5
#print axioms solutionV6
#print axioms solutionT6
#print axioms solutionV7
#print axioms solutionT7
#print axioms solutionV8
#print axioms solutionT9
#print axioms solutionT10
#print axioms solutionT11
end Source
#print axioms Input
#print axioms Source

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
