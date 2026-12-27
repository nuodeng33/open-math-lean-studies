import SecondPoleLinkPeakExtraSolve

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K : Type} [Field K]

variable [CharZero K] {x : Input K} {Y T V W : ℕ→K} {p : K}
namespace Source

def reduced (x : Input K) :=
  - 5/8*x.y 22*x.y 29*x.z+x.y 22*x.b*x.z- 5/8*x.y 21*x.y 30*x.z+x.y 21*x.a+x.y 19*x.z- 87731/196608*x.y 30^5*x.y 29*x.z^5
      +399/8192*x.y 30^5*x.b*x.z^5+11081/24576*x.y 30^4*x.y 29*x.a*x.z^4+2965/6144*x.y 30^4*x.y 27*x.z^5
      - 1145/1024*x.y 30^4*x.a*x.b*x.z^4+4053/2048*x.y 30^3*x.y 29*x.y 28*x.z^3+175/512*x.y 30^3*x.y 29*x.a^2*x.z^3
      - 203/512*x.y 30^3*x.y 29*x.d*x.z^3- 49/256*x.y 30^3*x.y 28*x.b*x.z^3- 23/48*x.y 30^3*x.y 27*x.a*x.z^4
      - 835/1536*x.y 30^3*x.y 25*x.z^3+615/64*x.y 30^3*x.a^2*x.b*x.z^3- 35/64*x.y 30^3*x.b*x.d*x.z^3
      - 833/768*x.y 30^2*x.y 29*x.y 28*x.a*x.z^2- 759/512*x.y 30^2*x.y 29*x.y 26*x.z^3+221/192*x.y 30^2*x.y 29*x.a^3*x.z^2
      - 133/64*x.y 30^2*x.y 29*x.a*x.d*x.z^2- 105/64*x.y 30^2*x.y 28*x.y 27*x.z^3+271/32*x.y 30^2*x.y 28*x.a*x.b*x.z^2
      - 5/16*x.y 30^2*x.y 27*x.a^2*x.z^3+27/64*x.y 30^2*x.y 27*x.d*x.z^3+27/64*x.y 30^2*x.y 26*x.b*x.z^3
      +39/64*x.y 30^2*x.y 25*x.a*x.z^2+5/8*x.y 30^2*x.y 23*x.z^3+75/8*x.y 30^2*x.a^3*x.b*x.z^2- 225/8*x.y 30^2*x.a*x.b*x.d*x.z^2
      - 7/4*x.y 30*x.y 29*x.y 28^2*x.z+7/32*x.y 30*x.y 29*x.y 28*x.a^2*x.z+21/32*x.y 30*x.y 29*x.y 28*x.d*x.z
      +137/96*x.y 30*x.y 29*x.y 26*x.a*x.z^2+101/96*x.y 30*x.y 29*x.y 24*x.z- 103/48*x.y 30*x.y 29*x.a^4*x.z
      - 21/8*x.y 30*x.y 29*x.a^2*x.d*x.z+7/8*x.y 30*x.y 29*x.d^2*x.z+7/12*x.y 30*x.y 28*x.y 27*x.a*x.z^2+4/3*x.y 30*x.y 28*x.y 25*x.z
      - 123/4*x.y 30*x.y 28*x.a^2*x.b*x.z+7/4*x.y 30*x.y 28*x.b*x.d*x.z+13/12*x.y 30*x.y 27*x.y 26*x.z^3- 2/3*x.y 30*x.y 27*x.a^3*x.z^2
      +9/4*x.y 30*x.y 27*x.a*x.d*x.z^2+9/4*x.y 30*x.y 26*x.a*x.b*x.z^2+5/8*x.y 30*x.y 25*x.a^2*x.z- 3/4*x.y 30*x.y 25*x.d*x.z
      - 3/4*x.y 30*x.y 24*x.b*x.z- x.y 30*x.y 23*x.a*x.z^2- 125/2*x.y 30*x.a^4*x.b*x.z+75*x.y 30*x.a^2*x.b*x.d*x.z+4/3*x.y 29*x.y 28*x.y 26*x.z
      - 19/12*x.y 29*x.y 28*x.a^3+7/4*x.y 29*x.y 28*x.a*x.d+1/8*x.y 29*x.y 26*x.a^2*x.z- 3/4*x.y 29*x.y 26*x.d*x.z- 3/4*x.y 29*x.y 24*x.a
      - 1/2*x.y 29*x.a^5+5*x.y 29*x.a^3*x.d+2/3*x.y 28^2*x.y 27*x.z- 16*x.y 28^2*x.a*x.b- x.y 28*x.y 27*x.a^2*x.z- x.y 28*x.y 23*x.z
      - 70*x.y 28*x.a^3*x.b+90*x.y 28*x.a*x.b*x.d- 2/3*x.y 27*x.y 26*x.a*x.z^2- 2/3*x.y 27*x.y 24*x.z+2/3*x.y 27*x.a^4*x.z
      +3*x.y 27*x.a^2*x.d*x.z- x.y 27*x.d^2*x.z- 2/3*x.y 26*x.y 25*x.z+3*x.y 26*x.a^2*x.b*x.z- 2*x.y 26*x.b*x.d*x.z- 1/3*x.y 25*x.a^3
      - 2*x.y 25*x.a*x.d- 2*x.y 24*x.a*x.b+x.y 23*x.d*x.z+12*x.a^5*x.b+200*x.a^3*x.b*x.d- 120*x.a*x.b*x.d^2

theorem solutionh (h : Source x Y T V W p) : p=reduced x := by
  unfold reduced
  have e := h.y13
  rw [h.tag13,h.solutionT10,h.solutionT11,h.raw2,h.raw3,h.raw4,h.solutionT5,h.solutionT6,h.solutionT7,h.solutionT9,h.solutionV2,h.solutionV3,h.solutionV4,h.solutionV5,h.solutionV6,h.solutionV7,h.solutionV8] at e
  linear_combination -e

#print axioms reduced
#print axioms solutionh
end Source

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
