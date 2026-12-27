import FirstPeakOcticMatrix

/-! When both auxiliary columns vanish, separate the direction parallel to (b,1,r). An independent direction forces rank one in both of the two low rows. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Rank
variable {x t c u a f s b r h : K}

structure Defect (x t c : K) : Prop where
  d01 : (-32+40*t)*(-2/3-8*t/3-6*t^2-2*c-2*t*c)-
    (12+56*t+36*t^2-8*t^3+40*c)*(7/3-2*t-t^2)=0
  d02 : (-32+40*t)*(-1-6*t-3*t^2-4*c)-
    (12+56*t+36*t^2-8*t^3+40*c)*(4+2*c)=0
  d12 : (7/3-2*t-t^2)*(-1-6*t-3*t^2-4*c)-
    (-2/3-8*t/3-6*t^2-2*c-2*t*c)*(4+2*c)=0
  e02 : (-40-60*x-40*x^2-8*x^3)*(4+2*c)+x*(-32+40*t)=0
  f02 : (-40-60*x-40*x^2-8*x^3)*(-1-6*t-3*t^2-4*c)+
    x*(12+56*t+36*t^2-8*t^3+40*c)=0

def System (x t c a f s b r h : K) : Prop :=
  Matrix x t c 1 (40*b-2+60*b*x-5*x+40*b*x^2-5*x^2/3+8*b*x^3+x*r)
    (a+b*f) f (s+f*r) b 1 r (h-120*(a+b*f)*b) 0 0

theorem parallel_rows (m : System x t c a f s b r h) :
    (-40-60*x-40*x^2-8*x^3)*a-x*s=0 ∧
    (-32+40*t)*a+(4+2*c)*s=0 ∧
    (12+56*t+36*t^2-8*t^3+40*c)*a+(-1-6*t-3*t^2-4*c)*s=0 := by
  unfold System at m
  refine ⟨?_,?_,?_⟩
  · linear_combination m.row1-f*m.row2
  · linear_combination m.row5-f*m.row6
  linear_combination m.row8-f*m.row9

theorem defect (m : System x t c a f s b r h) (ha : a≠0) : Defect x t c := by
  obtain ⟨w,p,q⟩ := parallel_rows m
  unfold System at m
  have minor : (-32+40*t)*(-1-6*t-3*t^2-4*c)-
      (12+56*t+36*t^2-8*t^3+40*c)*(4+2*c)=0 := by
    apply mul_left_cancel₀ ha
    linear_combination (-1-6*t-3*t^2-4*c)*p-(4+2*c)*q
  refine ⟨?_,minor,?_,?_,?_⟩
  · linear_combination (-32+40*t)*m.row9-(12+56*t+36*t^2-8*t^3+40*c)*m.row6-r*minor
  · linear_combination (-1-6*t-3*t^2-4*c)*m.row6-(4+2*c)*m.row9-b*minor
  · apply mul_left_cancel₀ ha
    linear_combination (4+2*c)*w+x*p
  apply mul_left_cancel₀ ha
  linear_combination (-1-6*t-3*t^2-4*c)*w+x*q

theorem restore (m : Matrix x t c 1 u a f s b 1 r h 0 0) :
    System x t c (a-b*f) f (s-f*r) b r (h+120*a*b) := by
  have z : 40*b-2+60*b*x-5*x+40*b*x^2-5*x^2/3+8*b*x^3+x*r=u := by
    linear_combination -m.row2
  unfold System
  rw [z,sub_add_cancel,sub_add_cancel,add_sub_cancel_right]
  exact m

#print axioms parallel_rows
#print axioms defect
#print axioms restore
end Rank
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
