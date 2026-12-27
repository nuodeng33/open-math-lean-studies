import SecondOriginalTerminalLabels
import Mathlib.Tactic.LinearCombination

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist.Terminal
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {E : Type} [Field E] [CharZero E]

/-- Seven residual label slots and the two monic recurrence windows. -/
theorem pure_polynomial (m i j y q k z d v u I G P a x t s l : E)
    (hm : -2*d+m-v=0)
    (hi : -d*d-2*d*v+i-u=0)
    (hj : -d*d*v-2*d*u-P+j=0)
    (hd : -I+d-v=0)
    (hx : -2*a-x+y=0)
    (hg : -G+a-x=0)
    (hq : -2*a*d-2*a*v-2*d*x+q-2*s-t=0)
    (hs : -G*v-I*x+s-t=0)
    (hk : -2*a*d*v-d*d*x-2*a*u-2*d*s-2*d*t-2*s*v+k-2*l=0)
    (hz : -2*a*d*u-d*d*t-2*d*s*v-P*a-P*x-2*d*l-2*l*v-2*s*u+z=0)
    (ha : 8*a-3*y=0)
    : -7*y*m^3/12+4*y*m*i/3-5*y*j/8+2*m^2*q/3-m*k-2*q*i/3+
        2*(k/2-3*y*i/8)*d-(q-7*y*m/8)*d^2+z=0 := by
  linear_combination
    ((24)/24)*hz +
    ((-24*d-24*v)/24)*hk +
    ((24*d*d+32*d*v+16*v*v-16*u)/24)*hq +
    ((16*d*v-16*v*v+16*u)/24)*hs +
    ((-16*d*v*x+16*v*v*x-16*u*x)/24)*hd +
    ((-16*d*v*v+16*v*v*v-16*u*v)/24)*hg +
    ((-24*d*d*d-56*d*d*v+16*d*v*v-32*v*v*v+16*d*u+32*u*v-24*P)/24)*hx +
    ((24*a-24*y)/24)*hj +
    ((-48*a*d+64*d*y+32*v*y-16*q)/24)*hi +
    ((504*a*d*d-288*a*d*m-192*a*d*v+48*a*m*m+48*a*m*v+48*a*v*v-224*d*d*y+80*d*m*y+16*d*v*y-32*m*m*y-32*m*v*y-32*v*v*y+32*d*q+32*i*y+16*m*q+16*q*v-24*k)/24)*hm +
    ((120*d*d*d-135*d*d*m+48*d*m*m-6*m*m*m+6*d*i-3*j)/24)*ha

#print axioms pure_polynomial

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
