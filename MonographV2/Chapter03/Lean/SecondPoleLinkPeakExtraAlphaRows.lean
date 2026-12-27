import FirstPeakOcticSmallEnd

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 60000
namespace Rows

variable {K : Type} [Field K]

def d4 (a b f g s r t c P Q : K) :=
  -2/3*Q*b+1/3*Q*g-160*a*b+40/3*a*g+40/3*b*f-2/3*f*g+2*r*s+2*Q*b*c+2*Q*b*t-2/3*f*g*t-120*P*b^3+20*P*b^2*g-1/27*P*g^3+40*P*b^3*c+40*P*b^3*t

def d5 (a b f g s r t c P Q : K) :=
  -2/3*Q-32*a+7/3*f+4*s+Q*t+40*a*t+2*c*s-2*f*t-120*P*b^2+40/3*P*b*g-1/3*P*g^2+P*r^2-f*t^2+60*P*b^2*t-1/3*P*g^2*t

def d6 (b g r t c : K) :=
  -32*b+7/3*g+4*r+40*b*t+2*c*r-2*g*t-g*t^2

def d7 (a b f g s r t c P Q : K) :=
  -8*Q*b+4/9*Q*g+Q*r-256*a*b+14*a*g+32*a*r+14*b*f+32*b*s-8/9*f*g-2*f*r-2*g*s-4*r*s-2*Q*b*c-6*Q*b*t+2/3*Q*g*t-160*a*b*t-4*a*c*r+28*a*g*t-4*b*c*s+28*b*f*t-2/3*c*f*g-4*f*g*t-2*f*r*t-2*g*s*t-320*P*b^3+60*P*b^2*r+14/3*P*b*g^2-2*P*b*r^2-2/9*P*g^3-1/3*P*g^2*r-2*Q*b*t^2-6*a*g*t^2-6*b*f*t^2-40*P*b^3*c-200*P*b^3*t+40*P*b^2*g*t-2*P*b*g^2*t-40*P*b^3*t^2

def d8 (a b f g s r t c P Q : K) :=
  1/3*Q+12*a-2/3*f-s+Q*c+4/3*Q*t+40*a*c+56*a*t-2*c*f-4*c*s-8/3*f*t-6*s*t-108*P*b^2+14*P*b*g+32*P*b*r-4/9*P*g^2-2*P*g*r-2*P*r^2+Q*t^2+36*a*t^2-2*c*f*t-6*f*t^2-3*s*t^2+60*P*b^2*c-4*P*b*c*r+28*P*b*g*t-1/3*P*c*g^2-2*P*g^2*t-2*P*g*r*t-8*a*t^3+60*P*b^2*t^2-6*P*b*g*t^2

def d9 (b g r t c : K) :=
  12*b-2/3*g-r+40*b*c+56*b*t-2*c*g-4*c*r-8/3*g*t-6*r*t+36*b*t^2-2*c*g*t-6*g*t^2-3*r*t^2-8*b*t^3

def d10 (a b f g s r t c P Q : K) :=
  5*Q*b-1/3*Q*g-1/3*Q*r+552*a*b-42*a*g-59*a*r-42*b*f-59*b*s+10/3*f*g+14/3*f*r+14/3*g*s+6*r*s-3*Q*b*c-14*Q*b*t+2/3*Q*c*g+2/3*Q*c*r+2*Q*g*t+2*Q*r*t-400*a*b*c-1584*a*b*t+34*a*c*g+20*a*c*r+112*a*g*t+102*a*r*t+34*b*c*f+20*b*c*s+112*b*f*t+102*b*s*t-2*c*f*g-4/3*c*f*r-4/3*c*g*s-6*f*g*t-6*f*r*t-6*g*s*t-4*r*s*t+1740*P*b^3-319*P*b^2*g-280*P*b^2*r+56/3*P*b*g^2+34*P*b*g*r+10*P*b*r^2-1/3*P*g^3-P*g^2*r-2/3*P*g*r^2-2*Q*b*c*t-3*Q*b*t^2+216*a*b*t^2-6*a*c*g*t-18*a*g*t^2-9*a*r*t^2-6*b*c*f*t-18*b*f*t^2-9*b*s*t^2-260*P*b^3*c-1680*P*b^3*t+40*P*b^2*c*g+10*P*b^2*c*r+222*P*b^2*g*t+120*P*b^2*r*t-P*b*c*g^2-6*P*b*g^2*t-6*P*b*g*r*t-48*a*b*t^3-40*P*b^3*c*t+60*P*b^3*t^2-9*P*b^2*g*t^2

end Rows
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
variable {K : Type} [Field K]

/-- These rows have already used n = -120ab and the actual leading
entry -6(20b³P+bQ). The t and c coefficients retain both degrees
in the paired displacement. -/
structure Low (a b f g s r t c P Q : K) : Prop where
  h4 : Rows.d4 a b f g s r t c P Q=0
  h5 : Rows.d5 a b f g s r t c P Q=0
  h6 : Rows.d6 b g r t c=0
  h7 : Rows.d7 a b f g s r t c P Q=0
  h8 : Rows.d8 a b f g s r t c P Q=0
  h9 : Rows.d9 b g r t c=0
  h10 : Rows.d10 a b f g s r t c P Q=0

theorem Low.isolated {a f s r t c P Q : K} (h : Low a 0 f 0 s r t c P Q)
    (n : (3*t+3)^2≠30) (hr : r≠0) : False := by
  have u := h.h6
  have v := h.h9
  unfold Rows.d6 at u
  unfold Rows.d9 at v
  have e : ((3*t+3)^2-30)*r=0 := by linear_combination -3*v-6*u
  exact mul_ne_zero (sub_ne_zero.mpr n) hr e

#print axioms Low.isolated
#print axioms Rows.d4
#print axioms Rows.d5
#print axioms Rows.d6
#print axioms Rows.d7
#print axioms Rows.d8
#print axioms Rows.d9
#print axioms Rows.d10
#print axioms Low
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
