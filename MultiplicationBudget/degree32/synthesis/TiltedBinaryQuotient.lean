import Mathlib.Tactic

namespace MF25.TiltedBinaryQuotient

variable {K : Type*} [CommRing K] [CharP K 2]

theorem reflected_difference (x a b c v t : K) :
    ((x+1)^6+(x+1)^5+a*(x+1)^4+b*(x+1)^3+c*(x+1)^2+v*(x+1)+t) -
    (x^6+x^5+a*x^4+b*x^3+c*x^2+v*x+t) =
    (b+1)*(x^2+x)+a+b+c+v := by
  have h : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination (3*x^5+10*x^4+15*x^3+b*x+b*x^2+2*a*x^3+
    3*a*x^2+2*a*x+12*x^2+5*x+c*x+1)*h

theorem complete_cubic (z A V T : K) :
    (z+A)*(z^3+A*z^2+V*z+T)=z^4+(A^2+V)*z^2+(A*V+T)*z+A*T := by
  have h : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination A*z^3*h

theorem descended_quartic (x s k : K) :
    let z := x^2+x
    z^2+(s+1)*z+k=x^4+s*x^2+(s+1)*x+k := by
  dsimp
  have h : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination (x^3+x^2)*h

end MF25.TiltedBinaryQuotient
#print axioms MF25.TiltedBinaryQuotient.reflected_difference
#print axioms MF25.TiltedBinaryQuotient.complete_cubic
#print axioms MF25.TiltedBinaryQuotient.descended_quartic
