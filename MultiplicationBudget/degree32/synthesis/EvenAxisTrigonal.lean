import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

namespace MF25.EvenAxisTrigonal
open Polynomial

/-- Clearing the mixed term gives the hyperbola without changing the
zero equation where its coefficient is a unit. Works with nilpotents. -/
theorem split_equation {R : Type*} [CommRing R] (A B C D k z : R) (hA : IsUnit A) :
    A*k*z+B*k+C*z+D=0 ↔ (A*k+C)*(A*z+B)=B*C-A*D := by
  constructor
  · intro h
    linear_combination A*h
  · intro h
    have eq : A*(A*k*z+B*k+C*z+D)=0 := by linear_combination h
    exact hA.mul_right_inj.mp (by simpa using eq : A*_=A*0)

/-- The cubic algebra is free even over a nonreduced base ring. -/
noncomputable def cubicBasis {R : Type*} [CommRing R] (f : R[X]) (hf : f.Monic)
    (hdeg : f.natDegree=3) : Module.Basis (Fin 3) R (AdjoinRoot f) :=
  (AdjoinRoot.powerBasisAux' hf).reindex (finCongr hdeg)

/-- The two native 13th degree minors cannot vanish together after the
indicated specialization, over any extension of the prime field. -/
theorem double_pivot_minors {K : Type*} [Field K] [CharP K 13] (x : K)
    (p : 5+5*x+5*x^3+11*x^4+8*x^5+5*x^6+2*x^7+3*x^8+2*x^9+9*x^10+
      x^11+8*x^12+12*x^13=0)
    (q : 10*x+11*x^2+7*x^3+7*x^4+7*x^5+9*x^6+2*x^7+x^8+3*x^9+7*x^10+
      11*x^11+x^12+8*x^13=0) : False := by
  have ch : (13 : K)=0 := CharP.cast_eq_zero K 13
  have h : (1 : K)=0 := by
    linear_combination
      (8+10*x+7*x^2+3*x^3+2*x^4+3*x^5+3*x^6+12*x^7+5*x^8+7*x^9+6*x^10+5*x^11+3*x^12)*p +
      (4+4*x+2*x^2+11*x^3+3*x^4+9*x^5+9*x^6+7*x^7+3*x^8+4*x^9+9*x^10+12*x^11+2*x^12)*q -
      (3+10*x+13*x^2+14*x^3+27*x^4+35*x^5+40*x^6+45*x^7+45*x^8+44*x^9+50*x^10+
       63*x^11+70*x^12+73*x^13+66*x^14+54*x^15+54*x^16+45*x^17+32*x^18+32*x^19+
       36*x^20+30*x^21+27*x^22+17*x^23+14*x^24+4*x^25)*ch
  exact one_ne_zero h

#print axioms split_equation
#print axioms cubicBasis
#print axioms double_pivot_minors
end MF25.EvenAxisTrigonal
