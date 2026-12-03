import Mathlib.Tactic

namespace MF25.TrigonalMixedBound
/-- At a bilinear base direction the resultant derivative is its ordinary
Jacobian with respect to the base coordinate and the affine fibre. -/
theorem bilinear_jacobian {R : Type*} [CommRing R]
    (u v p q du dv dp dq j : R)
    (hd : u*j+v=0) (hn : p*j+q=0) :
    du*q+u*dq-dp*v-p*dv = u*(dp*j+dq)-p*(du*j+dv) := by
  linear_combination du*hn - dp*hd

theorem mixed_coefficient :
    (79864:ℤ)-(47966+18992+18752+18654)+
      (8892+8476+1828+9242+2004+2018)-(354+566+536+0)=24*271 := by decide

#print axioms bilinear_jacobian
#print axioms mixed_coefficient
end MF25.TrigonalMixedBound
