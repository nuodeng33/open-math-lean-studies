import FirstPeakBaseCoeffs

/-! The seventh slot when t is largest, and the fifth slot when s is largest. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] {d : Division K} (h : Zone d)
include h

theorem column7 (r : K) :
    cut d.V 7 (column d 0 1 0 r)=2*r*d.V.coeff 6 := by
  have z : column d 0 1 0 r=C (2*r)*(X*d.V)-C 2*d.L+C d.P*X^3 := by
    simp only [column,slope,B,map_zero,zero_mul,zero_add,sub_zero,one_mul,mul_one,
      h.P11,map_mul,map_ofNat]
    ring
  rw [z]
  have v7 : d.V.coeff 7=0 := h.octic.prev (by decide)
  have l7 : d.L.coeff 7=0 := coeff_eq_zero_above h.degree (by decide)
  rw [cut,v7,mul_zero,sub_zero,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,coeff_X_mul,l7,coeff_X_pow,ite_eq_right (by decide),mul_zero,mul_zero,
    sub_zero,add_zero]

theorem bottom7 (r : K) :
    cut d.V 7 (bottom d 0 1 0 r)=
      r^2*d.V.coeff 5-2*r*d.F+d.P-(d.L.coeff 3+d.W.coeff 2*d.G+d.W.coeff 1*d.F) := by
  have z : bottom d 0 1 0 r=C (r^2)*(X^2*d.V)-(d.W*d.L+C (2*r)*(X*d.L))-
      (d.W+C r*X)*J d.V (pOf d.Y d.T) 1 0 r := by
    simp only [bottom,lower,quad,Q,B,E,map_zero,map_one,one_pow,zero_mul,zero_add,
      sub_zero,mul_one,one_mul,map_mul,map_pow,map_ofNat]
    ring
  rw [z]
  have v7 : d.V.coeff 7=0 := h.octic.prev (by decide)
  rw [cut,v7,mul_zero,sub_zero,coeff_sub,product_J h r,coeff_sub,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_left (by decide),coeff_add,product_L h,coeff_C_mul,coeff_X_mul]
  change r^2*d.V.coeff 5-(d.L.coeff 3+d.W.coeff 2*d.G+d.W.coeff 1*d.F+
    2*r*d.L.coeff 6)- -d.P=_
  rw [h.L6]
  ring

theorem abrupt (hv : d.V.coeff 5=0) (ha : d.V.coeff 3=0) (hl : d.W.coeff 1=0) (s : K) :
    cut d.V 5 (bottom d 0 0 s 0)= -s^2*d.G ∧
    cut d.V 5 (column d 0 0 s 0)=0 := by
  have b : bottom d 0 0 s 0=C (s^2)*(X^4*d.V)-C (s^2)*d.T+C (s*s*d.P)*X^3 := by
    simp [bottom,lower,quad,J,Q,E,B,h.P11]
    ring
  have c : column d 0 0 s 0=C (2*s)*(X^2*d.V) := by
    simp [column,slope,B]
    rw [C_ofNat]
    ring
  rw [b,c]
  have e := fifth_link h hv ha hl
  constructor
  · rw [cut,hv,mul_zero,sub_zero,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,
      coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide),coeff_X_pow,
      ite_eq_right (by decide),e]
    change s^2*d.V.coeff 1-s^2*(d.V.coeff 1+d.G)+s*s*d.P*0=_
    ring
  rw [cut,hv,mul_zero,sub_zero,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide)]
  change 2*s*d.V.coeff 3=0
  rw [ha,mul_zero]

#print axioms column7
#print axioms bottom7
#print axioms abrupt
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
