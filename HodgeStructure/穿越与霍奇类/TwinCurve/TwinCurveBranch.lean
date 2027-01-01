import TwinCurveCube

namespace TwinCurve

variable {R : Type*} [Ring R]

structure Good (X H : R) : Prop where
  comm : Commute X H
  sq : H^2 = X^3+X

theorem inverse_comm {X H I : R} (h : Good X H) (hi : X*I=1) (hl : I*X=1) :
    Commute I H := by
  calc
    I*H = I*(H*(X*I)) := by rw [hi,mul_one]
    _ = I*(X*H)*I := by rw [← mul_assoc H,← h.comm.eq,mul_assoc I]
    _ = H*I := by rw [← mul_assoc I,hl,one_mul]

theorem inv_cube {X I : R} (h : X*I=1) : (X^3+X)*I^4 = I^3+I := by
  have h1 : X*I^4 = I^3 := by rw [show I^4 = I*I^3 by noncomm_ring,← mul_assoc,h,one_mul]
  have h2 : X*I^3 = I^2 := by rw [show I^3 = I*I^2 by noncomm_ring,← mul_assoc,h,one_mul]
  have h3 : X*I^2 = I := by rw [pow_two,← mul_assoc,h,one_mul]
  rw [add_mul,show X^3=X*(X*X) by noncomm_ring,mul_assoc,mul_assoc,h1,h2,h3,add_comm]

end TwinCurve
