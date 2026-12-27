import FirstPoleTiedCentralLast

/-! The three slopes and the next three equations specialize directly at the vanishing coordinates. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K : Type} [CommRing K]

theorem short0 (z : State K) (h : trim.valid (vec z.H z.S z.w)) :
    z.ev outA0=z.ev J8 := by
  have m : trim.result J8=outA0 := by decide +kernel
  exact (Fix.prove h m).symm

theorem short1 (z : State K) (h : trim.valid (vec z.H z.S z.w)) :
    z.ev outA1=z.ev J9 := by
  have m : trim.result J9=outA1 := by decide +kernel
  exact (Fix.prove h m).symm

theorem short2 (z : State K) (h : trim.valid (vec z.H z.S z.w)) :
    z.ev outA2=z.ev J10 := by
  have m : trim.result J10=outA2 := by decide +kernel
  exact (Fix.prove h m).symm

theorem short3 (z : State K) (h : trim.valid (vec z.H z.S z.w)) :
    z.ev outA3=z.ev I0 := by
  have m : trim.result I0=outA3 := by decide +kernel
  exact (Fix.prove h m).symm

theorem short4 (z : State K) (h : trim.valid (vec z.H z.S z.w)) :
    z.ev outA4=z.ev I4 := by
  have m : trim.result I4=outA4 := by decide +kernel
  exact (Fix.prove h m).symm

theorem short5 (z : State K) (h : trim.valid (vec z.H z.S z.w)) :
    z.ev outA5=z.ev I7 := by
  have m : trim.result I7=outA5 := by decide +kernel
  exact (Fix.prove h m).symm

theorem eval_x4 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(1,-3240)]=(-3240)*w 0 := by
  change ((-3240:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_x4

theorem eval_x5 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(4097,-9720),(73786976294838206464,-1620),(4722366482869645213698,9720),(4722366482869645213699,-1620)]=(-9720)*w 0*w 2 + (-1620)*R + 9720*w 0^2*S + (-1620)*w 0^3*S := by
  change ((-9720:ℤ):K)*(w 0^1*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-1620:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^1*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((9720:ℤ):K)*(w 0^2*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^1*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-1620:ℤ):K)*(w 0^3*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^1*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)))=_
  push_cast
  ring
#print axioms eval_x5

theorem extra4 (z : State K) : z.ev outB4= -3240*z.w 0 := eval_x4 z.H z.S z.w

theorem extra5_full (z : State K) : z.ev outB5= -1620*z.N+1620*z.w 0*z.w 5 := by
  unfold State.ev outB5 State.N State.L
  rw [eval_x5]
  ring

theorem extra5 (z : State K) (hx : z.w 5=0) : z.ev outB5= -1620*z.N := by
  rw [extra5_full z,hx,mul_zero,add_zero]

#print axioms extra5_full
#print axioms short0
#print axioms short1
#print axioms short2
#print axioms short3
#print axioms short4
#print axioms short5
#print axioms extra4
#print axioms extra5
end
end MultiplicationBudget.BReflection.Balanced.Compensated
