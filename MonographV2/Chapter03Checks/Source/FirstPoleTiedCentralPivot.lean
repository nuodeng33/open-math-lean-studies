import FirstPoleTiedCentralActual

/-! When all displacement coefficients vanish, three specialized rows decide the remaining cases. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K : Type} [CommRing K]

theorem eval_pinI0 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(0,972),(4096,16200),(8192,-9720),(73786976294838206464,14580),(73786976294838210560,-3240)]=972 + 16200*w 2 + (-9720)*w 2^2 + 14580*R + (-3240)*w 2*R := by
  change ((972:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((16200:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-9720:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((14580:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^1*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-3240:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^1*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))))=_
  push_cast
  ring
#print axioms eval_pinI0

theorem readI0 (z : State K) (h : Fix.valid ⟨[3,4,5,9,10],[0,12]⟩ (vec z.H z.S z.w)) :
    z.ev I0=972 + 16200*z.w 2 + (-9720)*z.w 2^2 + 14580*z.H + (-3240)*z.w 2*z.H := by
  have p : Fix.result ⟨[3,4,5,9,10],[0,12]⟩ I0=[(0,972),(4096,16200),(8192,-9720),(73786976294838206464,14580),(73786976294838210560,-3240)] := by decide +kernel
  rw [State.ev,Fix.prove h p,eval_pinI0]
#print axioms readI0

theorem eval_pinJ8 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(0,270),(4096,-972),(8192,-8100),(12288,3240),(73786976294838206464,13770),(73786976294838210560,-43740),(73786976294838214656,4860),(147573952589676412928,-8910)]=270 + (-972)*w 2 + (-8100)*w 2^2 + 3240*w 2^3 + 13770*R + (-43740)*w 2*R + 4860*w 2^2*R + (-8910)*R^2 := by
  change ((270:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-972:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-8100:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((3240:ℤ):K)*(w 0^0*(w 1^0*(w 2^3*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((13770:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^1*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-43740:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^1*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((4860:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^1*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-8910:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^2*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)))))))=_
  push_cast
  ring
#print axioms eval_pinJ8

theorem readJ8 (z : State K) (h : Fix.valid ⟨[3,4,5,9,10],[0,12]⟩ (vec z.H z.S z.w)) :
    z.ev J8=270 + (-972)*z.w 2 + (-8100)*z.w 2^2 + 3240*z.w 2^3 + 13770*z.H + (-43740)*z.w 2*z.H + 4860*z.w 2^2*z.H + (-8910)*z.H^2 := by
  have p : Fix.result ⟨[3,4,5,9,10],[0,12]⟩ J8=[(0,270),(4096,-972),(8192,-8100),(12288,3240),(73786976294838206464,13770),(73786976294838210560,-43740),(73786976294838214656,4860),(147573952589676412928,-8910)] := by decide +kernel
  rw [State.ev,Fix.prove h p,eval_pinJ8]
#print axioms readJ8

theorem eval_pinJ9 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(0,3240)]=3240 := by
  change ((3240:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_pinJ9

theorem readJ9 (z : State K) (h : Fix.valid ⟨[4,5,9,10,12],[2,11]⟩ (vec z.H z.S z.w)) :
    z.ev J9=3240 := by
  have p : Fix.result ⟨[4,5,9,10,12],[2,11]⟩ J9=[(0,3240)] := by decide +kernel
  rw [State.ev,Fix.prove h p,eval_pinJ9]
#print axioms readJ9

theorem State.N_eq (z : State K) : z.N=
    6*z.w 0*z.w 2+z.w 0*z.w 5+z.H-6*z.w 0^2*z.S+z.w 0^3*z.S := by
  unfold State.N State.L
  ring
#print axioms State.N_eq
end
end MultiplicationBudget.BReflection.Balanced.Compensated
