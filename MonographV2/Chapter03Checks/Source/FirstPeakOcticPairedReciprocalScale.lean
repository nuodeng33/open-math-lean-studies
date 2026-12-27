import FirstPeakOcticPairedReciprocal
import FirstPeakOcticPairedReciprocalForm

/-! The reciprocal polynomials are bihomogeneous after the two companion amplitudes are inserted. The signal J has mixed weight, without any division by H. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

variable {A B : K}
def factor (A B : K) (i : Fin 11) :=
  if i=1 ∨ i=5 ∨ i=8 then A else if i=2 ∨ i=6 ∨ i=9 then B else A*B

theorem scale_flux (q : Point K) (P L z J k v : K)
    (pa : B^2*P=A*q.P) (la : A^2*L=B*q.L) (i : Fin 11) :
    flux (expand q A B P L) z (A*B*J) k v i=factor A B i*flux q z J k v i := by
  fin_cases i
  · rw [flux,flux]
    exact (mul_zero _).symm
  · change f1 (expand q A B P L) z k v=A*f1 q z k v
    simp only [f1,expand]
    linear_combination ((-1080*q.b^2*v*z-3240*q.b^2*v*z^2-3240*q.b^2*v*z^3+18*q.g^2*v*z^3))*pa
  · change f2 (expand q A B P L) z k v=B*f2 q z k v
    simp only [f2,expand]
    linear_combination ((-1080*q.a^2*v*z-3240*q.a^2*v*z^2-3240*q.a^2*v*z^3+18*q.f^2*v*z^3))*la
  · change f3 (expand q A B P L) z (A*B*J) k v=A*B*f3 q z J k v
    simp only [f3,expand]
    linear_combination (B*(-1080*q.b^3*k+5400*q.b^3*v*z+16200*q.b^3*v*z^2-1080*q.b^2*q.g*v*z^2
    +20520*q.b^3*v*z^3-2160*q.b^2*q.g*v*z^3+54*q.b*q.g^2*v*z^3))*pa +
      (A*(-1080*q.a^3*k+5400*q.a^3*v*z+16200*q.a^3*v*z^2-1080*q.a^2*q.f*v*z^2
    +20520*q.a^3*v*z^3-2160*q.a^2*q.f*v*z^3+54*q.a*q.f^2*v*z^3))*la
  · change f4 (expand q A B P L) z (A*B*J)=A*B*f4 q z J
    simp only [f4,expand]
    linear_combination (B*(-10800*q.b^3+1080*q.b^2*q.g-2*q.g^3+2160*q.b^3*q.t))*pa +
      (A*(-10800*q.a^3+1080*q.a^2*q.f-2*q.f^3+2160*q.a^3*q.t))*la
  · change f5 (expand q A B P L) =A*f5 q 
    simp only [f5,expand]
    linear_combination ((-6480*q.b^2+720*q.b*q.g-18*q.g^2+54*q.r^2
    +3240*q.b^2*q.t-18*q.g^2*q.t))*pa
  · change f6 (expand q A B P L) =B*f6 q 
    simp only [f6,expand]
    linear_combination ((-6480*q.a^2+720*q.a*q.f-18*q.f^2+54*q.s^2
    +3240*q.a^2*q.t-18*q.f^2*q.t))*la
  · change f7 (expand q A B P L) z (A*B*J)=A*B*f7 q z J
    simp only [f7,expand]
    linear_combination (B*(-16200*q.b^3+3240*q.b^2*q.r+252*q.b*q.g^2-108*q.b*q.r^2
    -12*q.g^3-18*q.g^2*q.r+2160*q.b^3*q.c-4320*q.b^3*q.t
    +2160*q.b^2*q.g*q.t-108*q.b*q.g^2*q.t+1080*q.b^3*q.t^2))*pa +
      (A*(-16200*q.a^3+3240*q.a^2*q.s+252*q.a*q.f^2-108*q.a*q.s^2
    -12*q.f^3-18*q.f^2*q.s+2160*q.a^3*q.c-4320*q.a^3*q.t
    +2160*q.a^2*q.f*q.t-108*q.a*q.f^2*q.t+1080*q.a^3*q.t^2))*la
  · change f8 (expand q A B P L) =A*f8 q 
    simp only [f8,expand]
    linear_combination ((-5832*q.b^2+756*q.b*q.g+1728*q.b*q.r-24*q.g^2
    -108*q.g*q.r-108*q.r^2+3240*q.b^2*q.c-216*q.b*q.c*q.r
    +1512*q.b*q.g*q.t-18*q.c*q.g^2-108*q.g^2*q.t-108*q.g*q.r*q.t
    +3240*q.b^2*q.t^2-324*q.b*q.g*q.t^2))*pa
  · change f9 (expand q A B P L) =B*f9 q 
    simp only [f9,expand]
    linear_combination ((-5832*q.a^2+756*q.a*q.f+1728*q.a*q.s-24*q.f^2
    -108*q.f*q.s-108*q.s^2+3240*q.a^2*q.c-216*q.a*q.c*q.s
    +1512*q.a*q.f*q.t-18*q.c*q.f^2-108*q.f^2*q.t-108*q.f*q.s*q.t
    +3240*q.a^2*q.t^2-324*q.a*q.f*q.t^2))*la
  · change f10 (expand q A B P L) z (A*B*J)=A*B*f10 q z J
    simp only [f10,expand]
    linear_combination (B*(92880*q.b^3-17226*q.b^2*q.g-15120*q.b^2*q.r+1008*q.b*q.g^2
    +1836*q.b*q.g*q.r+540*q.b*q.r^2-18*q.g^3-54*q.g^2*q.r
    -36*q.g*q.r^2-20520*q.b^3*q.c-105840*q.b^3*q.t+2160*q.b^2*q.c*q.g
    +540*q.b^2*q.c*q.r+11988*q.b^2*q.g*q.t+6480*q.b^2*q.r*q.t-54*q.b*q.c*q.g^2
    -324*q.b*q.g^2*q.t-324*q.b*q.g*q.r*q.t+2160*q.b^3*q.c*q.t+12960*q.b^3*q.t^2
    -486*q.b^2*q.g*q.t^2))*pa +
      (A*(92880*q.a^3-17226*q.a^2*q.f-15120*q.a^2*q.s+1008*q.a*q.f^2
    +1836*q.a*q.f*q.s+540*q.a*q.s^2-18*q.f^3-54*q.f^2*q.s
    -36*q.f*q.s^2-20520*q.a^3*q.c-105840*q.a^3*q.t+2160*q.a^2*q.c*q.f
    +540*q.a^2*q.c*q.s+11988*q.a^2*q.f*q.t+6480*q.a^2*q.s*q.t-54*q.a*q.c*q.f^2
    -324*q.a*q.f^2*q.t-324*q.a*q.f*q.s*q.t+2160*q.a^3*q.c*q.t+12960*q.a^3*q.t^2
    -486*q.a^2*q.f*q.t^2))*la

theorem shrink (q : Point K) (z J k v : K) (a : A≠0) (b : B≠0) (i : Fin 11) :
    flux q z J k v i=factor A B i*flux (normalized q A B) z (J/(A*B)) k v i := by
  obtain ⟨h,l⟩ := ratios q a b
  have e := scale_flux (normalized q A B) q.P q.L z (J/(A*B)) k v h l i
  rwa [recover q a b,mul_div_cancel₀ J (mul_ne_zero a b)] at e

theorem drop_unused (q : Point K) (x u z J k v : K) (i : Fin 11) :
    flux {q with x:=x,u:=u} z J k v i=flux q z J k v i := by
  fin_cases i <;> rfl

theorem omit_coordinates (q : Point K) (x u z J k v : K) (A B : K) (i : Fin 11) :
    flux (normalized {q with x:=x,u:=u} A B) z J k v i=
      flux (normalized q A B) z J k v i := by
  fin_cases i <;> rfl

#print axioms scale_flux
#print axioms shrink
#print axioms drop_unused
#print axioms omit_coordinates
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
