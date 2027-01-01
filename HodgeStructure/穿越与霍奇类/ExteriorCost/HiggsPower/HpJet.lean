import HpCoeff

namespace HiggsPower
variable {K : Type*} [Field K]

def Jet (i s p q r a b c d e : K) : Prop :=
  4*i*a+4*c=0 ∧ 4*i*b-2*i*s*c+4*d=p ∧ 3*i*a+c-2*i*s*d+4*e=q ∧
  a+3*i*b+d-2*i*s*e=r ∧ b+e=0

theorem fromJet (i s p q r a b c d e u : K) (h : Jet i s p q r a b c d e)
    (hi : i^2 = -1) :
    prime i (u+i)*(a+u*b)+linForm s i u*(c+d*u+e*u^2) =
                   p*u+q*u^2+r*u^3 := by
  obtain ⟨z,x,y,w,t⟩ := h
  rw [primeShift i u hi]
  unfold linForm
  linear_combination z + u*x + u^2*y + u^3*w + u^4*t

theorem resolve (i s p q r a b c d e : K) (h : Jet i s p q r a b c d e)
    (hi : i^2 = -1) (hs : s^2 = 2) :
     4*r + 2*i*s*q - 3*p = (4+2*s)*a := by
  obtain ⟨z,x,y,w,t⟩ := h
  have h2 : i^2*s^2 = -2 := by rw [hi,hs]; ring
  linear_combination 3*x - 2*i*s*y - 4*w + 2*i*s*z - 2*s*a*hi - 4*d*h2

end HiggsPower
