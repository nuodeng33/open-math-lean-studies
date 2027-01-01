import HpAngles

namespace HiggsPower
variable {K : Type*} [Field K] [CharZero K]

def Tangent (i s p q r a b c d e : K) := ∀ u : K,
    prime i (u+i)*(a+u*b)+linForm s i u*(c+d*u+e*u^2) =
                   p*u+q*u^2+r*u^3

theorem compare (i s p q r a b c d e : K) (hi : i^2 = -1) :
    Tangent i s p q r a b c d e ↔ Jet i s p q r a b c d e := by
  constructor
  · intro h
    have f (u : K) :
        (u^3+3*i*u^2+4*i)*(a+u*b)+(u^2-2*i*s*u+4)*(c+d*u+e*u^2) =
                   p*u+q*u^2+r*u^3 := by
      rw [←primeShift i u hi]
      exact h u
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination f 0
    · linear_combination (8*f 1 - 8*f (-1) - f 2 + f (-2))/12
    · linear_combination (-30*f 0+16*f 1+16*f (-1)-f 2-f (-2))/24
    · linear_combination (-2*f 1+2*f (-1)+f 2-f (-2))/12
    · linear_combination (6*f 0-4*f 1-4*f (-1)+f 2+f (-2))/24
  · intro h u
    exact fromJet _ _ _ _ _ _ _ _ _ _ _ h hi

end HiggsPower
