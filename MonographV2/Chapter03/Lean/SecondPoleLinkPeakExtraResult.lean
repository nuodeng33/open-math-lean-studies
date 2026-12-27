import SecondPoleLinkPeakExtraColumn

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Extra
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 13000
variable {K : Type} [Field K] [CharZero K]

/-- The full lower part of the intermediate chart, before selecting
the active additional column. -/
structure Projection (p q a b f g s r n e P Q : K) : Prop where
  row4 : -e*q/3-2*p*q*f*g/3+2*p^2*s*r-p^2*q^2*g^3*P/27=0
  row5 : -f+2*s+P*(-p*q*g^2/3+p^2*r^2)=0
  row6 : -g+2*r=0
  row7 : e/2-6*(a*g+b*f)-4*(a*r+b*s)-2*p*(f*r+g*s)-2*q*f*g/3+
    (20*b^3*P+b*Q)+P*(-2*b*g^2*p*q-2*b*p^2*r^2-p^2*q*g^2*r/3)=0
  row8 : -8*a-3*p*s-2*q*f+
    P*(-6*b*g*p*q-4*b*r*p*q-g^2*p*q^2/3-2*g*r*p^2*q)=0
  row9 : -8*b-3*p*r-2*q*g=0
  row10 : -8*a*b+n/3-9*p*(a*r+b*s)-4*p^2*s*r+
    q*(2*e/3-6*(a*g+b*f)+2*(20*b^3*P+b*Q))-4*p*q*(f*r+g*s)/3+2*p*q*Q*r/3+
    P*(-9*b^2*g*p*q+10*b^2*p*q*r-b*p*q^2*g^2-6*b*p^2*q*g*r-2*p^3*q*g*r^2/3)=0

def Quotients (a b f g s r P Q X U : K) :=
  -8*a*X^3+5*f*X^2/3+f*U+P*(-20*b^2*X^2+g^2/3)-Q*X^2/3-X*s=0 ∧
  -8*b*X^3+5*g*X^2/3+g*U-X*r=0

def Alternatives (q a b f g s r e H P Q X U : K) :=
  (H=0 ∧ e= -6*(20*b^3*P+b*Q)) ∨
    (e=X*H ∧ -H*X^2/6-(20*b^3*P+b*Q)*X+2*f*g/3=0 ∧
      (q=1 → Quotients a b f g s r P Q X U))

theorem Projection.separate {p q a b f g s r n e P Q H X U : K}
    (l : Projection p q a b f g s r n e P Q)
    (rate : q=1 ∨ (q=0 ∧ p=1)) (live : ¬(b=0 ∧ g=0 ∧ r=0))
    (opposite : ¬(a=0 ∧ f=0 ∧ s=0 ∧ P=0 ∧ Q=0 ∧ n=0 ∧ e=0))
    (hh : H=120*a*b+n) (pair : P*Q=0) (top : Alternatives q a b f g s r e H P Q X U) :
    P=0 ∧ ¬(a=0 ∧ f=0 ∧ s=0 ∧ Q=0) := by
  obtain ⟨h4,h5,h6,h7,h8,h9,h10⟩ := l
  have hp : P=0 := by
    rcases mul_eq_zero.mp pair with u|u
    · exact u
    subst Q
    simp only [mul_zero,add_zero,zero_mul,zero_div] at h7 h10
    refine extra_column p q a b f g s r e H P rate live h4 h5 h6 h7 h8 h9 ?_ ?_
    · rw [hh,add_sub_cancel_left]
      exact h10
    rcases top with ⟨z,v⟩|⟨v,w,m⟩
    · left
      rw [mul_zero,add_zero] at v
      exact ⟨z,v⟩
    rw [mul_zero,add_zero] at w
    refine Or.inr ⟨X,v,w,?_⟩
    intro q1
    obtain ⟨k,u⟩ := m q1
    linear_combination g*k-f*u
  refine ⟨hp,?_⟩
  rintro ⟨a0,f0,s0,q0⟩
  rw [a0,f0,s0,hp,q0] at h7
  have e0 : e=0 := by linear_combination 2*h7
  rw [a0,f0,s0,hp,q0,e0] at h10
  have n0 : n=0 := by linear_combination 3*h10
  exact opposite ⟨a0,f0,s0,hp,q0,n0,e0⟩

#print axioms Projection
#print axioms Quotients
#print axioms Alternatives
#print axioms Projection.separate
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Extra
