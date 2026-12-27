import SecondPoleLinkPeakExtraResult
import SecondPoleLinkMiddleRange

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Extra
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 13000
variable {K : Type} [Field K] [CharZero K]

theorem Projection.center {p q a b f g s r n e P Q H X U : K}
    (l : Projection p q a b f g s r n e P Q)
    (rate : q=1 ∨ (q=0 ∧ p=1)) (live : ¬(b=0 ∧ g=0 ∧ r=0))
    (opposite : ¬(a=0 ∧ f=0 ∧ s=0 ∧ P=0 ∧ Q=0 ∧ n=0 ∧ e=0))
    (hh : H=120*a*b+n) (pair : P*Q=0) (top : Alternatives q a b f g s r e H P Q X U) :
    q=1 ∧ p= -4/3 ∧ a=0 ∧ b=0 ∧ f=0 ∧ s=0 ∧ g≠0 ∧ r=g/2 ∧
      e=0 ∧ X=0 ∧ U=0 ∧ Q≠0 ∧ n=4*Q*g/3 ∧ H=4*Q*g/3 := by
  obtain ⟨hP,ha⟩ := l.separate rate live opposite hh pair top
  subst P
  obtain ⟨h4,h5,h6,h7,h8,h9,h10⟩ := l
  simp only [mul_zero,zero_mul,zero_div,sub_zero,add_zero,zero_add] at h4 h5 h7 h8 h10
  rw [←mul_assoc 2 b Q] at h10
  refine middle_center_raw p q a b f g s r n e H Q X U rate ha live hh h4 h5 h6 h7 h8 h9 h10 ?_
  simpa only [Alternatives,Quotients,mul_zero,zero_mul,zero_add,add_zero,mul_assoc] using top

#print axioms Projection.center
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Extra
