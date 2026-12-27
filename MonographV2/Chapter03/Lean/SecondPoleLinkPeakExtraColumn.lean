import SecondPoleLinkPeakExtraRows
import Mathlib.Tactic.FieldSimp

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Extra
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 13000
variable {K : Type} [Field K] [CharZero K]

/-- A common necessary system for the additional cubic column in either
orientation. The triangular normalization uses only its two proven
nonzero pivots. The determinant of the subsequent system is not inverted. -/
theorem extra_column (p q a b f g s r e H P : K)
    (rate : q=1 ∨ (q=0 ∧ p=1)) (live : ¬(b=0 ∧ g=0 ∧ r=0))
    (h4 : -e*q/3-2*p*q*f*g/3+2*p^2*s*r-p^2*q^2*g^3*P/27=0)
    (h5 : -f+2*s+P*(-p*q*g^2/3+p^2*r^2)=0)
    (h6 : -g+2*r=0)
    (h7 : e/2-6*(a*g+b*f)-4*(a*r+b*s)-2*p*(f*r+g*s)-2*q*f*g/3+
      20*b^3*P+P*(-2*b*g^2*p*q-2*b*p^2*r^2-p^2*q*g^2*r/3)=0)
    (h8 : -8*a-3*p*s-2*q*f+
      P*(-6*b*g*p*q-4*b*r*p*q-g^2*p*q^2/3-2*g*r*p^2*q)=0)
    (h9 : -8*b-3*p*r-2*q*g=0)
    (h10 : -8*a*b+(H-120*a*b)/3-9*p*(a*r+b*s)-4*p^2*s*r+
      q*(2*e/3-6*(a*g+b*f)+2*(20*b^3*P))-4*p*q*(f*r+g*s)/3+
      P*(-9*b^2*g*p*q+10*b^2*p*q*r-b*p*q^2*g^2-6*b*p^2*q*g*r-2*p^3*q*g*r^2/3)=0)
    (exit : (H=0 ∧ e= -6*(20*b^3*P)) ∨
      ∃ x : K, e=x*H ∧ -H*x^2/6-20*b^3*P*x+2*f*g/3=0 ∧
        (q=1 → -8*(a*g-f*b)*x^3-20*b^2*P*g*x^2+P*g^3/3-x*(s*g-f*r)=0)) :
    P=0 := by
  by_contra nz
  have r0 : r=g/2 := by linear_combination h6/2
  subst r
  have hg : g≠0 := by
    intro z
    rw [z] at h9
    exact live ⟨by linear_combination -h9/8,z,by rw [z,zero_div]⟩
  refine eliminate (p:=p) (q:=q) (a:=a/(P*g^2)) (b:=b/g)
    (f:=f/(P*g^2)) (s:=s/(P*g^2)) (e:=e/(P*g^3)) (H:=H/(P*g^3)) ?_ rate ?_
  · constructor
    · linear_combination (norm := (field_simp;ring)) h9/g
    · linear_combination (norm := (field_simp;ring)) h5/(P*g^2)
    · linear_combination (norm := (field_simp;ring)) h8/(P*g^2)
    · linear_combination (norm := (field_simp;ring)) h7/(P*g^3)
    · linear_combination (norm := (field_simp;ring)) h10/(P*g^3)
    linear_combination (norm := (field_simp;ring)) h4/(P*g^3)
  rcases exit with ⟨k,l⟩|⟨x,k,l,m⟩
  · left
    refine ⟨by rw [k,zero_div],?_⟩
    rw [l]
    field_simp
  right
  refine ⟨x,?_,?_,?_⟩
  · rw [k,mul_div_assoc]
  · linear_combination (norm := (field_simp;ring)) l/(P*g^3)
  intro eq
  have t := m eq
  linear_combination (norm := (field_simp;ring)) t/(P*g^3)

#print axioms extra_column
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Extra
