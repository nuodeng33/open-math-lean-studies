import FirstPeakOcticMiddleCenter
import Mathlib.Tactic.Convert

/-! Projection from the seven equational heads with the odd triple kept projective. Nonvanishing of its fifth coefficient follows from rows six and nine, and all equations then transform together. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]
namespace Middle

structure Raw (p q P Q a b f g s r n e : K) : Prop where
  four : -e*q/3-2*p*q*f*g/3+2*p^2*s*r-p^2*q^2*g^3*P/27=0
  five : -f+2*s+P*(-p*q*g^2/3+p^2*r^2)=0
  six : -g+2*r=0
  seven : e/2-6*(a*g+b*f)-4*(a*r+b*s)-2*p*(f*r+g*s)-2*q*f*g/3+
    T b P Q+P*(-2*b*g^2*p*q-2*b*p^2*r^2-p^2*q*g^2*r/3)=0
  eight : -8*a-3*p*s-2*q*f+P*(-6*b*g*p*q-4*b*r*p*q-g^2*p*q^2/3-2*g*r*p^2*q)=0
  nine : -8*b-3*p*r-2*q*g=0
  ten : -8*a*b+n/3-9*p*(a*r+b*s)-4*p^2*s*r+q*(2*e/3-6*(a*g+b*f)+2*T b P Q)
    -4*p*q*(f*r+g*s)/3+2*p*q*Q*r/3+
    P*(-9*b^2*g*p*q+10*b^2*p*q*r-b*p*q^2*g^2-6*b*p^2*q*g*r-2*p^3*q*g*r^2/3)=0

def Quotient (q P Q a b f g s r n e : K) :=
  let h := H a b n;
  -e^2-6*T b P Q*e+4*f*g*h=0 ∧
  (q=1 → (h=0 ∧ e= -6*T b P Q) ∨
    -8*(a*g-f*b)*e^3-g*(20*b^2*P+Q/3)*e^2*h-(g*s-f*r)*e*h^2+P*g^3*h^3/3=0)

variable {p q P Q a b f g s r n e : K}

theorem nonzero (lo : Raw p q P Q a b f g s r n e) (active : Axes a f s b g r n P Q) :
    g≠0 := by
  intro gz
  have rz : r=0 := by linear_combination (lo.six+gz)/2
  have bz : b=0 := by linear_combination -(lo.nine+3*p*rz+2*q*gz)/8
  have t := active.odd
  simp [gz,rz,bz] at t

theorem low_reduced (lo : Raw p q P Q a b f g s r n e) (hg : g≠0) :
    Low p q (g^2*P) Q a (b/g) f s (r/g) (n/g) (e/g) := by
  have dv {x : K} (h : x=0) : x/g=0 := by rw [h,zero_div]
  constructor
  · convert dv lo.four using 1
    field_simp
  · convert lo.five using 1
    field_simp
  · convert dv lo.six using 1
    field_simp
  · convert dv lo.seven using 1
    unfold T
    field_simp
  · convert lo.eight using 1
    field_simp
  · convert dv lo.nine using 1
    field_simp
  convert dv lo.ten using 1
  unfold T
  field_simp

theorem high_reduced (hi : Quotient q P Q a b f g s r n e) (hg : g≠0) :
    High q (g^2*P) Q a (b/g) f s (r/g) (n/g) (e/g) := by
  have hh : H a (b/g) (n/g)=H a b n/g := by unfold H;ring
  have tt : T (b/g) (g^2*P) Q=T b P Q/g := by unfold T;field_simp
  obtain ⟨k,j⟩ := hi
  unfold High
  rw [hh,tt]
  constructor
  · have eq : -(e/g)^2-6*(T b P Q/g)*(e/g)+4*f*(H a b n/g)=
        (-e^2-6*T b P Q*e+4*f*g*H a b n)/g^2 := by field_simp
    rw [eq,k,zero_div]
  intro v
  rcases j v with ⟨x,y⟩|z
  · left
    rw [x,y,zero_div,mul_div_assoc]
    exact ⟨rfl,rfl⟩
  right
  unfold Minor
  have eq : -8*(a-f*(b/g))*(e/g)^3-(20*(b/g)^2*(g^2*P)+Q/3)*(e/g)^2*(H a b n/g)-
      (s-f*(r/g))*(e/g)*(H a b n/g)^2+g^2*P*(H a b n/g)^3/3=
      (-8*(a*g-f*b)*e^3-g*(20*b^2*P+Q/3)*e^2*H a b n-
        (g*s-f*r)*e*H a b n^2+P*g^3*H a b n^3/3)/g^4 := by field_simp
  rw [eq,z,zero_div]

theorem projected (lo : Raw p q P Q a b f g s r n e) (hi : Quotient q P Q a b f g s r n e)
    (active : Axes a f s b g r n P Q)
    (domain : (p=1 ∧ q=0) ∨ q=1) (nz : D p q≠0) :
    q=1 ∧ p= -4/3 ∧ P=0 ∧ Q≠0 ∧ g≠0 ∧ a=0 ∧ b=0 ∧ f=0 ∧ s=0 ∧
      g=2*r ∧ 3*n=4*Q*g ∧ e=0 := by
  have hg := nonzero lo active
  have axes : Axes a f s (b/g) 1 (r/g) (n/g) (g^2*P) Q := by
    refine ⟨.inr (.inl one_ne_zero),?_,?_⟩
    · rcases active.other with y|y|y|y|y|y
      · exact .inl y
      · exact .inr (.inl y)
      · exact .inr (.inr (.inl y))
      · exact .inr (.inr (.inr (.inl (div_ne_zero y hg))))
      · exact .inr (.inr (.inr (.inr (.inl (mul_ne_zero (pow_ne_zero _ hg) y)))))
      exact .inr (.inr (.inr (.inr (.inr y))))
    rw [mul_assoc,active.separated,mul_zero]
  obtain ⟨v,u,w,k,az,bz,fz,sz,_,hn,ez⟩ :=
    unique (low_reduced lo hg) (high_reduced hi hg) axes domain nz
  refine ⟨v,u,(mul_eq_zero.mp w).resolve_left (pow_ne_zero _ hg),k,hg,az,?_,fz,sz,
    ?_,?_,?_⟩
  · simpa only [zero_mul] using (div_eq_iff hg).mp bz
  · linear_combination -lo.six
  · linear_combination 3*((div_eq_iff hg).mp hn)
  simpa only [zero_mul] using (div_eq_iff hg).mp ez

#print axioms nonzero
#print axioms low_reduced
#print axioms high_reduced
#print axioms projected
end Middle
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
