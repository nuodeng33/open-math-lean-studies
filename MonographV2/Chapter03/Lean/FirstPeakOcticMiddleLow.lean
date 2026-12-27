import FirstPeakOcticSmallEnd
import Mathlib.Tactic.Ring

/-! Exact triangular reduction for the intermediate constant after choosing the nonzero direction as the odd triple. Both auxiliary coefficients remain free during row elimination. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]
namespace Middle

structure Low (p q P Q a b f s r n e : K) : Prop where
  four : -e*q/3-2*p*q*f/3+2*p^2*s*r-p^2*q^2*P/27=0
  five : -f+2*s+P*(-p*q/3+p^2*r^2)=0
  six : -1+2*r=0
  seven : e/2-6*(a+b*f)-4*(a*r+b*s)-2*p*(f*r+s)-2*q*f/3+
    T b P Q+P*(-2*b*p*q-2*b*p^2*r^2-p^2*q*r/3)=0
  eight : -8*a-3*p*s-2*q*f+P*(-6*b*p*q-4*b*r*p*q-p*q^2/3-2*r*p^2*q)=0
  nine : -8*b-3*p*r-2*q=0
  ten : -8*a*b+n/3-9*p*(a*r+b*s)-4*p^2*s*r+q*(2*e/3-6*(a+b*f)+2*T b P Q)
    -4*p*q*(f*r+s)/3+2*p*q*Q*r/3+
    P*(-9*b^2*p*q+10*b^2*p*q*r-b*p*q^2-6*b*p^2*q*r-2*p^3*q*r^2/3)=0

def Minor (P Q a b f s r h e : K) :=
  -8*(a-f*b)*e^3-(20*b^2*P+Q/3)*e^2*h-(s-f*r)*e*h^2+P*h^3/3

def High (q P Q a b f s r n e : K) :=
  -e^2-6*T b P Q*e+4*f*H a b n=0 ∧
  (q=1 → (H a b n=0 ∧ e= -6*T b P Q) ∨ Minor P Q a b f s r (H a b n) e=0)

def B (p q : K) := -(3*p/2+2*q)/8
def S (p q f P : K) := (f-P*(-p*q/3+p^2/4))/2
def A (p q f P : K) :=
  (-3*p*S p q f P-2*q*f+P*(-8*B p q*p*q-p*q^2/3-p^2*q))/8
def E (p q f P Q : K) :=
  let a := A p q f P
  let b := B p q
  let s := S p q f P;
  (-2)*(-6*(a+b*f)-4*(a/2+b*s)-2*p*(f/2+s)-2*q*f/3+
    T b P Q+P*(-2*b*p*q-b*p^2/2-p^2*q/6))
def N (p q f P Q : K) :=
  let a := A p q f P
  let b := B p q
  let s := S p q f P
  let e := E p q f P Q;
  (-3)*(-8*a*b-9*p*(a/2+b*s)-2*p^2*s+q*(2*e/3-6*(a+b*f)+2*T b P Q)
    -4*p*q*(f/2+s)/3+p*q*Q/3+P*(-4*b^2*p*q-b*p*q^2-3*b*p^2*q-p^3*q/6))
def D (p q : K) := p^2/2+20*q^2/9
def M (p q P Q : K) :=
  E p q 0 P Q*q/3-p^2*S p q 0 P+p^2*q^2*P/27

variable {p q P Q a b f s r n e : K}

theorem reduce (h : Low p q P Q a b f s r n e) :
    r=1/2 ∧ b=B p q ∧ s=S p q f P ∧ a=A p q f P ∧ e=E p q f P Q ∧
    n=N p q f P Q ∧ D p q*f=M p q P Q := by
  obtain ⟨r4,r5,r6,r7,r8,r9,r10⟩ := h
  have hr : r=1/2 := by linear_combination r6/2
  rw [hr] at r4 r5 r7 r8 r9 r10
  have hb : b=B p q := by unfold B;linear_combination -r9/8
  have hs : s=S p q f P := by unfold S;linear_combination r5/2
  rw [hb,hs] at r7 r8 r10
  rw [hs] at r4
  have ha : a=A p q f P := by unfold A;linear_combination -r8/8
  rw [ha] at r7 r10
  have he : e=E p q f P Q := by unfold E;linear_combination 2*r7
  rw [he] at r4 r10
  have hn : n=N p q f P Q := by unfold N;linear_combination 3*r10
  refine ⟨hr,hb,hs,ha,he,hn,?_⟩
  unfold E A S B T at r4
  unfold M D E A S B T
  linear_combination r4

theorem no_free (h : Low p q 0 0 a b f s r n e) (v : D p q≠0)
    (active : Axes a f s b 1 r n 0 0) : False := by
  obtain ⟨_,_,ss,aa,_,nn,ff⟩ := reduce h
  have m : M p q 0 0=0 := by simp [M,E,A,T,S]
  have f0 := (mul_eq_zero.mp (ff.trans m)).resolve_left v
  have z := active.other
  simp [aa,ss,nn,f0,N,E,A,T,S] at z

theorem eta {x : K} (h1 : e=x*H a b n)
    (h2 : -H a b n*x^2/6-T b P Q*x+2*f/3=0) :
    -e^2-6*T b P Q*e+4*f*H a b n=0 := by
  rw [h1]
  linear_combination 6*H a b n*h2

theorem necessary {X U : K}
    (h : (H a b n=0 ∧ e= -6*T b P Q) ∨
       (e=X*H a b n ∧ -H a b n*X^2/6-T b P Q*X+2*f/3=0 ∧
         (q=1 → -8*a*X^3+5*f*X^2/3+f*U+P*(-20*b^2*X^2+1/3)-Q*X^2/3-X*s=0 ∧
                 -8*b*X^3+5*X^2/3+U-X*r=0))) :
    High q P Q a b f s r n e := by
  rcases h with ⟨z,k⟩|⟨hx,eq,y⟩
  · exact ⟨by rw [z,k];ring,fun _ => .inl ⟨z,k⟩⟩
  refine ⟨eta hx eq,?_⟩
  intro m
  obtain ⟨u,v⟩ := y m
  right
  rw [Minor,hx]
  linear_combination (H a b n)^3*(u-f*v)

#print axioms necessary
#print axioms reduce
#print axioms no_free
#print axioms eta
end Middle
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
