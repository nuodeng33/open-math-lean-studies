module

public import SignBudget.AsymRoots
public import SignBudget.Composition

@[expose] public section

/-!
# Four-product implementation of the asymmetric Hermite family

This is an explicit straight-line realization of the normal form from
Nima Sahraneshinsamani, MF-01, Theorem 3.2 (aab84c53). The first two
products form y² and Z = y⁴ + A y³. The third forms a freely prescribed
monic octic with seventh coefficient 2A. The fourth is a difference of
squares, with the smaller square chosen by the second scalar equation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open Set Polynomial
noncomputable section
namespace SignBudget.Asymmetric

def low (A b c d e : ℝ) : Poly :=
  C b * (X^2 * (X^2 + C A*X)) + C c*X^2 + C d*X + C e

def oct (A b c d e f g j x : ℝ) :=
  x^8+2*A*x^7+b*x^6+c*x^5+d*x^4+e*x^3+f*x^2+g*x+j

theorem low_eval (A b c d e x : ℝ) :
    (low A b c d e).eval x = b*(x^4+A*x^3)+c*x^2+d*x+e := by
  simp only [low,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

private theorem oct_eval {A b c d e f g j p q r s z : ℝ}
    (hb : p+q = b-A^2) (hc : r+s = c-A*(p+q))
    (hd : z = d-A*(r+s)-p*q) (he : p*s+q*r = e-A*z)
    (x : ℝ) :
    (low A 1 p r 0 * low A 1 q s 0 + low A z (f-r*s) g j).eval x =
      oct A b c d e f g j x := by
  simp only [eval_add,eval_mul,low_eval,oct]
  linear_combination x^6*hb+x^5*hc+x^4*hd+x^3*he

theorem oct_build (A b c d e f g j : ℝ) :
    ∃ (S : Pool) (P : Poly), Built 3 S ∧ P ∈ S ∧
      (∀ x : ℝ, P.eval x = oct A b c d e f g j x) ∧
      (∀ l m n o : ℝ, low A l m n o ∈ S) := by
  let U := degreeLE ℝ 1
  let V := step U X X
  let W := step V (X^2) (X^2+C A*X)
  have hU : Built 0 U := .start
  have hV : Built 1 V := hU.gate hU.x_mem hU.x_mem
  have h2 : (X:Poly)^2 ∈ V := by rw [sq];exact made U X X
  have hW : Built 2 W := hV.gate h2 (V.add_mem h2 (scale A hV.x_mem))
  have hl (l m n o : ℝ) : low A l m n o ∈ W :=
    W.add_mem (W.add_mem (W.add_mem (scale l (made V _ _)) (scale m (old h2 _ _)))
      (scale n hW.x_mem)) (hW.const_mem o)
  let p := (b-A^2+1)/2
  let q := p-1
  let m := c-A*(p+q)
  let z := d-A*m-p*q
  let r := p*m-e+A*z
  let s := m-r
  have hb : p+q = b-A^2 := by unfold q p;ring
  have hc : r+s = c-A*(p+q) := by unfold s m;ring
  have hd : z = d-A*(r+s)-p*q := by unfold z s;ring
  have he : p*s+q*r = e-A*z := by unfold q s r;ring
  have h := hW.gate (hl 1 p r 0) (hl 1 q s 0)
  refine ⟨_,_,h,Submodule.add_mem _ (made W _ _) (old (hl z (f-r*s) g j) _ _),
    oct_eval hb hc hd he,?_⟩
  exact fun l m n o => old (hl l m n o) _ _

def residual (A K U V B C₃ C₂ C₁ C₀ x : ℝ) :=
  -K*x^8-2*A*K*x^7+(-U-A^2*K)*x^6+(-V-A*U)*x^5+
    B*x^4+C₃*x^3+C₂*x^2+C₁*x+C₀

private theorem lower_square {A K U V B C₃ : ℝ}
    (hk : 0 < K) (h : 4*K*(A*(B+A*V)-C₃)+A*U^2-2*U*V = 0) :
    ∃ w r s : ℝ, w^2 = K ∧ 2*w*r = U ∧ 2*w*s = V ∧
      A*(B+A*V+r^2)-2*r*s = C₃ := by
  let w := Real.sqrt K
  have hw : w^2 = K := Real.sq_sqrt hk.le
  have hw' : 0 < w := Real.sqrt_pos.mpr hk
  let r := U/(2*w)
  let s := V/(2*w)
  have hr : 2*w*r = U := mul_div_cancel₀ _ (by positivity)
  have hs : 2*w*s = V := mul_div_cancel₀ _ (by positivity)
  refine ⟨w,r,s,hw,hr,hs,?_⟩
  rw [←hr,←hs,←hw] at h
  rw [←hs]
  apply mul_left_cancel₀ (show (4*w^2 : ℝ) ≠ 0 by positivity)
  linear_combination h

theorem realize (A b c d e f g j K U V B C₃ C₂ C₁ C₀ : ℝ)
    (hk : 0 < K) (h : 4*K*(A*(B+A*V)-C₃)+A*U^2-2*U*V = 0) :
    ∃ P : Poly, Feasible 4 P ∧ ∀ x : ℝ,
      P.eval x = (oct A b c d e f g j x)^2 + residual A K U V B C₃ C₂ C₁ C₀ x := by
  obtain ⟨w,r,s,hw,hr,hs,he⟩ := lower_square hk h
  obtain ⟨S,M,hS,hM,hx,hl⟩ := oct_build A b c d e f g j
  let D := low A w r s 0
  let R := low A (B+A*V+r^2) (C₂+s^2) C₁ C₀
  have hD : D ∈ S := hl _ _ _ _
  have hR : R ∈ S := hl _ _ _ _
  have hT := hS.gate (S.sub_mem hM hD) (S.add_mem hM hD)
  refine ⟨(M-D)*(M+D)+R,⟨_,hT,Submodule.add_mem _ (made S _ _) (old hR _ _)⟩,?_⟩
  intro x
  simp only [eval_add,eval_mul,eval_sub,hx,D,R,low_eval,residual]
  rw [←he,←hs,←hr,←hw]
  ring

def leftFactor (x : ℝ) :=
  (2002*x^9-19305*x^8+83160*x^7-210210*x^6+343980*x^5-
   378378*x^4+280280*x^3-135135*x^2+38610*x-5005)/2002

def rightFactor (x : ℝ) :=
  (2002*x^5+715*x^4+220*x^3+55*x^2+10*x+1)/2002

def target (t x : ℝ) := x^6*((x-1)^10+t*leftFactor x)

theorem right_factor (t x : ℝ) :
    target t x + t/2002 = (x-1)^10*(x^6+t*rightFactor x) := by
  unfold target leftFactor rightFactor
  ring

def e2 (t k : ℝ) := -(s1 t)^2-2*s2 t*(s0 t+k/2)
def e1 (t k : ℝ) := -2*s1 t*(s0 t+k/2)
def e0 (t k : ℝ) := -(s0 t+k/2)^2

theorem identity {t : ℝ} (ht : first t = 0) (k x : ℝ) :
    target t x = (oct (a t) (s6 t) (s5 t) (s4 t) (s3 t) (s2 t) (s1 t)
      (s0 t+k/2) x)^2 +
      residual (a t) k (u t k) (v t k) (e4 t k) (e3 t k) (e2 t k)
        (e1 t k) (e0 t k) x := by
  unfold target leftFactor oct residual v u e6 e5 e4 e3 e2 e1 e0
  unfold s6 s5 s4 s3 s2 s1 s0 a
  unfold first at ht
  linear_combination (5*t*x^7/271623159808)*ht

theorem family_build {t k : ℝ} (ht : first t = 0) (hk : 0 < k) (hs : second t k = 0) :
    ∃ P : Poly, Feasible 4 P ∧ ∀ y : ℝ, P.eval y = target t y := by
  obtain ⟨P,hP,he⟩ := realize (a t) (s6 t) (s5 t) (s4 t) (s3 t) (s2 t) (s1 t)
    (s0 t+k/2) k (u t k) (v t k) (e4 t k) (e3 t k) (e2 t k) (e1 t k)
    (e0 t k) hk hs
  exact ⟨P,hP,fun y => (he y).trans (identity ht k y).symm⟩

end SignBudget.Asymmetric
