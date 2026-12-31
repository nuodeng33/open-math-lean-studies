import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace PFThree
section
variable {R : Type} [CommRing R]

/-- The two exact rational point identities used to make the spectator primitive. -/
theorem spectator (x y p r d D : R)
    (xp : x*p=0) (yr : y*r=0) (pp : p^2=0) (rr : r^2=0)
    (xx : x^2=2*d*p)
    (d₁ : x*D=x*r+p*y) (d₂ : y*D=x*r+p*y)
    (p₁ : p*D=p*r) (p₂ : r*D=p*r) :
    (x+y)*(D-2*(p+r))=0 ∧
    (d*(p+r)+x*y)*(D-2*(p+r))=0 := by
  constructor
  · calc
      _ = x*D+y*D-2*(x*p+x*r+p*y+y*r) := by ring
      _ = _ := by rw [d₁,d₂,xp,yr];ring
  · calc
      _ = d*(p*D+r*D)+x*(y*D)-2*d*(p^2+2*p*r+r^2)
           -2*(y*(x*p)+x*(y*r)) := by ring
      _ = _ := by
        rw [p₁,p₂,d₂,xp,yr,pp,rr]
        rw [show x*(x*r+p*y)=x^2*r+(x*p)*y by ring,xx,xp]
        ring

/-- The relation is valid after multiplying by an arbitrary spectator whose
    product with the sum of the three remaining polarizations vanishes. -/
theorem marked (D x y w q r p d : R)
    (hyp : D*(x+y+w)=0) (sq₁ : y^2=2*d*q) (sq₂ : w^2=2*d*r)
    (xp : x*p=0) :
    D*(q-r)*(2*d) = D*(w-y)*x ∧ D*(w-y)*p = (D*p*w)*2 := by
  constructor
  · calc
      _ = D*(y^2-w^2) := by rw [sq₁,sq₂];ring
      _ = D*(x+y+w)*(y-w)+D*(w-y)*x := by ring
      _ = _ := by rw [hyp];ring
  · calc
      _ = D*p*w*2 - D*(x+y+w)*p + D*(x*p) := by ring
      _ = _ := by rw [hyp,xp];ring

theorem transfer {G : Type} [AddCommGroup G] [Module R G]
    (D x y w q r p d : R) (t u ε : G)
    (hyp : D*(x+y+w)=0) (sq₁ : y^2=2*d*q) (sq₂ : w^2=2*d*r)
    (xp : x*p=0) (lift : t=(2*d) • u) (pair : x • u=p • ε) :
    (D*(q-r)) • t = (D*p*w) • ((2:R) • ε) := by
  obtain ⟨h₁,h₂⟩ := marked D x y w q r p d hyp sq₁ sq₂ xp
  rw [lift,←mul_smul,h₁,mul_smul,pair,←mul_smul,h₂,mul_smul]

theorem integral (D x y w q r p d a m : R)
    (hyp : D*(x+y+w)=0) (sq₁ : y^2=2*d*q) (sq₂ : w^2=2*d*r)
    (xp : x*p=0) (pair : x*a=m*p) :
    (2*d)*(D*a*(q-r))=2*m*(D*p*w) := by
  obtain ⟨h₁,h₂⟩ := marked D x y w q r p d hyp sq₁ sq₂ xp
  calc
    _ = D*(q-r)*(2*d)*a := by ring
    _ = m*(D*(w-y)*p) := by rw [h₁,mul_assoc,pair];ring
    _ = _ := by rw [h₂];ring

theorem cyclic (x y w p q r g : R)
    (hyp : x+y+w=0) (x2 : x^2=g*p) (y2 : y^2=g*q) (w2 : w^2=g*r)
    (xp : x*p=0) (yq : y*q=0) (wr : w*r=0) :
    3*g*(p*w-q*x)=0 ∧ 3*g*(q*x-r*y)=0 := by
  have step (a b c k l : R) (h : a+b+c=0)
      (ak : a*k=0) (asq : a^2=g*k) (bsq : b^2=g*l) :
      g*(k*c-l*a)=a*b*c := by
    calc
      _ = g*k*(a+b+c)-g*(a*k) - ((g*k)*b+(g*l)*a) := by ring
      _ = _ := by
        rw [h,ak,←asq,←bsq,show a^2*b+b^2*a=(a+b+c)*a*b-a*b*c by ring,h]
        ring
  have a := step x y w p q hyp xp x2 y2
  have b := step y w x q r (by rw [←hyp];ring) yq y2 w2
  have c := step w x y r p (by rw [←hyp];ring) wr w2 x2
  have d : x*y*w+y*w*x+w*x*y=0 := by rw [←a,←b,←c];ring
  constructor
  · calc
      _ = (g*(p*w-q*x))+(g*(p*w-q*x))+(g*(p*w-q*x)) := by ring
      _ = x*y*w+y*w*x+w*x*y := by rw [a];ring
      _ = _ := d
  · calc
      _ = (g*(q*x-r*y))+(g*(q*x-r*y))+(g*(q*x-r*y)) := by ring
      _ = x*y*w+y*w*x+w*x*y := by rw [b];ring
      _ = _ := d

theorem cyclicRoots {G : Type} [AddCommGroup G] [Module R G]
    (x y w p q r g : R) (ε u : G) (lift : ε=(3*g) • u)
    (hyp : x+y+w=0) (x2 : x^2=g*p) (y2 : y^2=g*q) (w2 : w^2=g*r)
    (xp : x*p=0) (yq : y*q=0) (wr : w*r=0) :
    (p*w) • ε = (q*x) • ε ∧ (q*x) • ε = (r*y) • ε := by
  obtain ⟨h₁,h₂⟩ := cyclic x y w p q r g hyp x2 y2 w2 xp yq wr
  constructor
  · rw [←sub_eq_zero,←sub_smul,lift,←mul_smul,mul_comm,h₁,zero_smul]
  · rw [←sub_eq_zero,←sub_smul,lift,←mul_smul,mul_comm,h₂,zero_smul]

end
end PFThree
