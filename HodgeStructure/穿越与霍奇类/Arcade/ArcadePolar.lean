import ArcadeProduct
import Mathlib.Tactic.Abel
namespace AbelSurface
variable {R : Type*} [Ring R] (e : ℕ → R)

def theta (d : ℤ) (a b c f : R) : R := a*b + d • (c*f)

def polar (d : ℤ) : R :=
    theta d (e 5+e 9) (e 6+e 10) (e 7+e 11) (e 8+e 12)
    - theta d (e 5) (e 6) (e 7) (e 8)
    - theta d (e 9) (e 10) (e 11) (e 12)

theorem polar_eq (d : ℤ) :
    polar e d = expand e (D false) + d • expand e (D true) := by
  simp [polar,theta,expand,D,word,add_mul,mul_add,smul_add]
  abel

def top : R := e 1*e 2*e 3*e 4*e 5*e 6*e 7*e 8*e 9*e 10*e 11*e 12

def pull (m d : ℤ) : R :=
    (e 1*e 3) *
    ((e 1+e 5)*(e 4+e 8)) *
    ((e 1+e 9)*(e 2+e 10) - m • ((e 3+e 11)*(e 4+e 12))) *
    (e 6*e 8) * (e 10*e 11) * polar e d

theorem pull_value (m d : ℤ) (h : Law e) :
    pull e m d = (-d) • top e := by
  rw [pull, polar_eq, neg_smul, ← smul_neg]
  have t := combine e h m d
  simp only [U,V,T,W,Z,expand_times] at t
  simpa [top,order12,letters,expand,word,mul_assoc] using t

end AbelSurface
