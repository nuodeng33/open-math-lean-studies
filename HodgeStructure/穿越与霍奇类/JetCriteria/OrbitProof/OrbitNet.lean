import Mathlib.Tactic.Ring
namespace OrbitNet

variable {R : Type*} [CommRing R]
def delta (a b c d e f : R) :=
  a*(d*f-e^2)-b*(b*f-e*c)+c*(b*e-d*c)

theorem hesse (m a b c : R) :
    delta a (m*c) (m*b) b (m*a) c =
       (1+2*m^3)*a*b*c - m^2*(a^3+b^3+c^3) := by
  unfold delta; ring

theorem singular (m : R) :
    (1+2*m^3)^3-27*m^6=(m^3-1)^2*(8*m^3+1) := by ring

theorem product (m a b c : R) (ha : a^2=-(2*m*b*c))
    (hb : b^2=-(2*m*c*a)) (hc : c^2=-(2*m*a*b)) :
    (1+8*m^3)*(a*b*c)^2=0 := by
  have e : a^2*b^2*c^2=(-2*m*b*c)*(-2*m*c*a)*(-2*m*a*b) := by
    rw [ha,hb,hc]
    ring
  calc
    _ = a^2*b^2*c^2-(-2*m*b*c)*(-2*m*c*a)*(-2*m*a*b) := by ring
    _ = 0 := sub_eq_zero.mpr e

theorem finalPlane (u v w : R) :
    (u+v+w)^2+(-u+v+w)^2+(-2*v+w)^2 = 2*u^2+6*v^2+3*w^2 := by ring

theorem scalar (u v m : R) :
    6*m^2*(2*u^2+6*v^2) = 3*(2*m*u)^2+(6*m*v)^2 := by ring

end OrbitNet