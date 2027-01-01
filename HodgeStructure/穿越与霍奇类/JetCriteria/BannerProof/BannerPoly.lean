import Mathlib.Tactic.Ring

namespace BannerPoly

def large (z : Int) : Int :=
  z^12 - 3*z^10 - 2*z^9 + 2*z^7 + 20*z^6 + 6*z^5 - 54*z^3 - 243*z^2 + 729

def homogenized (v z : Int) : Int :=
  v^6 - 21*v^4*z^2 - 2*v^3*z^3 + 117*v^2*z^4 + 20*v*z^5 - 88*z^6

theorem formula (z : Int) : large z = homogenized (z^2+3) z := by
  unfold large homogenized; ring

variable {R : Type*} [CommRing R]

theorem syzygy (a b c d u v : R) :
    u * (a*u^2 + b*u*v) - v * (-(c*u*v+d*v^2)) =
      a*u^3+b*u^2*v+c*u*v^2+d*v^3 := by ring

theorem square (a b c d u v z : R)
    (h : z*v=a*u^2+b*u*v)
    (k : z*u=-(c*u*v+d*v^2)) :
    (z^2 + a*c*u^2 + (a*d+b*c)*u*v + b*d*v^2)*(u*v)=0 := by
  calc
    _ = (z*v)*(z*u)+(a*c*u^2+(a*d+b*c)*u*v+b*d*v^2)*(u*v) := by ring
    _ = 0 := by rw [h,k]; ring

theorem both (a b c d u v z : R)
    (h : z*v=a*u^2+b*u*v)
    (k : z*u=-(c*u*v+d*v^2)) :
    (a*u^3+b*u^2*v+c*u*v^2+d*v^3=0) ∧
    (z^2 + a*c*u^2 + (a*d+b*c)*u*v + b*d*v^2)*(u*v)=0 := by
  refine ⟨?_,square a b c d u v z h k⟩
  rw [←syzygy a b c d u v, ←h, ←k]; ring

end BannerPoly