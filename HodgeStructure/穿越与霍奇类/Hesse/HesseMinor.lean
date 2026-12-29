import HesseInverse

noncomputable section
namespace CubicChart

variable {R : Type} [CommRing R]

def d2 (x y z k : R) := x*y - (k*z)^2

def j (x y z k : R) := k*x^2 - k^2*y*z

def cross (x y z k a b c : R) : R :=
    d2 x y z k * c - k*y*(y*a-k*z*b) - k*x*(x*b-k*z*a)

def d124 (x y z k a b d : R) : R :=
    d2 x y z k * d - y*a^2 + 2*k*z*a*b - x*b^2

theorem minor23 (x y z k : R) :
    x * d3 x y z k = d2 x y z k * (x*z - (k*y)^2) - j x y z k ^2 := by
  unfold d3 d2 j
  ring

set_option maxHeartbeats 800000 in
theorem minor34 (x y z k a b c d : R) :
    d2 x y z k * (matrix x y z k a b c d).det =
        d3 x y z k * d124 x y z k a b d - cross x y z k a b c ^2 := by
  rw [determinant]
  unfold d124 cross form d2 d3
  ring

theorem conicPoint (u v k : R) :
    d2 (k*u^2) (k*v^2) (u*v) k = 0 := by
  unfold d2
  ring

theorem cubicContact (u v k : R) :
    d3 (k*u^2) (k*v^2) (u*v) k = -(k^5) * (u^3-v^3)^2 := by
  unfold d3
  ring

theorem onCubic (x y z k a b c d s : R)
    (hc : d3 x y z k = 0) (hs : s*s = (matrix x y z k a b c d).det) :
    d2 x y z k * s^2 = -cross x y z k a b c ^2 := by
  rw [pow_two s, hs, minor34,hc,zero_mul,zero_sub]

theorem onConic (x y z k : R) (hc : d2 x y z k = 0) :
    x * d3 x y z k = - j x y z k ^2 := by
  rw [minor23,hc,zero_mul,zero_sub]

theorem onLine (y z k : R) : d2 0 y z k = -(k*z)^2 := by
  rw [d2,zero_mul,zero_sub]


end CubicChart
