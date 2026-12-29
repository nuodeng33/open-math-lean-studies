import HesseSpan1

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def direction8 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,-169,0,0,0,84,-46,0,0,0,0,84,-50,0,0,0,0,0,0,0,0,-4,-64,0,0,0,16]

set_option maxHeartbeats 1200000 in
theorem recovers8 (x y z : R) :
    param x y z (direction8 R) = 260*(x^3*y*z^2) := by
  simp [param,direction8,first,d3]
  ring

def direction9 (R : Type) [CommRing R] : Fin 28 → R :=
  ![4,-89,0,0,0,109,0,0,0,-3,-6,0,0,0,0,0,6,0,0,0,28,0,0,0,-36,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers9 (x y z : R) :
    param x y z (direction9 R) = 48*(x^3*z^3) := by
  simp [param,direction9,first,d3]
  ring

def direction10 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,0,4,0,0,0,47,0,0,32,0,0,0,0,0,0,0,0,0,8,0,0,0,16,32,0]

set_option maxHeartbeats 1200000 in
theorem recovers10 (x y z : R) :
    param x y z (direction10 R) = 56*(x^2*y^4) := by
  simp [param,direction10,first,d3]
  ring

def direction11 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,377,0,0,0,-112,1838,0,0,0,0,-112,1280,0,0,0,0,0,0,0,0,612,432,0,0,0,2232]

set_option maxHeartbeats 1200000 in
theorem recovers11 (x y z : R) :
    param x y z (direction11 R) = 8190*(x^2*y^3*z) := by
  simp [param,direction11,first,d3]
  ring


end CubicChart
