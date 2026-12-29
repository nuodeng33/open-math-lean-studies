import HesseSpan0

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def direction4 (R : Type) [CommRing R] : Fin 28 → R :=
  ![2,-1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers4 (x y z : R) :
    param x y z (direction4 R) = 3*(x^4*y*z) := by
  simp [param,direction4,first,d3]
  ring

def direction5 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,-308,988,0,0,0,472,0,0,400,0,0,0,0,0,-308,0,0,0,408,0,0,0,123,288,0]

set_option maxHeartbeats 1200000 in
theorem recovers5 (x y z : R) :
    param x y z (direction5 R) = 1365*(x^4*z^2) := by
  simp [param,direction5,first,d3]
  ring

def direction6 (R : Type) [CommRing R] : Fin 28 → R :=
  ![128,29,0,0,0,29,0,0,0,3,-6,0,0,0,0,0,-6,0,0,0,-32,0,0,0,-32,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers6 (x y z : R) :
    param x y z (direction6 R) = 96*(x^3*y^3) := by
  simp [param,direction6,first,d3]
  ring

def direction7 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,-112,377,0,0,0,1838,0,0,1280,0,0,0,0,0,-112,0,0,0,432,0,0,0,612,2232,0]

set_option maxHeartbeats 1200000 in
theorem recovers7 (x y z : R) :
    param x y z (direction7 R) = 8190*(x^3*y^2*z) := by
  simp [param,direction7,first,d3]
  ring


end CubicChart
