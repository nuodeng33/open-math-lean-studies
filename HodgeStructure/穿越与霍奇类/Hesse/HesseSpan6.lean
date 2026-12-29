import HesseSpan5

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def direction24 (R : Type) [CommRing R] : Fin 28 → R :=
  ![4,109,0,0,0,-89,0,0,0,-3,6,0,0,0,0,0,-6,0,0,0,-36,0,0,0,28,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers24 (x y z : R) :
    param x y z (direction24 R) = 48*(y^3*z^3) := by
  simp [param,direction24,first,d3]
  ring

def direction25 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,9996,-20631,0,0,0,-10674,0,0,-10110,0,0,0,0,0,8176,0,0,0,-8656,0,0,0,-2556,-2256,0]

set_option maxHeartbeats 1200000 in
theorem recovers25 (x y z : R) :
    param x y z (direction25 R) = 7280*(y^2*z^4) := by
  simp [param,direction25,first,d3]
  ring

def direction26 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,-35269,0,0,0,5264,-163606,0,0,0,0,5264,-159610,0,0,0,0,-10920,0,0,0,-55284,-39024,0,0,0,-15984]

set_option maxHeartbeats 1200000 in
theorem recovers26 (x y z : R) :
    param x y z (direction26 R) = 43680*(y*z^5) := by
  simp [param,direction26,first,d3]
  ring

def direction27 (R : Type) [CommRing R] : Fin 28 → R :=
  ![-542,1093,0,0,0,1093,0,0,0,24,0,0,0,0,-204,0,0,0,0,-48,-274,0,0,0,-274,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers27 (x y z : R) :
    param x y z (direction27 R) = 192*(z^6) := by
  simp [param,direction27,first,d3]
  ring


end CubicChart
