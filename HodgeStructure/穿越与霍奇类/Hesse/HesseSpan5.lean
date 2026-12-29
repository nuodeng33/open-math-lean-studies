import HesseSpan4

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def direction20 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,5264,-35269,0,0,0,-163606,0,0,-159610,0,0,0,-10920,0,5264,0,0,0,-39024,0,0,0,-55284,-15984,0]

set_option maxHeartbeats 1200000 in
theorem recovers20 (x y z : R) :
    param x y z (direction20 R) = 43680*(x*z^5) := by
  simp [param,direction20,first,d3]
  ring

def direction21 (R : Type) [CommRing R] : Fin 28 → R :=
  ![136,25,0,0,0,13,0,0,0,3,-6,0,0,0,0,0,-6,0,0,0,-32,0,0,0,-24,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers21 (x y z : R) :
    param x y z (direction21 R) = 96*(y^6) := by
  simp [param,direction21,first,d3]
  ring

def direction22 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,56,104,0,0,0,2006,0,0,1700,0,0,0,0,0,56,0,0,0,369,0,0,0,864,1224,0]

set_option maxHeartbeats 1200000 in
theorem recovers22 (x y z : R) :
    param x y z (direction22 R) = 4095*(y^5*z) := by
  simp [param,direction22,first,d3]
  ring

def direction23 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,988,0,0,0,-308,472,0,0,0,0,-308,400,0,0,0,0,0,0,0,0,123,408,0,0,0,288]

set_option maxHeartbeats 1200000 in
theorem recovers23 (x y z : R) :
    param x y z (direction23 R) = 1365*(y^4*z^2) := by
  simp [param,direction23,first,d3]
  ring


end CubicChart
