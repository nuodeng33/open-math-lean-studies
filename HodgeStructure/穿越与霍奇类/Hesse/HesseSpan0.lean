import HesseLinear

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def direction0 (R : Type) [CommRing R] : Fin 28 → R :=
  ![136,13,0,0,0,25,0,0,0,3,-6,0,0,0,0,0,-6,0,0,0,-24,0,0,0,-32,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers0 (x y z : R) :
    param x y z (direction0 R) = 96*(x^6) := by
  simp [param,direction0,first,d3]
  ring

def direction1 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,-3584,9724,0,0,0,31321,0,0,22240,0,0,0,0,0,-3584,0,0,0,9144,0,0,0,10224,19944,0]

set_option maxHeartbeats 1200000 in
theorem recovers1 (x y z : R) :
    param x y z (direction1 R) = 32760*(x^5*y) := by
  simp [param,direction1,first,d3]
  ring

def direction2 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,104,0,0,0,56,2006,0,0,0,0,56,1700,0,0,0,0,0,0,0,0,864,369,0,0,0,1224]

set_option maxHeartbeats 1200000 in
theorem recovers2 (x y z : R) :
    param x y z (direction2 R) = 4095*(x^5*z) := by
  simp [param,direction2,first,d3]
  ring

def direction3 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,4,0,0,0,0,47,0,0,0,0,0,32,0,0,0,0,0,0,0,0,16,8,0,0,0,32]

set_option maxHeartbeats 1200000 in
theorem recovers3 (x y z : R) :
    param x y z (direction3 R) = 56*(x^4*y^2) := by
  simp [param,direction3,first,d3]
  ring


end CubicChart
