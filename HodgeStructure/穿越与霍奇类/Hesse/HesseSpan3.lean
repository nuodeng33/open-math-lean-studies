import HesseSpan2

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def direction12 (R : Type) [CommRing R] : Fin 28 → R :=
  ![2,5,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,-2,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers12 (x y z : R) :
    param x y z (direction12 R) = 12*(x^2*y^2*z^2) := by
  simp [param,direction12,first,d3]
  ring

def direction13 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,112,-377,0,0,0,-1838,0,0,-1826,0,0,0,0,0,112,0,0,0,-432,0,0,0,-612,-48,0]

set_option maxHeartbeats 1200000 in
theorem recovers13 (x y z : R) :
    param x y z (direction13 R) = 2184*(x^2*y*z^3) := by
  simp [param,direction13,first,d3]
  ring

def direction14 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,-20631,0,0,0,9996,-10674,0,0,0,0,8176,-10110,0,0,0,0,0,0,0,0,-2556,-8656,0,0,0,-2256]

set_option maxHeartbeats 1200000 in
theorem recovers14 (x y z : R) :
    param x y z (direction14 R) = 7280*(x^2*z^4) := by
  simp [param,direction14,first,d3]
  ring

def direction15 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,9724,0,0,0,-3584,31321,0,0,0,0,-3584,22240,0,0,0,0,0,0,0,0,10224,9144,0,0,0,19944]

set_option maxHeartbeats 1200000 in
theorem recovers15 (x y z : R) :
    param x y z (direction15 R) = 32760*(x*y^5) := by
  simp [param,direction15,first,d3]
  ring


end CubicChart
