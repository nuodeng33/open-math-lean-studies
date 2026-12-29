import HesseSpan3

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def direction16 (R : Type) [CommRing R] : Fin 28 → R :=
  ![2,2,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers16 (x y z : R) :
    param x y z (direction16 R) = 3*(x*y^4*z) := by
  simp [param,direction16,first,d3]
  ring

def direction17 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,0,84,-169,0,0,0,-46,0,0,-50,0,0,0,0,0,84,0,0,0,-64,0,0,0,-4,16,0]

set_option maxHeartbeats 1200000 in
theorem recovers17 (x y z : R) :
    param x y z (direction17 R) = 260*(x*y^3*z^2) := by
  simp [param,direction17,first,d3]
  ring

def direction18 (R : Type) [CommRing R] : Fin 28 → R :=
  ![0,0,-377,0,0,0,112,-1838,0,0,0,0,112,-1826,0,0,0,0,0,0,0,0,-612,-432,0,0,0,-48]

set_option maxHeartbeats 1200000 in
theorem recovers18 (x y z : R) :
    param x y z (direction18 R) = 2184*(x*y^2*z^3) := by
  simp [param,direction18,first,d3]
  ring

def direction19 (R : Type) [CommRing R] : Fin 28 → R :=
  ![-10,23,0,0,0,23,0,0,0,0,0,0,0,0,-4,0,0,0,0,0,-6,0,0,0,-6,0,0,0]

set_option maxHeartbeats 1200000 in
theorem recovers19 (x y z : R) :
    param x y z (direction19 R) = 16*(x*y*z^4) := by
  simp [param,direction19,first,d3]
  ring


end CubicChart
