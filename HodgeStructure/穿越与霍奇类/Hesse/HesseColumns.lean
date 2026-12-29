import HesseSpan6
import Mathlib.Tactic.FinCases

noncomputable section
namespace CubicChart
variable {R : Type} [CommRing R]

def monomials (x y z : R) : Fin 28 → R :=
  ![x^6,x^5*y,x^5*z,x^4*y^2,x^4*y*z,x^4*z^2,x^3*y^3,x^3*y^2*z,x^3*y*z^2,x^3*z^3,x^2*y^4,x^2*y^3*z,x^2*y^2*z^2,x^2*y*z^3,x^2*z^4,x*y^5,x*y^4*z,x*y^3*z^2,x*y^2*z^3,x*y*z^4,x*z^5,y^6,y^5*z,y^4*z^2,y^3*z^3,y^2*z^4,y*z^5,z^6]

def scale (R : Type) [CommRing R] : Fin 28 → R :=
  ![96,32760,4095,56,3,1365,96,8190,260,48,56,8190,12,2184,7280,32760,3,260,2184,16,43680,96,4095,1365,48,7280,43680,192]

def moves (R : Type) [CommRing R] : Fin 28 → Fin 28 → R :=
  ![direction0 R, direction1 R, direction2 R, direction3 R, direction4 R, direction5 R, direction6 R, direction7 R, direction8 R, direction9 R, direction10 R, direction11 R, direction12 R, direction13 R, direction14 R, direction15 R, direction16 R, direction17 R, direction18 R, direction19 R, direction20 R, direction21 R, direction22 R, direction23 R, direction24 R, direction25 R, direction26 R, direction27 R]

set_option maxHeartbeats 1600000 in
theorem columns (x y z : R) (i : Fin 28) :
    evalLin x y z (moves R i) = scale R i * monomials x y z i := by
  fin_cases i
  · exact recovers0 x y z
  · exact recovers1 x y z
  · exact recovers2 x y z
  · exact recovers3 x y z
  · exact recovers4 x y z
  · exact recovers5 x y z
  · exact recovers6 x y z
  · exact recovers7 x y z
  · exact recovers8 x y z
  · exact recovers9 x y z
  · exact recovers10 x y z
  · exact recovers11 x y z
  · exact recovers12 x y z
  · exact recovers13 x y z
  · exact recovers14 x y z
  · exact recovers15 x y z
  · exact recovers16 x y z
  · exact recovers17 x y z
  · exact recovers18 x y z
  · exact recovers19 x y z
  · exact recovers20 x y z
  · exact recovers21 x y z
  · exact recovers22 x y z
  · exact recovers23 x y z
  · exact recovers24 x y z
  · exact recovers25 x y z
  · exact recovers26 x y z
  · exact recovers27 x y z

set_option maxHeartbeats 1400000 in
theorem scaleNe [CharZero R] (i : Fin 28) : scale R i ≠ 0 := by
  fin_cases i <;> norm_num [scale]


end CubicChart
