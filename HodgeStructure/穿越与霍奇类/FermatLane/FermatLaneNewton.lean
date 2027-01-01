import FermatLaneCost

namespace FermatLane

variable {R : Type*} [CommRing R]

def p1 (a : R) := a
def p2 (a b : R) := a * p1 a - 2*b
def p3 (a b c : R) := a*p2 a b - b*p1 a + 3*c
def p4 (a b c t : R) := a*p3 a b c - b*p2 a b + c*p1 a - 4*t
def p5 (a b c t : R) := a*p4 a b c t - b*p3 a b c + c*p2 a b - t*p1 a + 5
def p6 (a b c t : R) :=
  a*p5 a b c t - b*p4 a b c t + c*p3 a b c - t*p2 a b + p1 a
def p7 (a b c t : R) :=
  a*p6 a b c t - b*p5 a b c t + c*p4 a b c t - t*p3 a b c + p2 a b
def p8 (a b c t : R) :=
  a*p7 a b c t - b*p6 a b c t + c*p5 a b c t - t*p4 a b c t + p3 a b c
def p9 (a b c t : R) :=
  a*p8 a b c t - b*p7 a b c t + c*p6 a b c t - t*p5 a b c t + p4 a b c t
def p10 (a b c t : R) :=
  a*p9 a b c t - b*p8 a b c t + c*p7 a b c t - t*p6 a b c t + p5 a b c t
def p11 (a b c t : R) :=
  a*p10 a b c t - b*p9 a b c t + c*p8 a b c t - t*p7 a b c t + p6 a b c t

def co0 (a b c : R) :=
    11*c^2
    - 11*b*c^3
    - 11*b^3
    + 11*b^4*c
    + 11*a
    - 66*a*b*c
    + 66*a*b^2*c^2
    - 11*a*b^5
    + 22*a^2*c^3
    + 66*a^2*b^2
    - 110*a^2*b^3*c
    + 44*a^3*c
    - 110*a^3*b*c^2
    + 55*a^3*b^4
    - 55*a^4*b
    + 165*a^4*b^2*c
    + 33*a^5*c^2
    - 77*a^5*b^3
    + 11*a^6
    - 77*a^6*b*c
    + 44*a^7*b^2
    + 11*a^8*c
    - 11*a^9*b
    + 1*a^11

def co1 (a b c : R) :=
    22*b
    - 33*b^2*c
    - 33*a*c^2
    + 44*a*b^3
    - 33*a^2
    + 132*a^2*b*c
    - 110*a^3*b^2
    - 55*a^4*c
    + 66*a^5*b
    - 11*a^7

def co2 (a b c : R) :=
    11*c
    - 33*a*b
    + 22*a^3

set_option maxHeartbeats 1800000 in
theorem newton (a b c t : R) : p11 a b c t =
    co2 a b c * t^2 + co1 a b c * t + co0 a b c := by
  unfold p11 p10 p9 p8 p7 p6 p5 p4 p3 p2 p1 co2 co1 co0
  ring

end FermatLane
