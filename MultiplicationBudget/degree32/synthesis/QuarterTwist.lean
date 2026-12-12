import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MF25.QuarterTwist

/-- Inputs used by the nine upper slots of quarter_jet.forward, indexed
from zero. The substitutions at 13 and 21 are -2*l and -2*j. -/
structure Jet (F : Type*) where
  k : F  -- xs[0]
  c : F  -- xs[1]
  r : F  -- xs[3]
  p : F  -- xs[4]
  α : F  -- xs[5]
  u₁ : F  -- xs[7]
  q : F  -- xs[14]
  l : F  -- xs[15]
  n : F  -- xs[16]
  f : F  -- xs[17]
  s : F  -- xs[18]
  q₂ : F  -- xs[22]
  j : F  -- xs[23]
  m : F  -- xs[24]
  f₂ : F  -- xs[25]
  s₂ : F  -- xs[26]
  h : F  -- xs[29]
  w : F  -- xs[30]

namespace Jet

variable {F : Type*} [Field F] (x : Jet F)

-- Y0[7]
def a : F :=
  x.c + 2*x.p + x.α

-- Y0[6]
def b : F :=
  x.k + 2*x.c*x.p + 2*x.c*x.α + 2*x.r + x.p^2 + x.p*x.α + x.u₁

-- Y1[6]
def u : F :=
  2*x.c*x.l + x.q - 2*x.l*x.p - 3*x.l*x.α + 2*x.n

-- Y1[5]
def v : F :=
  2*x.k*x.l + 2*x.c*x.l*x.p - 2*x.c*x.l*x.α + 2*x.c*x.n + 2*x.q*x.p + 2*x.q*x.α - 2*x.l*x.r
    - 2*x.l*x.p^2 - 4*x.l*x.p*x.α - x.l*x.u₁ + 2*x.n*x.p + x.n*x.α + 2*x.f + x.s

-- Y2[6]
def i : F :=
  2*x.c*x.j + x.q₂ - 2*x.j*x.p - 3*x.j*x.α + 2*x.m

-- Y2[5]
def o : F :=
  2*x.k*x.j + 2*x.c*x.j*x.p - 2*x.c*x.j*x.α + 2*x.c*x.m + 2*x.q₂*x.p + 2*x.q₂*x.α
    - 2*x.j*x.r - 2*x.j*x.p^2 - 4*x.j*x.p*x.α - x.j*x.u₁ + 2*x.m*x.p + x.m*x.α + 2*x.f₂
    + x.s₂

-- Y3[6]
def A : F :=
  -30*x.l*x.j + 3*x.h

-- Y3[5]
def B : F :=
  -22*x.c*x.l*x.j + 2*x.c*x.h + 2*x.q*x.j + 2*x.l*x.q₂ - 32*x.l*x.j*x.p - 12*x.l*x.j*x.α
    - 2*x.l*x.m - 2*x.n*x.j + 4*x.h*x.p + 3*x.h*x.α + 2*x.w

-- Y3[4]
def C : F :=
  -22*x.k*x.l*x.j + 2*x.k*x.h - 24*x.c*x.l*x.j*x.p - 32*x.c*x.l*x.j*x.α + 2*x.c*x.l*x.m
    + 2*x.c*x.n*x.j + 2*x.c*x.h*x.p + 4*x.c*x.h*x.α + 2*x.c*x.w + 2*x.q*x.j*x.p
    - 2*x.q*x.j*x.α + 2*x.q*x.m + 2*x.l*x.q₂*x.p - 2*x.l*x.q₂*x.α - 32*x.l*x.j*x.r
    + 8*x.l*x.j*x.p*x.α - 16*x.l*x.j*x.u₁ - 4*x.l*x.m*x.p - 4*x.l*x.m*x.α - 2*x.l*x.f₂
    - x.l*x.s₂ + 2*x.n*x.q₂ - 4*x.n*x.j*x.p - 4*x.n*x.j*x.α + 2*x.n*x.m - 2*x.f*x.j
    - x.s*x.j + 4*x.h*x.r + x.h*x.p^2 + 2*x.h*x.p*x.α + 2*x.h*x.u₁ + 2*x.w*x.p + x.w*x.α


def N : F := x.n - (x.a - 2*x.p)*x.l - x.u/3
def M : F := x.m - (x.a - 2*x.p)*x.j - x.i/3

def e : F :=
  (120*x.j*x.l + x.A)*(x.c^2 - 2*x.c*x.p - 2*x.p^2) - 36*x.N*x.M
    + (30*x.a*x.c + 240*x.a*x.p - 54*x.a^2 + 12*x.b)*x.l*x.j
    + 6*(x.a - x.c)*(x.l*x.i + x.j*x.u) - 6*(x.l*x.o + x.j*x.v)
    + x.A*(-2*x.c*x.a + 2*x.p*x.a - 3*x.a^2 + 4*x.b)
    + 3*x.B*(x.c + x.a) + 4*x.u*x.i

set_option maxHeartbeats 2000000 in
/-- Recover six times the mixed quartic slot from the eight higher slots. -/
theorem mixed_quartic [CharZero F] : x.e = 6*x.C := by
  unfold e N M A B C a b u v i o
  ring

end Jet

/-- The paired twists multiply to their quadratic norm. -/
theorem twist_norm {R : Type*} [CommRing R] (r s t : R) (ht : t^2 = 2) :
    (r + s*t)*(r - s*t) = r^2 - 2*s^2 := by
  linear_combination -s^2*ht

#print axioms Jet.mixed_quartic
#print axioms twist_norm

end MF25.QuarterTwist
