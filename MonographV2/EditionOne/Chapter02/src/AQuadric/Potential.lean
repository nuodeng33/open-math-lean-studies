module

public import AQuadric.Rows

/-! A-QUADRIC-INFINITY. Coefficients of the radial primitive, grouped by powers of the three free coordinates. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

def rU :=
  d.κ^4*(d.S 11)*d.a + 3*d.κ^4*(d.S 12)*d.b/4 - 9*d.κ^4*(d.S 13)*d.a^2/4 -
    15*d.κ^4*(d.S 14)*d.a*d.b/4 - d.κ^4*(d.S 9)/4 + 21*d.κ^4*d.a^2*d.b/2 - d.κ^3*(d.S 1) -
    7*d.κ^3*(d.S 10)*d.a^3*d.b + d.κ^3*(d.S 10)*d.b^3 + 2*d.κ^3*(d.S 11)*d.a^5 -
    9*d.κ^3*(d.S 11)*d.a^2*d.b^2 + 9*d.κ^3*(d.S 12)*d.a^4*d.b - 5*d.κ^3*(d.S 12)*d.a*d.b^3 -
    2*d.κ^3*(d.S 13)*d.a^6 + 16*d.κ^3*(d.S 13)*d.a^3*d.b^2 - d.κ^3*(d.S 13)*d.b^4 -
    11*d.κ^3*(d.S 14)*d.a^5*d.b + 14*d.κ^3*(d.S 14)*d.a^2*d.b^3 + 2*d.κ^3*(d.S 3)*d.a +
    d.κ^3*(d.S 4)*d.b - 2*d.κ^3*(d.S 5)*d.a^2 - 3*d.κ^3*(d.S 6)*d.a*d.b +
    2*d.κ^3*(d.S 7)*d.a^3 - d.κ^3*(d.S 7)*d.b^2 + 5*d.κ^3*(d.S 8)*d.a^2*d.b -
    2*d.κ^3*(d.S 9)*d.a^4 + 4*d.κ^3*(d.S 9)*d.a*d.b^2 + 13*d.κ^3*d.a^6*d.b -
    30*d.κ^3*d.a^3*d.b^3 + d.κ^3*d.b^5 - d.κ^2*(d.R 11)*(d.S 14) - d.κ^2*(d.R 12)*(d.S 13) +
    d.κ^2*(d.R 12)*d.b - d.κ^2*(d.R 13)*(d.S 12) + d.κ^2*(d.R 13)*(d.S 14)^2 -
    d.κ^2*(d.R 13)*d.a^2 - d.κ^2*(d.R 14)*(d.S 11) + 2*d.κ^2*(d.R 14)*(d.S 13)*(d.S 14) -
    d.κ^2*(d.R 14)*(d.S 14)*d.b - d.κ^2*(d.R 14)*d.a*d.b - d.κ^2*(d.R 15)*(d.S 10) +
    2*d.κ^2*(d.R 15)*(d.S 12)*(d.S 14) + d.κ^2*(d.R 15)*(d.S 13)^2 -
    d.κ^2*(d.R 15)*(d.S 13)*d.b - d.κ^2*(d.R 15)*(d.S 14)^3 + d.κ^2*(d.R 15)*(d.S 14)*d.a^2 +
    d.κ^2*(d.R 9)

def rW :=
  -d.κ^4*(d.S 10)/4 + 3*d.κ^4*(d.S 12)*d.a/4 + 3*d.κ^4*(d.S 13)*d.b/4 -
    3*d.κ^4*(d.S 14)*d.a^2/2 + 5*d.κ^4*d.a^3/2 - 3*d.κ^4*d.b^2/2 - d.κ^3*(d.S 10)*d.a^4 +
    3*d.κ^3*(d.S 10)*d.a*d.b^2 - 4*d.κ^3*(d.S 11)*d.a^3*d.b + d.κ^3*(d.S 11)*d.b^3 +
    d.κ^3*(d.S 12)*d.a^5 - 6*d.κ^3*(d.S 12)*d.a^2*d.b^2 + 5*d.κ^3*(d.S 13)*d.a^4*d.b -
    4*d.κ^3*(d.S 13)*d.a*d.b^3 - d.κ^3*(d.S 14)*d.a^6 + 10*d.κ^3*(d.S 14)*d.a^3*d.b^2 -
    d.κ^3*(d.S 14)*d.b^4 - d.κ^3*(d.S 2) + d.κ^3*(d.S 4)*d.a + d.κ^3*(d.S 5)*d.b -
    d.κ^3*(d.S 6)*d.a^2 - 2*d.κ^3*(d.S 7)*d.a*d.b + d.κ^3*(d.S 8)*d.a^3 -
    d.κ^3*(d.S 8)*d.b^2 + 3*d.κ^3*(d.S 9)*d.a^2*d.b + d.κ^3*d.a^7 - 15*d.κ^3*d.a^4*d.b^2 +
    5*d.κ^3*d.a*d.b^4 + d.κ^2*(d.R 10) - d.κ^2*(d.R 12)*(d.S 14) + d.κ^2*(d.R 12)*d.a -
    d.κ^2*(d.R 13)*(d.S 13) + d.κ^2*(d.R 13)*d.b - d.κ^2*(d.R 14)*(d.S 12) +
    d.κ^2*(d.R 14)*(d.S 14)^2 - d.κ^2*(d.R 14)*(d.S 14)*d.a - d.κ^2*(d.R 15)*(d.S 11) +
    2*d.κ^2*(d.R 15)*(d.S 13)*(d.S 14) - d.κ^2*(d.R 15)*(d.S 13)*d.a -
    d.κ^2*(d.R 15)*(d.S 14)*d.b

def rL :=
  d.κ^4*(d.S 10)*(d.S 13)/4 - d.κ^4*(d.S 10)*d.b/2 - d.κ^4*(d.S 11)*(d.S 14)*d.a +
    3*d.κ^4*(d.S 11)*d.a^2 - 3*d.κ^4*(d.S 12)*(d.S 13)*d.a/4 -
    3*d.κ^4*(d.S 12)*(d.S 14)*d.b/4 + 9*d.κ^4*(d.S 12)*d.a*d.b/2 - 3*d.κ^4*(d.S 13)^2*d.b/4 +
    15*d.κ^4*(d.S 13)*(d.S 14)*d.a^2/4 - 39*d.κ^4*(d.S 13)*d.a^3/4 +
    15*d.κ^4*(d.S 13)*d.b^2/4 + 15*d.κ^4*(d.S 14)^2*d.a*d.b/4 + d.κ^4*(d.S 14)*(d.S 9)/4 -
    111*d.κ^4*(d.S 14)*d.a^2*d.b/4 - d.κ^4*(d.S 7)/4 - d.κ^4*(d.S 9)*d.a/2 +
    44*d.κ^4*d.a^3*d.b - 5*d.κ^4*d.b^3 + d.κ^3*(d.S 1)*(d.S 14) - 4*d.κ^3*(d.S 1)*d.a -
    2*d.κ^3*(d.S 10)^2*d.a*d.b + 3*d.κ^3*(d.S 10)*(d.S 11)*d.a^3 -
    2*d.κ^3*(d.S 10)*(d.S 11)*d.b^2 + 8*d.κ^3*(d.S 10)*(d.S 12)*d.a^2*d.b -
    3*d.κ^3*(d.S 10)*(d.S 13)*d.a^4 + 4*d.κ^3*(d.S 10)*(d.S 13)*d.a*d.b^2 -
    7*d.κ^3*(d.S 10)*(d.S 14)*d.a^3*d.b + d.κ^3*(d.S 10)*(d.S 14)*d.b^3 +
    d.κ^3*(d.S 10)*(d.S 7)*d.a + 2*d.κ^3*(d.S 10)*(d.S 8)*d.b -
    2*d.κ^3*(d.S 10)*(d.S 9)*d.a^2 - 7*d.κ^3*(d.S 10)*d.a^4*d.b +
    6*d.κ^3*(d.S 10)*d.a*d.b^3 + 3*d.κ^3*(d.S 11)^2*d.a^2*d.b -
    3*d.κ^3*(d.S 11)*(d.S 12)*d.a^4 + 6*d.κ^3*(d.S 11)*(d.S 12)*d.a*d.b^2 -
    6*d.κ^3*(d.S 11)*(d.S 13)*d.a^3*d.b + 2*d.κ^3*(d.S 11)*(d.S 13)*d.b^3 +
    d.κ^3*(d.S 11)*(d.S 14)*d.a^5 - 6*d.κ^3*(d.S 11)*(d.S 14)*d.a^2*d.b^2 +
    d.κ^3*(d.S 11)*(d.S 7)*d.b - 3*d.κ^3*(d.S 11)*(d.S 8)*d.a^2 -
    2*d.κ^3*(d.S 11)*(d.S 9)*d.a*d.b + 4*d.κ^3*(d.S 11)*d.a^6 -
    20*d.κ^3*(d.S 11)*d.a^3*d.b^2 - 6*d.κ^3*(d.S 12)^2*d.a^3*d.b +
    3*d.κ^3*(d.S 12)*(d.S 13)*d.a^5 - 9*d.κ^3*(d.S 12)*(d.S 13)*d.a^2*d.b^2 +
    9*d.κ^3*(d.S 12)*(d.S 14)*d.a^4*d.b - d.κ^3*(d.S 12)*(d.S 14)*d.a*d.b^3 -
    d.κ^3*(d.S 12)*(d.S 7)*d.a^2 - 6*d.κ^3*(d.S 12)*(d.S 8)*d.a*d.b +
    2*d.κ^3*(d.S 12)*(d.S 9)*d.a^3 + 10*d.κ^3*(d.S 12)*d.a^5*d.b -
    21*d.κ^3*(d.S 12)*d.a^2*d.b^3 + 3*d.κ^3*(d.S 13)^2*d.a^4*d.b -
    2*d.κ^3*(d.S 13)^2*d.a*d.b^3 - d.κ^3*(d.S 13)*(d.S 14)*d.a^6 +
    5*d.κ^3*(d.S 13)*(d.S 14)*d.a^3*d.b^2 - d.κ^3*(d.S 13)*(d.S 14)*d.b^4 +
    d.κ^3*(d.S 13)*(d.S 2) - d.κ^3*(d.S 13)*(d.S 4)*d.a - d.κ^3*(d.S 13)*(d.S 5)*d.b +
    d.κ^3*(d.S 13)*(d.S 6)*d.a^2 + 3*d.κ^3*(d.S 13)*(d.S 8)*d.a^3 -
    2*d.κ^3*(d.S 13)*(d.S 8)*d.b^2 + d.κ^3*(d.S 13)*(d.S 9)*d.a^2*d.b -
    4*d.κ^3*(d.S 13)*d.a^7 + 38*d.κ^3*(d.S 13)*d.a^4*d.b^2 - 8*d.κ^3*(d.S 13)*d.a*d.b^4 -
    d.κ^3*(d.S 14)^2*d.a^5*d.b - 2*d.κ^3*(d.S 14)^2*d.a^2*d.b^3 -
    2*d.κ^3*(d.S 14)*(d.S 3)*d.a - d.κ^3*(d.S 14)*(d.S 4)*d.b +
    2*d.κ^3*(d.S 14)*(d.S 5)*d.a^2 + 3*d.κ^3*(d.S 14)*(d.S 6)*d.a*d.b -
    d.κ^3*(d.S 14)*(d.S 7)*d.a^3 + 7*d.κ^3*(d.S 14)*(d.S 8)*d.a^2*d.b -
    2*d.κ^3*(d.S 14)*(d.S 9)*d.a*d.b^2 - 24*d.κ^3*(d.S 14)*d.a^6*d.b +
    62*d.κ^3*(d.S 14)*d.a^3*d.b^3 - d.κ^3*(d.S 14)*d.b^5 - 4*d.κ^3*(d.S 2)*d.b +
    7*d.κ^3*(d.S 3)*d.a^2 + 8*d.κ^3*(d.S 4)*d.a*d.b - 7*d.κ^3*(d.S 5)*d.a^3 +
    4*d.κ^3*(d.S 5)*d.b^2 - 15*d.κ^3*(d.S 6)*d.a^2*d.b - d.κ^3*(d.S 7)*(d.S 8) +
    6*d.κ^3*(d.S 7)*d.a^4 - 9*d.κ^3*(d.S 7)*d.a*d.b^2 + 2*d.κ^3*(d.S 8)*(d.S 9)*d.a +
    2*d.κ^3*(d.S 8)*d.a^3*d.b - 5*d.κ^3*(d.S 9)*d.a^5 + 21*d.κ^3*(d.S 9)*d.a^2*d.b^2 +
    30*d.κ^3*d.a^7*d.b - 106*d.κ^3*d.a^4*d.b^3 + 12*d.κ^3*d.a*d.b^5 + 2*d.κ^2*(d.R 10)*d.b +
    d.κ^2*(d.R 11)*(d.S 12) - 2*d.κ^2*(d.R 11)*(d.S 14)*d.a + d.κ^2*(d.R 12)*(d.S 11) -
    3*d.κ^2*(d.R 12)*(d.S 13)*d.a - 3*d.κ^2*(d.R 12)*(d.S 14)*d.b +
    6*d.κ^2*(d.R 12)*d.a*d.b + d.κ^2*(d.R 13)*(d.S 10) - d.κ^2*(d.R 13)*(d.S 12)*(d.S 14) -
    2*d.κ^2*(d.R 13)*(d.S 12)*d.a - 3*d.κ^2*(d.R 13)*(d.S 13)*d.b +
    2*d.κ^2*(d.R 13)*(d.S 14)^2*d.a + d.κ^2*(d.R 13)*(d.S 14)*d.a^2 -
    3*d.κ^2*(d.R 13)*d.a^3 + 3*d.κ^2*(d.R 13)*d.b^2 - d.κ^2*(d.R 14)*(d.S 11)*(d.S 14) -
    2*d.κ^2*(d.R 14)*(d.S 11)*d.a - d.κ^2*(d.R 14)*(d.S 12)*(d.S 13) -
    2*d.κ^2*(d.R 14)*(d.S 12)*d.b + 5*d.κ^2*(d.R 14)*(d.S 13)*(d.S 14)*d.a +
    3*d.κ^2*(d.R 14)*(d.S 14)^2*d.b - 5*d.κ^2*(d.R 14)*(d.S 14)*d.a*d.b +
    d.κ^2*(d.R 14)*(d.S 9) - 3*d.κ^2*(d.R 14)*d.a^2*d.b - d.κ^2*(d.R 15)*(d.S 10)*(d.S 14) -
    d.κ^2*(d.R 15)*(d.S 10)*d.a - d.κ^2*(d.R 15)*(d.S 11)*(d.S 13) -
    d.κ^2*(d.R 15)*(d.S 11)*d.b - d.κ^2*(d.R 15)*(d.S 12)^2 +
    d.κ^2*(d.R 15)*(d.S 12)*(d.S 14)^2 + 4*d.κ^2*(d.R 15)*(d.S 12)*(d.S 14)*d.a -
    d.κ^2*(d.R 15)*(d.S 12)*d.a^2 + 3*d.κ^2*(d.R 15)*(d.S 13)^2*d.a +
    6*d.κ^2*(d.R 15)*(d.S 13)*(d.S 14)*d.b - 8*d.κ^2*(d.R 15)*(d.S 13)*d.a*d.b -
    2*d.κ^2*(d.R 15)*(d.S 14)^3*d.a - d.κ^2*(d.R 15)*(d.S 14)^2*d.a^2 +
    4*d.κ^2*(d.R 15)*(d.S 14)*d.a^3 - 4*d.κ^2*(d.R 15)*(d.S 14)*d.b^2 -
    d.κ^2*(d.R 15)*d.a^4 + 3*d.κ^2*(d.R 15)*d.a*d.b^2 - d.κ^2*(d.R 7) + 2*d.κ^2*(d.R 9)*d.a

def cUU :=
  2*d.κ^2*(d.S 10)*d.b - 3*d.κ^2*(d.S 11)*d.a^2 - 6*d.κ^2*(d.S 12)*d.a*d.b +
    4*d.κ^2*(d.S 13)*d.a^3 - 3*d.κ^2*(d.S 13)*d.b^2 + 12*d.κ^2*(d.S 14)*d.a^2*d.b -
    d.κ^2*(d.S 7) + 2*d.κ^2*(d.S 9)*d.a - 20*d.κ^2*d.a^3*d.b + 4*d.κ^2*d.b^3 - d.κ*(d.R 15)

def cUW :=
  -d.κ^3 + 2*d.κ^2*(d.S 10)*d.a + 2*d.κ^2*(d.S 11)*d.b - 2*d.κ^2*(d.S 12)*d.a^2 -
    4*d.κ^2*(d.S 13)*d.a*d.b + 2*d.κ^2*(d.S 14)*d.a^3 - 2*d.κ^2*(d.S 14)*d.b^2 -
    2*d.κ^2*(d.S 8) - 2*d.κ^2*d.a^4 + 6*d.κ^2*d.a*d.b^2

def cUL :=
  3*d.κ^3*(d.S 13)/4 - 3*d.κ^3*d.b + 8*d.κ^2*(d.S 10)*d.a*d.b - 7*d.κ^2*(d.S 11)*d.a^3 +
    3*d.κ^2*(d.S 11)*d.b^2 - 18*d.κ^2*(d.S 12)*d.a^2*d.b + 9*d.κ^2*(d.S 13)*d.a^4 -
    15*d.κ^2*(d.S 13)*d.a*d.b^2 + 32*d.κ^2*(d.S 14)*d.a^3*d.b - 4*d.κ^2*(d.S 14)*d.b^3 +
    d.κ^2*(d.S 5) - 3*d.κ^2*(d.S 7)*d.a - 2*d.κ^2*(d.S 8)*d.b + 5*d.κ^2*(d.S 9)*d.a^2 -
    50*d.κ^2*d.a^4*d.b + 24*d.κ^2*d.a*d.b^3 + d.κ*(d.R 13) - d.κ*(d.R 15)*(d.S 14) -
    d.κ*(d.R 15)*d.a

def cWL :=
  3*d.κ^3*(d.S 14)/4 - 3*d.κ^3*d.a + 3*d.κ^2*(d.S 10)*d.a^2 + 6*d.κ^2*(d.S 11)*d.a*d.b -
    4*d.κ^2*(d.S 12)*d.a^3 + 3*d.κ^2*(d.S 12)*d.b^2 - 12*d.κ^2*(d.S 13)*d.a^2*d.b +
    5*d.κ^2*(d.S 14)*d.a^4 - 12*d.κ^2*(d.S 14)*d.a*d.b^2 + d.κ^2*(d.S 6) -
    2*d.κ^2*(d.S 8)*d.a - 2*d.κ^2*(d.S 9)*d.b - 6*d.κ^2*d.a^5 + 30*d.κ^2*d.a^2*d.b^2 +
    d.κ*(d.R 14)

def cLL :=
  -3*d.κ^3*(d.S 13)*(d.S 14)/2 + 6*d.κ^3*(d.S 13)*d.a + 6*d.κ^3*(d.S 14)*d.b -
    24*d.κ^3*d.a*d.b - 2*d.κ^2*(d.S 10)*(d.S 11)*d.a - 2*d.κ^2*(d.S 10)*(d.S 12)*d.b +
    3*d.κ^2*(d.S 10)*(d.S 13)*d.a^2 + 2*d.κ^2*(d.S 10)*(d.S 14)*d.a*d.b +
    18*d.κ^2*(d.S 10)*d.a^2*d.b - 2*d.κ^2*(d.S 11)^2*d.b + 5*d.κ^2*(d.S 11)*(d.S 12)*d.a^2 +
    4*d.κ^2*(d.S 11)*(d.S 13)*d.a*d.b - d.κ^2*(d.S 11)*(d.S 14)*d.a^3 +
    5*d.κ^2*(d.S 11)*(d.S 14)*d.b^2 + 2*d.κ^2*(d.S 11)*(d.S 8) - 16*d.κ^2*(d.S 11)*d.a^4 +
    12*d.κ^2*(d.S 11)*d.a*d.b^2 + 6*d.κ^2*(d.S 12)^2*d.a*d.b -
    6*d.κ^2*(d.S 12)*(d.S 13)*d.a^3 - 12*d.κ^2*(d.S 12)*(d.S 14)*d.a^2*d.b +
    d.κ^2*(d.S 12)*(d.S 7) - 2*d.κ^2*(d.S 12)*(d.S 9)*d.a - 28*d.κ^2*(d.S 12)*d.a^3*d.b +
    10*d.κ^2*(d.S 12)*d.b^3 + 3*d.κ^2*(d.S 13)*(d.S 14)*d.a*d.b^2 - d.κ^2*(d.S 13)*(d.S 6) -
    4*d.κ^2*(d.S 13)*(d.S 8)*d.a + 2*d.κ^2*(d.S 13)*(d.S 9)*d.b + 22*d.κ^2*(d.S 13)*d.a^5 -
    72*d.κ^2*(d.S 13)*d.a^2*d.b^2 - 2*d.κ^2*(d.S 14)^2*d.a^3*d.b - 2*d.κ^2*(d.S 14)^2*d.b^3 -
    d.κ^2*(d.S 14)*(d.S 5) + d.κ^2*(d.S 14)*(d.S 7)*d.a - 4*d.κ^2*(d.S 14)*(d.S 8)*d.b -
    d.κ^2*(d.S 14)*(d.S 9)*d.a^2 + 90*d.κ^2*(d.S 14)*d.a^4*d.b -
    46*d.κ^2*(d.S 14)*d.a*d.b^3 - 2*d.κ^2*(d.S 3) + 6*d.κ^2*(d.S 5)*d.a +
    6*d.κ^2*(d.S 6)*d.b - 10*d.κ^2*(d.S 7)*d.a^2 + 4*d.κ^2*(d.S 8)*d.a*d.b +
    14*d.κ^2*(d.S 9)*d.a^3 - 10*d.κ^2*(d.S 9)*d.b^2 - 132*d.κ^2*d.a^5*d.b +
    148*d.κ^2*d.a^2*d.b^3 - d.κ*(d.R 13)*(d.S 14) + 4*d.κ*(d.R 13)*d.a -
    d.κ*(d.R 14)*(d.S 13) + 4*d.κ*(d.R 14)*d.b + d.κ*(d.R 15)*(d.S 12) +
    d.κ*(d.R 15)*(d.S 14)^2 - 5*d.κ*(d.R 15)*(d.S 14)*d.a

def cULW :=
  2*d.κ*(d.S 12) - 4*d.κ*(d.S 14)*d.a + 6*d.κ*d.a^2

def cULL :=
  4*d.κ*(d.S 11)*d.a + 3*d.κ*(d.S 12)*d.b - 9*d.κ*(d.S 13)*d.a^2 - 15*d.κ*(d.S 14)*d.a*d.b -
    d.κ*(d.S 9) + 42*d.κ*d.a^2*d.b

def cWLL :=
  -d.κ*(d.S 10) + 3*d.κ*(d.S 12)*d.a + 3*d.κ*(d.S 13)*d.b - 6*d.κ*(d.S 14)*d.a^2 +
    10*d.κ*d.a^3 - 6*d.κ*d.b^2

def cLLL :=
  d.κ*(d.S 10)*(d.S 13) - 6*d.κ*(d.S 10)*d.b - 2*d.κ*(d.S 11)*(d.S 12) +
    12*d.κ*(d.S 11)*d.a^2 + 3*d.κ*(d.S 12)*(d.S 13)*d.a + 3*d.κ*(d.S 12)*(d.S 14)*d.b +
    6*d.κ*(d.S 12)*d.a*d.b - 3*d.κ*(d.S 13)^2*d.b + 3*d.κ*(d.S 13)*(d.S 14)*d.a^2 -
    29*d.κ*(d.S 13)*d.a^3 + 21*d.κ*(d.S 13)*d.b^2 + 3*d.κ*(d.S 14)^2*d.a*d.b +
    d.κ*(d.S 14)*(d.S 9) - 69*d.κ*(d.S 14)*d.a^2*d.b + d.κ*(d.S 7) - 6*d.κ*(d.S 9)*d.a +
    144*d.κ*d.a^3*d.b - 28*d.κ*d.b^3

def axis := d.κ*(3*d.b-d.S 13)
def mixed := -d.κ*d.D10
def quart (u w l : 𝕜) := l^3*(d.p*w+d.q*u) - d.p*d.q*l^4/2 - 2*l^2*u*w

def cubic (u w l : 𝕜) :=
  d.axis*u^3/3 + d.κ*w^3/3 + d.mixed*u^2*w + d.κ*d.T*l*u^2 +
  d.cULW*l*u*w + d.cULL*l^2*u + d.cWLL*l^2*w + d.cLLL*l^3/3

def quadratic (u w l : 𝕜) :=
  d.cUU*u^2/2 + d.cUW*u*w + d.cUL*u*l + d.cWL*w*l + d.cLL*l^2/2

def linear (u w l : 𝕜) := d.rU*u + d.rW*w + d.rL*l

def potential (u w l : 𝕜) :=
  d.quart u w l + d.cubic u w l + d.quadratic u w l + d.linear u w l

def lagrange := d.potential x.u x.w x.l + x.g*d.E0 x

def du (u w l : 𝕜) :=
  d.q*l^3-2*l^2*w + d.axis*u^2 + 2*d.mixed*u*w + 2*d.κ*d.T*l*u +
  d.cULW*l*w + d.cULL*l^2 + d.cUU*u + d.cUW*w + d.cUL*l + d.rU

def dw (u w l : 𝕜) :=
  d.p*l^3-2*l^2*u + d.κ*w^2 + d.mixed*u^2 + d.cULW*l*u +
  d.cWLL*l^2 + d.cUW*u + d.cWL*l + d.rW

def dl (u w l : 𝕜) :=
  3*l^2*(d.p*w+d.q*u)-2*d.p*d.q*l^3-4*l*u*w + d.κ*d.T*u^2 +
  d.cULW*u*w + 2*d.cULL*l*u + 2*d.cWLL*l*w + d.cLLL*l^2 +
  d.cUL*u + d.cWL*w + d.cLL*l + d.rL

def normal (l : 𝕜) := d.middle-2*d.T*l
def Gu := d.du x.u x.w x.l+2*x.g*x.w
def Gw := d.dw x.u x.w x.l+2*x.g*x.u
def Gl := d.dl x.u x.w x.l+x.g*d.normal x.l

end Input

end
end MultiplicationBudget.AQuadric
