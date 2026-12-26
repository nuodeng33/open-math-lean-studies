module

public import AQuadric.Input

/-! A-QUADRIC-INFINITY. Register coefficients before division by the nonzero leading square. Index numbers are ordinary powers of X. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

structure Point (𝕜 : Type*) where
  u : 𝕜
  w : 𝕜
  l : 𝕜
  g : 𝕜

namespace Input
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)

def F12 :=
  d.κ

def F10 :=
  (d.κ*d.D10)

def F9 :=
  (d.κ*d.D9)

def F8 :=
  (d.κ*d.D8 - x.l)

def F7 :=
  (d.κ*d.D7)

def F6 :=
  (d.κ*d.D6-x.l*d.Z6+x.u)

def F5 :=
  (d.κ*d.D5-x.l*d.Z5+x.w)

def F3 :=
  (d.κ*d.D3-x.l*d.Z3+d.L x.l+d.b*x.u+d.a*x.w)

def J8 :=
  (d.F12)^2

def J6 :=
  2*(d.F10)*(d.F12) - ((d.J8)*(d.S 14))

def J5 :=
  2*(d.F9)*(d.F12) - ((d.J8)*(d.S 13))

def J4 :=
  (d.F10)^2 + 2*(d.F8 x)*(d.F12) - ((d.J8)*(d.S 12) + (d.J6)*(d.S 14))

def J3 :=
  2*(d.F9)*(d.F10) + 2*(d.F7)*(d.F12) - ((d.J8)*(d.S 11) + (d.J6)*(d.S 13) + (d.J5)*(d.S 14))

def J2 :=
  (d.F9)^2 +
    2*(d.F8 x)*(d.F10) +
    2*(d.F6 x)*(d.F12) - ((d.J8)*(d.S 10) +
    (d.J6)*(d.S 12) +
    (d.J5)*(d.S 13) +
    (d.J4 x)*(d.S 14))

def J1 :=
  2*(d.F8 x)*(d.F9) +
    2*(d.F7)*(d.F10) +
    2*(d.F5 x)*(d.F12) - ((d.J8)*(d.S 9) +
    (d.J6)*(d.S 11) +
    (d.J5)*(d.S 12) +
    (d.J4 x)*(d.S 13) +
    (d.J3)*(d.S 14))

def J0 :=
  (d.F8 x)^2 +
    2*(d.F7)*(d.F9) +
    2*(d.F6 x)*(d.F10) - ((d.J8)*(d.S 8) +
    (d.J6)*(d.S 10) +
    (d.J5)*(d.S 11) +
    (d.J4 x)*(d.S 12) +
    (d.J3)*(d.S 13) +
    (d.J2 x)*(d.S 14))

def Q2 :=
  d.a*x.g +
    d.κ^3*(d.S 14 - 4*d.a)/8 -
    (((d.F7)^2 +
    2*(d.F6 x)*(d.F8 x) +
    2*(d.F5 x)*(d.F9)) - ((d.J8)*(d.S 6) +
    (d.J6)*(d.S 8) +
    (d.J5)*(d.S 9) +
    (d.J4 x)*(d.S 10) +
    (d.J3)*(d.S 11) +
    (d.J2 x)*(d.S 12) +
    (d.J1 x)*(d.S 13) +
    (d.J0 x)*(d.S 14)))/2 - d.κ*d.R 14/2

def Q1 :=
  d.b*x.g +
    d.κ^3*(d.S 13 - 4*d.b)/8 -
    ((2*(d.F6 x)*(d.F7) +
    2*(d.F5 x)*(d.F8 x) +
    2*(d.F3 x)*(d.F10)) - ((d.J8)*(d.S 5) +
    (d.J6)*(d.S 7) +
    (d.J5)*(d.S 8) +
    (d.J4 x)*(d.S 9) +
    (d.J3)*(d.S 10) +
    (d.J2 x)*(d.S 11) +
    (d.J1 x)*(d.S 12) +
    (d.J0 x)*(d.S 13)))/2 - d.κ*d.R 13/2

def r12 :=
  d.κ^3*d.R 12 -
    2*d.κ^2*((d.S 4)*((d.J8)/2) +
    (d.S 6)*((d.J6)/2) +
    (d.S 7)*((d.J5)/2) +
    (d.S 8)*((d.J4 x)/2) +
    (d.S 9)*((d.J3)/2) +
    (d.S 10)*((d.J2 x)/2) +
    (d.S 11)*((d.J1 x)/2) +
    (d.S 12)*((d.J0 x)/2+x.g-d.κ^3/8)) -
    d.κ*(((d.J6)/2)^2 + 2*((d.J4 x)/2)*((d.J8)/2)) +
    ((d.κ*(d.F6 x))^2 +
    2*(d.κ*(d.F5 x))*(d.κ*(d.F7)) +
    2*(d.κ*(d.F3 x))*(d.κ*(d.F9)) +
    2*x.g*(d.κ*(d.F8 x)) +
    2*(d.Q2 x)*(d.κ*(d.F10)))

def r11 :=
  d.κ^3*d.R 11 -
    2*d.κ^2*((d.S 3)*((d.J8)/2) +
    (d.S 5)*((d.J6)/2) +
    (d.S 6)*((d.J5)/2) +
    (d.S 7)*((d.J4 x)/2) +
    (d.S 8)*((d.J3)/2) +
    (d.S 9)*((d.J2 x)/2) +
    (d.S 10)*((d.J1 x)/2) +
    (d.S 11)*((d.J0 x)/2+x.g-d.κ^3/8)) -
    d.κ*(2*((d.J5)/2)*((d.J6)/2) + 2*((d.J3)/2)*((d.J8)/2)) +
    (2*(d.κ*(d.F5 x))*(d.κ*(d.F6 x)) +
    2*(d.κ*(d.F3 x))*(d.κ*(d.F8 x)) +
    2*x.g*(d.κ*(d.F7)) +
    2*(d.Q2 x)*(d.κ*(d.F9)) +
    2*(d.Q1 x)*(d.κ*(d.F10)))

def r10 :=
  d.κ^3*d.R 10 -
    2*d.κ^2*((d.S 2)*((d.J8)/2) +
    (d.S 4)*((d.J6)/2) +
    (d.S 5)*((d.J5)/2) +
    (d.S 6)*((d.J4 x)/2) +
    (d.S 7)*((d.J3)/2) +
    (d.S 8)*((d.J2 x)/2) +
    (d.S 9)*((d.J1 x)/2) +
    (d.S 10)*((d.J0 x)/2+x.g-d.κ^3/8)) -
    d.κ*(((d.J5)/2)^2 + 2*((d.J4 x)/2)*((d.J6)/2) + 2*((d.J2 x)/2)*((d.J8)/2)) +
    ((d.κ*(d.F5 x))^2 +
    2*(d.κ*(d.F3 x))*(d.κ*(d.F7)) +
    2*x.g*(d.κ*(d.F6 x)) +
    2*(d.Q2 x)*(d.κ*(d.F8 x)) +
    2*(d.Q1 x)*(d.κ*(d.F9)))

def r9 :=
  d.κ^3*d.R 9 -
    2*d.κ^2*((d.S 1)*((d.J8)/2) +
    (d.S 3)*((d.J6)/2) +
    (d.S 4)*((d.J5)/2) +
    (d.S 5)*((d.J4 x)/2) +
    (d.S 6)*((d.J3)/2) +
    (d.S 7)*((d.J2 x)/2) +
    (d.S 8)*((d.J1 x)/2) +
    (d.S 9)*((d.J0 x)/2+x.g-d.κ^3/8)) -
    d.κ*(2*((d.J4 x)/2)*((d.J5)/2) + 2*((d.J3)/2)*((d.J6)/2) + 2*((d.J1 x)/2)*((d.J8)/2)) +
    (2*(d.κ*(d.F3 x))*(d.κ*(d.F6 x)) + 2*x.g*(d.κ*(d.F5 x)) + 2*(d.Q2 x)*(d.κ*(d.F7)) + 2*(d.Q1 x)*(d.κ*(d.F8 x)))

def r7 :=
  d.κ^3*d.R 7 -
    2*d.κ^2*((d.S 1)*((d.J6)/2) +
    (d.S 2)*((d.J5)/2) +
    (d.S 3)*((d.J4 x)/2) +
    (d.S 4)*((d.J3)/2) +
    (d.S 5)*((d.J2 x)/2) +
    (d.S 6)*((d.J1 x)/2) +
    (d.S 7)*((d.J0 x)/2+x.g-d.κ^3/8)) -
    d.κ*(2*((d.J3)/2)*((d.J4 x)/2) + 2*((d.J2 x)/2)*((d.J5)/2) + 2*((d.J1 x)/2)*((d.J6)/2)) +
    (2*(d.κ*(d.F3 x))*x.g + 2*(d.Q2 x)*(d.κ*(d.F5 x)) + 2*(d.Q1 x)*(d.κ*(d.F6 x)))

def E0 := d.constraint x.u x.w x.l
def E1 := (d.r10 x - d.D10*d.r12 x) / d.κ
def E2 := (d.r9 x - d.D9*d.r12 x) / d.κ
def E3 := (d.r7 x - d.D7*d.r12 x) / d.κ - 2*d.b*d.E1 x - 2*d.a*d.E2 x

def High := d.E0 x = 0 ∧ d.E1 x = 0 ∧ d.E2 x = 0 ∧ d.E3 x = 0
end Input

end
end MultiplicationBudget.AQuadric
