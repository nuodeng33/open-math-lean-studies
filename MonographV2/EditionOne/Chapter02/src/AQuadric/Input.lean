module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! A-QUADRIC-INFINITY. The coefficient recurrences of a-shift-high, with all target labels left arbitrary. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

structure Input (𝕜 : Type*) where
  κ : 𝕜
  a : 𝕜
  b : 𝕜
  S : ℕ → 𝕜
  R : ℕ → 𝕜

namespace Input
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜)

def p := d.S 14 - 4*d.a
def q := d.S 13 - 4*d.b

def D3 :=
  -(d.S 10)*d.b + (d.S 11)*d.a^2 + 2*(d.S 12)*d.a*d.b - (d.S 13)*d.a^3 + (d.S 13)*d.b^2 -
    3*(d.S 14)*d.a^2*d.b + (d.S 7) - (d.S 9)*d.a + 4*d.a^3*d.b - d.b^3

def D5 :=
  -(d.S 11)*d.a - (d.S 12)*d.b + (d.S 13)*d.a^2 + 2*(d.S 14)*d.a*d.b + (d.S 9) - 3*d.a^2*d.b

def D6 :=
  (d.S 10) - (d.S 12)*d.a - (d.S 13)*d.b + (d.S 14)*d.a^2 - d.a^3 + d.b^2

def D7 :=
  (d.S 11) - (d.S 13)*d.a - (d.S 14)*d.b + 2*d.a*d.b

def D8 :=
  (d.S 12) - (d.S 14)*d.a + d.a^2

def D9 :=
  (d.S 13) - d.b

def D10 :=
  (d.S 14) - d.a

def Z3 :=
  (d.S 11) - 2*(d.S 13)*d.a - 2*(d.S 14)*d.b + 6*d.a*d.b

def Z5 :=
  (d.S 13) - 2*d.b

def Z6 :=
  (d.S 14) - 2*d.a

def T :=
  (d.S 11) - 3*(d.S 13)*d.a - 3*(d.S 14)*d.b + 12*d.a*d.b

def B :=
  -2*(d.S 10)*d.b + 3*(d.S 11)*d.a^2 + 6*(d.S 12)*d.a*d.b - 4*(d.S 13)*d.a^3 +
    3*(d.S 13)*d.b^2 - 12*(d.S 14)*d.a^2*d.b + (d.S 7) - 2*(d.S 9)*d.a + 20*d.a^3*d.b -
    4*d.b^3

def M :=
  -3*(d.S 10)*d.a^2*d.b + (d.S 11)*d.a^4 - 3*(d.S 11)*d.a*d.b^2 + 4*(d.S 12)*d.a^3*d.b -
    (d.S 12)*d.b^3 - (d.S 13)*d.a^5 + 6*(d.S 13)*d.a^2*d.b^2 - 5*(d.S 14)*d.a^4*d.b +
    4*(d.S 14)*d.a*d.b^3 + (d.S 3) - (d.S 5)*d.a - (d.S 6)*d.b + (d.S 7)*d.a^2 +
    2*(d.S 8)*d.a*d.b - (d.S 9)*d.a^3 + (d.S 9)*d.b^2 + 6*d.a^5*d.b - 10*d.a^2*d.b^3

def A :=
  (d.R 11) - (d.R 13)*(d.S 14) + (d.R 13)*d.a - (d.R 14)*(d.S 13) + (d.R 14)*d.b -
    (d.R 15)*(d.S 12) + (d.R 15)*(d.S 14)^2 - (d.R 15)*(d.S 14)*d.a

def middle := d.κ*d.B + d.R 15
def offset := d.T*d.κ^3/4 + d.κ^2*d.M - d.κ*d.A
def disc := d.middle^2 - 4*d.T*d.offset
def conic (l : 𝕜) := d.T*l^2 - d.middle*l + d.offset
def constraint (u w l : 𝕜) := 2*u*w - d.conic l
def L (l : 𝕜) := d.T*l - d.κ*d.B/2 - d.R 15/2

end Input

end
end MultiplicationBudget.AQuadric
