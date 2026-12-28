module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Ring.Divisibility.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# The four high equations in chart A

This file compares statements from Chapter 2 of the second edition of
*Structural Competition in Computation* by Minrui Xu and Zemao Wang.
The first three labels specify the leading parameter and the two quartic
coefficients. There is a dense open set within the positive half-space.
For every triple in that set one principal open of the remaining 31 labels
works simultaneously for the count and all the stated real conclusions.
The multiplier is counted in the four-variable system. The affine stationary
count uses only the first three variables.

The same nonzero rational polynomial certifies all the open-set conclusions
and the sharp negative-discriminant example. It is existentially bound so
that the statement can be audited independently of a chosen elimination
algorithm. Each signed sample uses one bijection onto the entire stationary
set for both sums. The pair result uses simultaneous readouts, with the
degree restrictions imposed before taking the closure. No claim of a
solution to the three remaining low rows is made.

Several source files are presented together here. The local AtLeastTwo
proofs use the usual natural-number instance. Their names preserve the
individual Lean modules' numeral proofs under exact comparison.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000

namespace MultiplicationBudget.FixedA
open MvPolynomial Set
variable {τ : Type} [Fintype τ]
/-- Prescribed values of κ, a, b in that order. -/
abbrev Triple := Fin 3 → ℝ
/-- Principal open restricted to positive κ. -/
def Good (G : MvPolynomial (Fin 3) ℝ) : Set Triple :=
  {x | eval x G ≠ 0} ∩ {x | 0 < x 0}
/-- Nonempty open set dense relative to the positive half-space. -/
def General (G : MvPolynomial (Fin 3) ℝ) : Prop :=
  G ≠ 0 ∧ IsOpen (Good G) ∧ {x : Triple | 0 < x 0} ⊆ closure (Good G) ∧ (Good G).Nonempty
end MultiplicationBudget.FixedA
namespace MultiplicationBudget.AQuadric
@[local instance 2000] theorem Input.D3._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem Input.D3._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
@[local instance 2000] theorem Input.p._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2000] theorem Input.M._proof_1 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
@[local instance 2000] theorem Input.Z3._proof_1 : Nat.AtLeastTwo (5 + 1) := Nat.instAtLeastTwoHAddOfNat 5
@[local instance 2000] theorem Input.M._proof_2 : Nat.AtLeastTwo (9 + 1) := Nat.instAtLeastTwoHAddOfNat 9
@[local instance 2000] theorem Input.T._proof_1 : Nat.AtLeastTwo (11 + 1) := Nat.instAtLeastTwoHAddOfNat 11
@[local instance 2000] theorem Input.B._proof_1 : Nat.AtLeastTwo (19 + 1) := Nat.instAtLeastTwoHAddOfNat 19
/-- The labels of the system. Only the first 15 entries of S and first 16 entries of R occur. -/
structure Input (𝕜 : Type*) where
  κ : 𝕜
  a : 𝕜
  b : 𝕜
  S : ℕ → 𝕜
  R : ℕ → 𝕜
end MultiplicationBudget.AQuadric
namespace MultiplicationBudget.AQuadric.Input
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜)
attribute [local instance 2000] D3._proof_1
attribute [local instance 2000] D3._proof_2
attribute [local instance 2000] p._proof_1
attribute [local instance 2000] M._proof_1
attribute [local instance 2000] Z3._proof_1
attribute [local instance 2000] M._proof_2
attribute [local instance 2000] T._proof_1
attribute [local instance 2000] B._proof_1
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
/-- Quadratic coefficient in the equation for the constraint. -/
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
/-- The discriminant that separates the two real index formulas. -/
def disc := d.middle^2 - 4*d.T*d.offset
def conic (l : 𝕜) := d.T*l^2 - d.middle*l + d.offset
def constraint (u w l : 𝕜) := 2*u*w - d.conic l
def L (l : 𝕜) := d.T*l - d.κ*d.B/2 - d.R 15/2
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric
@[local instance 2000] theorem Input.J6._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem Input.Q2._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2000] theorem Input.Q2._proof_2 : Nat.AtLeastTwo (7 + 1) := Nat.instAtLeastTwoHAddOfNat 7
/-- Three stationary coordinates and their Lagrange multiplier. -/
structure Point (𝕜 : Type*) where
  u : 𝕜
  w : 𝕜
  l : 𝕜
  g : 𝕜
end MultiplicationBudget.AQuadric
namespace MultiplicationBudget.AQuadric.Input
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)
attribute [local instance 2000] J6._proof_1
attribute [local instance 2000] Q2._proof_1
attribute [local instance 2000] Q2._proof_2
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
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric.Input
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)
@[local instance 2000] theorem rU._proof_6 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem rU._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
@[local instance 2000] theorem rU._proof_2 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3
@[local instance 2000] theorem rU._proof_8 : Nat.AtLeastTwo (4 + 1) := Nat.instAtLeastTwoHAddOfNat 4
@[local instance 2000] theorem rW._proof_1 : Nat.AtLeastTwo (5 + 1) := Nat.instAtLeastTwoHAddOfNat 5
@[local instance 2000] theorem rU._proof_7 : Nat.AtLeastTwo (6 + 1) := Nat.instAtLeastTwoHAddOfNat 6
@[local instance 2000] theorem rL._proof_4 : Nat.AtLeastTwo (7 + 1) := Nat.instAtLeastTwoHAddOfNat 7
@[local instance 2000] theorem rU._proof_3 : Nat.AtLeastTwo (8 + 1) := Nat.instAtLeastTwoHAddOfNat 8
@[local instance 2000] theorem rW._proof_2 : Nat.AtLeastTwo (9 + 1) := Nat.instAtLeastTwoHAddOfNat 9
@[local instance 2000] theorem rU._proof_10 : Nat.AtLeastTwo (10 + 1) := Nat.instAtLeastTwoHAddOfNat 10
@[local instance 2000] theorem rL._proof_10 : Nat.AtLeastTwo (11 + 1) := Nat.instAtLeastTwoHAddOfNat 11
@[local instance 2000] theorem rU._proof_12 : Nat.AtLeastTwo (12 + 1) := Nat.instAtLeastTwoHAddOfNat 12
@[local instance 2000] theorem rU._proof_11 : Nat.AtLeastTwo (13 + 1) := Nat.instAtLeastTwoHAddOfNat 13
@[local instance 2000] theorem rU._proof_4 : Nat.AtLeastTwo (14 + 1) := Nat.instAtLeastTwoHAddOfNat 14
@[local instance 2000] theorem rU._proof_9 : Nat.AtLeastTwo (15 + 1) := Nat.instAtLeastTwoHAddOfNat 15
@[local instance 2000] theorem cUL._proof_1 : Nat.AtLeastTwo (17 + 1) := Nat.instAtLeastTwoHAddOfNat 17
@[local instance 2000] theorem rL._proof_5 : Nat.AtLeastTwo (19 + 1) := Nat.instAtLeastTwoHAddOfNat 19
@[local instance 2000] theorem rU._proof_5 : Nat.AtLeastTwo (20 + 1) := Nat.instAtLeastTwoHAddOfNat 20
@[local instance 2000] theorem cLL._proof_2 : Nat.AtLeastTwo (21 + 1) := Nat.instAtLeastTwoHAddOfNat 21
@[local instance 2000] theorem rL._proof_7 : Nat.AtLeastTwo (23 + 1) := Nat.instAtLeastTwoHAddOfNat 23
@[local instance 2000] theorem cLL._proof_1 : Nat.AtLeastTwo (27 + 1) := Nat.instAtLeastTwoHAddOfNat 27
@[local instance 2000] theorem cLLL._proof_1 : Nat.AtLeastTwo (28 + 1) := Nat.instAtLeastTwoHAddOfNat 28
@[local instance 2000] theorem rU._proof_13 : Nat.AtLeastTwo (29 + 1) := Nat.instAtLeastTwoHAddOfNat 29
@[local instance 2000] theorem cUL._proof_2 : Nat.AtLeastTwo (31 + 1) := Nat.instAtLeastTwoHAddOfNat 31
@[local instance 2000] theorem rL._proof_6 : Nat.AtLeastTwo (37 + 1) := Nat.instAtLeastTwoHAddOfNat 37
@[local instance 2000] theorem rL._proof_1 : Nat.AtLeastTwo (38 + 1) := Nat.instAtLeastTwoHAddOfNat 38
@[local instance 2000] theorem cULL._proof_1 : Nat.AtLeastTwo (41 + 1) := Nat.instAtLeastTwoHAddOfNat 41
@[local instance 2000] theorem rL._proof_3 : Nat.AtLeastTwo (43 + 1) := Nat.instAtLeastTwoHAddOfNat 43
@[local instance 2000] theorem cLL._proof_5 : Nat.AtLeastTwo (45 + 1) := Nat.instAtLeastTwoHAddOfNat 45
@[local instance 2000] theorem cUL._proof_3 : Nat.AtLeastTwo (49 + 1) := Nat.instAtLeastTwoHAddOfNat 49
@[local instance 2000] theorem rL._proof_8 : Nat.AtLeastTwo (61 + 1) := Nat.instAtLeastTwoHAddOfNat 61
@[local instance 2000] theorem cLLL._proof_2 : Nat.AtLeastTwo (68 + 1) := Nat.instAtLeastTwoHAddOfNat 68
@[local instance 2000] theorem cLL._proof_3 : Nat.AtLeastTwo (71 + 1) := Nat.instAtLeastTwoHAddOfNat 71
@[local instance 2000] theorem cLL._proof_4 : Nat.AtLeastTwo (89 + 1) := Nat.instAtLeastTwoHAddOfNat 89
@[local instance 2000] theorem rL._proof_9 : Nat.AtLeastTwo (105 + 1) := Nat.instAtLeastTwoHAddOfNat 105
@[local instance 2000] theorem rL._proof_2 : Nat.AtLeastTwo (110 + 1) := Nat.instAtLeastTwoHAddOfNat 110
@[local instance 2000] theorem cLL._proof_6 : Nat.AtLeastTwo (131 + 1) := Nat.instAtLeastTwoHAddOfNat 131
@[local instance 2000] theorem cLLL._proof_3 : Nat.AtLeastTwo (143 + 1) := Nat.instAtLeastTwoHAddOfNat 143
@[local instance 2000] theorem cLL._proof_7 : Nat.AtLeastTwo (147 + 1) := Nat.instAtLeastTwoHAddOfNat 147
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
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadricParam
open scoped Classical
abbrev Label := Fin 3 ⊕ (Fin 15 ⊕ Fin 16)
abbrev Parameters := MvPolynomial Label ℚ
end MultiplicationBudget.AQuadricParam
namespace MultiplicationBudget.AQuadricParam
open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
/-- Finite labels ordered as the triple followed by the two coefficient arrays. -/
def value (d : AQuadric.Input K) : Label → K :=
  Sum.elim (fun i => if i.val = 0 then d.κ else if i.val = 1 then d.a else d.b)
    (Sum.elim (fun i => d.S i.val) (fun i => d.R i.val))
def specialize (d : AQuadric.Input K) : Parameters →+* K :=
  MvPolynomial.eval₂Hom (Rat.castHom K) (value d)
end MultiplicationBudget.AQuadricParam
namespace MultiplicationBudget.AQuadricTransfer
open AQuadric AQuadricParam
open scoped Classical
variable {K L : Type*} [Field K] [Field L]
/-- Transport every entry, in particular along the real-to-complex embedding. -/
def mapInput (φ : K →+* L) (d : Input K) : Input L where
  κ := φ d.κ
  a := φ d.a
  b := φ d.b
  S i := φ (d.S i)
  R i := φ (d.R i)
end MultiplicationBudget.AQuadricTransfer
namespace MultiplicationBudget.AQuadricResultant
open Polynomial
open scoped Classical
variable (K : Type*) [Field K] [CharZero K]
@[local instance 2000] theorem sampleInput._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
/-- A fixed rational sample with discriminant minus eight. -/
def sampleInput : AQuadric.Input K where
  κ := 2
  a := 0
  b := 0
  S i := if i = 14 ∨ i = 13 ∨ i = 11 then 1 else 0
  R _ := 0
end MultiplicationBudget.AQuadricResultant
namespace MultiplicationBudget.AQuadric.Input
open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) {p q : 𝕜[X]} {m n : ℕ}
def series (a : ℕ → 𝕜) (n : ℕ) := ∑ i ∈ Finset.range n, C (a i)*X^i
def target := X^16 + series d.S 15
def residuePart := series d.R 16
def four : 𝕜[X] := X^4+C d.a*X^2+C d.b*X
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric.Input
open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)
def registerF :=
  C d.F12*X^12 + C d.F10*X^10 + C d.F9*X^9 + C (d.F8 x)*X^8 +
  C d.F7*X^7 + C (d.F6 x)*X^6 + C (d.F5 x)*X^5 + C (d.F3 x)*X^3
def registerJ :=
  C d.J8*X^8 + C d.J6*X^6 + C d.J5*X^5 + C (d.J4 x)*X^4 +
  C d.J3*X^3 + C (d.J2 x)*X^2 + C (d.J1 x)*X^1 + C (d.J0 x)*X^0
def registerQ := C x.g*X^4 + C (d.Q2 x)*X^2 + C (d.Q1 x)*X^1
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric.Input
open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)
@[local instance 2000] theorem delta._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem delta._proof_2 : Nat.AtLeastTwo (7 + 1) := Nat.instAtLeastTwoHAddOfNat 7
def Y := d.target^2 + d.residuePart
def delta := C (1/2) * d.registerJ x + C (x.g-d.κ^3/8)
def mean := d.target + C d.κ⁻¹ * d.delta x
def difference := C d.κ * d.registerF x + d.registerQ x
def remainder := C (d.κ^3) * (d.Y - d.mean x^2) + d.difference x^2
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric.Input
open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜) (x : Point 𝕜)
def projected (i : ℕ) := (d.remainder x).coeff i -
    (d.target /ₘ d.four).coeff i * (d.remainder x).coeff 12
/-- The four rows in degrees 11, 10, 9 and 7, with the specified projections in the final three. -/
def system := (d.remainder x).coeff 11 = 0 ∧
  d.projected x 10 = 0 ∧ d.projected x 9 = 0 ∧ d.projected x 7 = 0
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric.Input
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) {u w l : 𝕜}
@[local instance 2000] theorem wChart._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def wChart (u l : 𝕜) := d.conic l/(2*u)
def ru (u l : 𝕜) :=
  d.du u (d.wChart u l) l - d.dw u (d.wChart u l) l * d.wChart u l/u
def rl (u l : 𝕜) :=
  d.dl u (d.wChart u l) l - d.dw u (d.wChart u l) l * d.normal l/(2*u)
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric.Input
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜)
/-- Nonvanishing conditions for a single system of labels. -/
structure General : Prop where
  k : d.κ ≠ 0
  t : d.T ≠ 0
  p : d.p ≠ 0
  q : d.q ≠ 0
  sep : d.p*d.q ≠ 2*d.T
  axis : 3*d.b-d.S 13 ≠ 0
  smooth : d.disc ≠ 0
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric.Input
variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) {u w l : 𝕜}
@[local instance 2000] theorem tangent._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def tangent (u w l U W L : 𝕜) := 2*w*U+2*u*W+d.normal l*L
def flow (u w l U W L : 𝕜) := d.du u w l*U+d.dw u w l*W+d.dl u w l*L
/-- On the constraint, the first variation vanishes on the tangent space. -/
def stationary (u w l : 𝕜) := d.constraint u w l = 0 ∧
  ∀ U W L : 𝕜, d.tangent u w l U W L = 0 → d.flow u w l U W L = 0
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.AQuadric.Input
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (d : Input 𝕜) {u l : 𝕜}
def jacobian (f g : 𝕜 → 𝕜 → 𝕜) (u l : 𝕜) :=
  deriv (fun s => f s l) u * deriv (g u) l - deriv (f u) l * deriv (fun s => g s l) u
/-- Jacobian determinant of the two derivatives in the restricted chart. -/
def hessian (u l : 𝕜) := jacobian d.ru d.rl u l
end MultiplicationBudget.AQuadric.Input
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
variable (d : Input ℝ)
@[local instance 2000] theorem center._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def center : ℝ := d.middle/(2*d.T)
def S (u w : ℝ) : ℝ := (u+w)/Real.sqrt 2
def D (u w : ℝ) : ℝ := (u-w)/Real.sqrt 2
def X (u w : ℝ) : ℝ := if 0 < d.T then S u w else D u w
def Y (u w : ℝ) : ℝ := if 0 < d.T then D u w else S u w
def Z (l : ℝ) : ℝ := Real.sqrt |d.T| *(l-center d)
end MultiplicationBudget.ARealIndex.Sphere
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric Filter Topology Set
open MultiplicationBudget.ARealIndex.Sphere
variable (d : Input ℝ)
def std (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (X d p.1 p.2.1,Y d p.1 p.2.1,Z d p.2.2)
end MultiplicationBudget.ARealIndexLocal
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam Filter Topology Set unitInterval
open MultiplicationBudget.ARealIndex.Sphere
variable (d : Input ℝ)
/-- The sign at a nondegenerate stationary point. The value at zero is defined to be minus one. -/
def hessianSign (p : ℝ × ℝ × ℝ) : ℤ := if 0<d.hessian p.1 p.2.2 then 1 else -1
end MultiplicationBudget.ARealIndexLocal
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam Filter Topology Set unitInterval Finset
open MultiplicationBudget.ARealIndex.Sphere
open scoped BigOperators
variable (d : Input ℝ)
/-- Real stationary points on one disk component when the discriminant is negative. -/
def diskStationarySet (sg : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | d.stationary p.1 p.2.1 p.2.2 ∧ 0≤sg*(std d p).1}
end MultiplicationBudget.ARealIndexLocal
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam Set Finset
open scoped BigOperators
variable (d : Input ℝ)
/-- Stationarity and a strictly negative restricted Hessian determinant. -/
def isSaddle (p : ℝ × ℝ × ℝ) : Prop :=
  d.stationary p.1 p.2.1 p.2.2 ∧ d.hessian p.1 p.2.2 < 0
def diskSaddleSet (sg : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ diskStationarySet d sg ∧ d.hessian p.1 p.2.2 < 0}
end MultiplicationBudget.ARealIndexLocal
namespace MultiplicationBudget.FixedA
open AQuadric AQuadricParam AQuadricTransfer ARealIndexLocal
open scoped BigOperators
abbrev Remaining := Fin 15 ⊕ Fin 16
/-- The simultaneous complex counts, real nondegeneracy, index sums and saddle bounds. -/
def Conclusions (d : Input ℝ) : Prop :=
  d.General ∧
  Nat.card {p : Point ℂ // (mapInput (algebraMap ℝ ℂ) d).system p} = 22 ∧
  Nat.card {p : ℂ × ℂ × ℂ //
    (mapInput (algebraMap ℝ ℂ) d).stationary p.1 p.2.1 p.2.2} = 22 ∧
  (∀ u w l : ℝ, d.stationary u w l → d.hessian u l ≠ 0) ∧
  ((0 < d.disc →
    ∃ hfin : {p : ℝ × ℝ × ℝ | d.stationary p.1 p.2.1 p.2.2}.Finite,
      ∑ p ∈ hfin.toFinset, hessianSign d p = -4) ∧
   (d.disc < 0 → ∀ sg : ℝ, sg^2 = 1 →
    ∃ hfin : (diskStationarySet d sg).Finite,
      ∑ p ∈ hfin.toFinset, hessianSign d p = -1)) ∧
  ((0 < d.disc →
    ∃ hfin : {p : ℝ × ℝ × ℝ | isSaddle d p}.Finite, 4 ≤ hfin.toFinset.card) ∧
   (d.disc < 0 → ∀ sg : ℝ, sg^2 = 1 →
    ∃ hfin : (diskSaddleSet d sg).Finite, 1 ≤ hfin.toFinset.card))
end MultiplicationBudget.FixedA
namespace MultiplicationBudget.Ch2Signed3
open Polynomial Matrix Filter Topology MultiplicationBudget.AQuadric
open scoped Classical
variable (K : Type*) [Field K] [CharZero K]
@[local instance 2000] theorem inp._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem inp._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
/-- The first rational example with positive discriminant. -/
def inp : AQuadric.Input K where
  κ := 1
  a := 2
  b := -2
  S := fun n => if n = 0 then (2:K) else if n = 1 then (-2:K) else if n = 2 then (-1:K) else if n = 3 then (2:K) else if n = 4 then (1:K) else if n = 5 then (3:K) else if n = 6 then (2:K) else if n = 7 then (-3:K) else if n = 8 then (2:K) else if n = 9 then (-3:K) else if n = 10 then (1:K) else if n = 11 then (-1:K) else if n = 12 then (2:K) else if n = 13 then (-2:K) else if n = 14 then (-2:K) else 0
  R := fun n => if n = 3 then (3:K) else if n = 4 then (1:K) else if n = 5 then (2:K) else if n = 6 then (2:K) else if n = 7 then (1:K) else if n = 8 then (1:K) else if n = 9 then (3:K) else if n = 10 then (-2:K) else if n = 11 then (-2:K) else if n = 12 then (3:K) else if n = 13 then (-2:K) else if n = 14 then (2:K) else if n = 15 then (1:K) else 0
end MultiplicationBudget.Ch2Signed3
namespace MultiplicationBudget.Ch2Signed3
open Polynomial Matrix Filter Topology MultiplicationBudget.AQuadric
open scoped Classical
variable (K : Type*) [Field K] [CharZero K]
def statSet := {p : ℝ × ℝ × ℝ // (inp ℝ).stationary p.1 p.2.1 p.2.2}
end MultiplicationBudget.Ch2Signed3
namespace MultiplicationBudget.Ch2Signed4
open Polynomial Matrix Filter Topology MultiplicationBudget.AQuadric
open scoped Classical
variable (K : Type*) [Field K] [CharZero K]
@[local instance 2000] theorem inp._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
@[local instance 2000] theorem inp._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
/-- The second rational example with negative discriminant. -/
def inp : AQuadric.Input K where
  κ := 1
  a := -1
  b := -2
  S := fun n => if n = 0 then (-3:K) else if n = 1 then (3:K) else if n = 2 then (1:K) else if n = 3 then (1:K) else if n = 4 then (-2:K) else if n = 5 then (-3:K) else if n = 6 then (-3:K) else if n = 7 then (-3:K) else if n = 8 then (1:K) else if n = 9 then (2:K) else if n = 10 then (-1:K) else if n = 11 then (-3:K) else if n = 12 then (-2:K) else if n = 13 then (2:K) else if n = 14 then (2:K) else 0
  R := fun n => if n = 3 then (-1:K) else if n = 4 then (-1:K) else if n = 5 then (-2:K) else if n = 6 then (-3:K) else if n = 7 then (-1:K) else if n = 8 then (-2:K) else if n = 9 then (-3:K) else if n = 10 then (3:K) else if n = 11 then (-1:K) else if n = 12 then (-1:K) else if n = 13 then (-2:K) else if n = 14 then (-2:K) else if n = 15 then (-1:K) else 0
end MultiplicationBudget.Ch2Signed4
namespace MultiplicationBudget.Ch2Signed4
open Polynomial Matrix Filter Topology MultiplicationBudget.AQuadric
open scoped Classical
variable (K : Type*) [Field K] [CharZero K]
def statSet := {p : ℝ × ℝ × ℝ // (inp ℝ).stationary p.1 p.2.1 p.2.2}
end MultiplicationBudget.Ch2Signed4
namespace MultiplicationBudget
open Polynomial
variable {K : Type*} [Field K]
abbrev Space (K : Type*) [Field K] := Submodule K K[X]
end MultiplicationBudget
namespace MultiplicationBudget.MeanPair
open Polynomial
structure Top (n : ℕ) (p : ℝ[X]) : Prop where
  cap : p.natDegree ≤ n
  coeff : p.coeff n = 1
structure Centered (n : ℕ) (p : ℝ[X]) : Prop extends Top n p where
  center : p.coeff (n-1) = 0
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial
variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}
def adjust (n i : ℕ) (p q A : ℝ[X]) :=
  A + C ((p-q*A).coeff (n+i)) * X^i
def quotient (n : ℕ) (p q : ℝ[X]) :=
  adjust n 0 p q (adjust n 1 p q (adjust n 2 p q (adjust n 3 p q (X^4))))
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial
variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}
@[local instance 2000] theorem improveRoot._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def improveRoot (i : ℕ) (M S : ℝ[X]) :=
  S + C ((M-S^2).coeff (8+i) / 2) * X^i
def partialRoot (M : ℝ[X]) : ℕ → ℝ[X]
  | 0 => X^8
  | i+1 => improveRoot (7-i) M (partialRoot M i)
def octic (M : ℝ[X]) := partialRoot M 8
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial
@[local instance 2000] theorem resB._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
def resR (M D : ℝ[X]) := (M-D*quotient 12 M D).coeff 11
def resB (M : ℝ[X]) := (M-(octic M)^2).coeff 7 / 2
def resC (M D : ℝ[X]) := (D-octic M*quotient 8 D (octic M)).coeff 7
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget
open Polynomial
noncomputable def inputs (K : Type*) [Field K] : Space K := Submodule.span K {1, X}
end MultiplicationBudget
namespace MultiplicationBudget.ABCCommon
open Polynomial
def addRow (V : Space ℝ) (p : ℝ[X]) : Space ℝ := V ⊔ Submodule.span ℝ {p}
/-- Adjoin one product of two available polynomials at each step, starting from 1 and X. -/
inductive Grow : ℕ → Space ℝ → Prop where
  | start : Grow 0 (inputs ℝ)
  | step {n : ℕ} {V : Space ℝ} {f g : ℝ[X]} (h : Grow n V)
      (hf : f ∈ V) (hg : g ∈ V) : Grow (n+1) (addRow V (f*g))
/-- Both polynomials occur in a common space after five products. -/
def Pair (M D : ℝ[X]) := ∃ V, Grow 5 V ∧ M ∈ V ∧ D ∈ V
def vec (m : ℕ) (p : ℝ[X]) : Fin (m+1) → ℝ := fun i => p.coeff i.val
/-- Both degree restrictions are imposed before forming the set of output vectors. -/
def joint (m n : ℕ) (P : ℝ[X] → ℝ[X] → Prop) :
    Set ((Fin (m+1) → ℝ) × (Fin (n+1) → ℝ)) :=
  {z | ∃ f g : ℝ[X], P f g ∧ f.natDegree ≤ m ∧ g.natDegree ≤ n ∧ z = (vec m f,vec n g)}
end MultiplicationBudget.ABCCommon
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
abbrev Grid := (Fin 17 → ℝ) × (Fin 13 → ℝ)
def point (M D : ℝ[X]) : Grid := (vec 16 M,vec 12 D)
/-- The two finite coefficient arrays have degree caps 16 and 12. -/
def jointA := joint 16 12 Pair
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Metric Set
abbrev Row (n : ℕ) := Fin (n+1) → ℝ
end MultiplicationBudget.MeanPair

/-! ## Compared statements -/
namespace MultiplicationBudget.FixedA
open MvPolynomial Set
variable {τ : Type} [Fintype τ]
/-- The nonvanishing locus of a nonzero real polynomial in finitely many variables is open and dense. -/
theorem principal_open_dense (P : MvPolynomial τ ℝ) (hp : P ≠ 0) :
    IsOpen {x | eval x P ≠ 0} ∧ Dense {x | eval x P ≠ 0} := by sorry
/-- Restricting the principal open to positive first coordinate gives a nonempty set dense in that half-space. -/
theorem general_of_ne_zero {G : MvPolynomial (Fin 3) ℝ} (hG : G ≠ 0) :
    General G := by sorry
/-- For every triple in one general set the remaining variables admit a nonempty principal open cut out by the same specialized polynomial. -/
theorem fixed_general (P : MvPolynomial (Fin 3 ⊕ τ) ℚ) (hP : P ≠ 0) :
    ∃ G : MvPolynomial (Fin 3) ℝ, General G ∧
    ∀ x ∈ Good G, ∃ Q : MvPolynomial τ ℝ, Q ≠ 0 ∧
      IsOpen {y | eval y Q ≠ 0} ∧ Dense {y | eval y Q ≠ 0} ∧
      (∀ y, eval y Q = eval₂Hom (Rat.castHom ℝ) (Sum.elim x y) P) := by sorry
end MultiplicationBudget.FixedA
namespace MultiplicationBudget.FixedA
open AQuadric AQuadricParam AQuadricTransfer ARealIndexLocal
open scoped BigOperators
/-- Every assignment of the 34 finite labels comes from an input with the three prescribed leading labels. -/
theorem actual_labels (x : Triple) (y : Remaining → ℝ) :
    ∃ d : Input ℝ, value d = Sum.elim x y ∧ d.κ = x 0 ∧ d.a = x 1 ∧ d.b = x 2 := by sorry
end MultiplicationBudget.FixedA
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Set Metric
variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
/-- Changing linear coordinates scales the distance to the same set of jointly realizable readouts by at most a fixed factor. -/
theorem change_norm_bound (e : Grid ≃L[ℝ] Y) (f : Grid ≃L[ℝ] Z) (x : Grid) :
    infDist (f x) (f '' jointA) ≤
      (‖(e.symm.trans f).toContinuousLinearMap‖+1)*infDist (e x) (e '' jointA) := by sorry
/-- On compact sets the distance in fixed coordinates is equivalent up to positive constants to the explicit residual. -/
theorem pair_estimate_in_coordinates (e : Grid ≃L[ℝ] Y) {K : Set Grid} (hK : IsCompact K) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ M D : ℝ[X], Centered 16 M → Centered 12 D →
      point M D ∈ K →
      c*min |resR M D| (max |resB M| |resC M D|) ≤ infDist (e (point M D)) (e '' jointA) ∧
      infDist (e (point M D)) (e '' jointA) ≤ B*min |resR M D| (max |resB M| |resC M D|) := by sorry
/-- The exact vanishing test holds for arbitrary linear coordinates and centered monic readouts. -/
theorem pair_zero_in_coordinates (e : Grid ≃L[ℝ] Y) {M D : ℝ[X]}
    (hm : Centered 16 M) (hd : Centered 12 D) :
    infDist (e (point M D)) (e '' jointA) = 0 ↔
      resR M D = 0 ∨ resB M = 0 ∧ resC M D = 0 := by sorry
/-- Choose the two coefficient norms independently. The maximum of their two errors obeys the same zero test and compact bounds. -/
theorem mean_pair_fixed_norms (u : Row 16 ≃ₗ[ℝ] Y) (v : Row 12 ≃ₗ[ℝ] Z)
    {K : Set Grid} (hK : IsCompact K) :
    let e := u.prodCongr v
    let j := fun M D => infDist (e (point M D)) (e '' jointA)
    (∀ M D : ℝ[X], Centered 16 M → Centered 12 D →
      (j M D = 0 ↔ resR M D = 0 ∨ resB M = 0 ∧ resC M D = 0)) ∧
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ M D : ℝ[X], Centered 16 M → Centered 12 D →
      point M D ∈ K →
      c*min |resR M D| (max |resB M| |resC M D|) ≤ j M D ∧
      j M D ≤ B*min |resR M D| (max |resB M| |resC M D|) := by sorry
end MultiplicationBudget.MeanPair
namespace MultiplicationBudget.Book02
open AQuadric AQuadricParam AQuadricTransfer AQuadricResultant ARealIndexLocal
open FixedA
open scoped BigOperators
/-- The principal test gives both counts of 22, nondegenerate real stationary points, signed indices, saddle lower bounds and sharpness at discriminant minus eight. -/
theorem uniform_high_equations :
    ∃ P : Parameters, P ≠ 0 ∧
      (∀ d : Input ℝ, specialize d P ≠ 0 → Conclusions d) ∧
      (∀ d : Input ℂ, specialize d P ≠ 0 →
        Nat.card {p : ℂ × ℂ × ℂ // d.stationary p.1 p.2.1 p.2.2} = 22 ∧
        Nat.card {p : Point ℂ // d.system p} = 22) ∧
      (∃ G : MvPolynomial (Fin 3) ℝ, FixedA.General G ∧
        ∀ x ∈ Good G, ∃ Q : MvPolynomial Remaining ℝ, Q ≠ 0 ∧
          IsOpen {y | MvPolynomial.eval y Q ≠ 0} ∧ Dense {y | MvPolynomial.eval y Q ≠ 0} ∧
          ∀ y : Remaining → ℝ, MvPolynomial.eval y Q ≠ 0 →
            (∃ d : Input ℝ, value d = Sum.elim x y ∧ d.κ = x 0 ∧ d.a = x 1 ∧ d.b = x 2) ∧
            ∀ d : Input ℝ, value d = Sum.elim x y →
              0 < d.κ ∧ specialize d P ≠ 0 ∧ Conclusions d) ∧
      (sampleInput ℝ).disc = -8 ∧ specialize (sampleInput ℝ) P ≠ 0 ∧
      (∃ hfin : {p : ℝ × ℝ × ℝ | (sampleInput ℝ).stationary p.1 p.2.1 p.2.2}.Finite,
        hfin.toFinset.card = 2 ∧
        ∀ p ∈ hfin.toFinset, (sampleInput ℝ).hessian p.1 p.2.2 < 0) ∧
      (∀ sg : ℝ, sg ^ 2 = 1 →
        ∃ hfin : (diskSaddleSet (sampleInput ℝ) sg).Finite, hfin.toFinset.card = 1) ∧
      (∀ sg : ℝ, sg ^ 2 = 1 →
        ∃ hfin : (diskStationarySet (sampleInput ℝ) sg).Finite, hfin.toFinset.card = 1) := by sorry
/-- The two rational samples have 22 complex solutions each, with six and two real stationary points respectively. Both signed sums use the full enumeration. -/
theorem signed_rational_examples :
    ((Ch2Signed3.inp ℝ).disc = (140499 : ℝ) ∧
      Nat.card Ch2Signed3.statSet = 6 ∧
      (∃ e : Fin 6 ≃ Ch2Signed3.statSet,
        (∑ i : Fin 6, hessianSign (Ch2Signed3.inp ℝ) (e i).val) = (-4 : ℤ) ∧
        (∑ i : Fin 6, hessianSign (Ch2Signed3.inp ℝ) (e i).val *
          (if 0 < (e i).val.1 then (1 : ℤ) else -1)) = 0) ∧
      Nat.card {x : Point ℂ // (Ch2Signed3.inp ℂ).system x} = 22) ∧
    ((Ch2Signed4.inp ℝ).disc = (-11228 : ℝ) ∧
      Nat.card Ch2Signed4.statSet = 2 ∧
      (∃ e : Fin 2 ≃ Ch2Signed4.statSet,
        (∑ i : Fin 2, hessianSign (Ch2Signed4.inp ℝ) (e i).val) = (-2 : ℤ) ∧
        (∑ i : Fin 2, hessianSign (Ch2Signed4.inp ℝ) (e i).val *
          (if 0 < (e i).val.1 then (1 : ℤ) else -1)) = 0) ∧
      Nat.card {x : Point ℂ // (Ch2Signed4.inp ℂ).system x} = 22) := by sorry
end MultiplicationBudget.Book02
