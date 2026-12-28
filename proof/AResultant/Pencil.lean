module

public import AResultant.Transform
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-! A-QUADRIC-INFINITY §2. Cleared chart equations with the original coefficient structure. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

open scoped Classical
variable {R : Type*} [CommRing R]

/-- Coefficients in the affine expression of Ψ before restriction. -/
structure Pencil (R : Type*) [CommRing R] where
  c : R[X]
  a₀ : R[X]
  a₁ : R[X]
  a₂ : R[X]
  b : R[X]
  J : R[X]
  κ : R
  axis : R
  mixed : R

namespace Pencil

variable (d : Pencil R)

def a := d.a₁ + C d.mixed * d.c
def h := d.a₀ + d.J * d.c

structure Bounds : Prop where
  c : d.c.natDegree = 2
  a₀ : d.a₀.natDegree ≤ 4
  a₁ : d.a₁.natDegree ≤ 3
  a₂ : d.a₂.natDegree ≤ 1
  b : d.b.natDegree ≤ 3
  J : d.J.natDegree ≤ 2

def f : R[X][X] := Polynomial.ofFn 7
  ![-C d.κ * d.c^3,0,-d.c*d.b,0,d.a,2*d.a₂,C d.axis]
def g : R[X][X] := Polynomial.ofFn 6
  ![C d.κ * d.c^2 * d.c.derivative,0,(d.c*d.b).derivative,
    d.h.derivative,d.a.derivative,d.a₂.derivative]

def res := resultant d.f d.g 6 5
def z := shifted d.f d.g d.c d.c.derivative

theorem g_le : d.g.natDegree ≤ 5 := Nat.le_of_lt_succ <| ofFn_natDegree_lt (by decide : 1 ≤ 6) _
theorem f_le : d.f.natDegree ≤ 6 := Nat.le_of_lt_succ <| ofFn_natDegree_lt (by decide : 1 ≤ 7) _

theorem coeff_f (i : ℕ) (hi : i ≤ 6) :
    d.f.coeff i = ![-C d.κ * d.c^3,0,-d.c*d.b,0,d.a,2*d.a₂,C d.axis] ⟨i,Nat.lt_succ_of_le hi⟩ :=
  ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hi)

theorem coeff_g (i : ℕ) (hi : i ≤ 5) :
    d.g.coeff i = ![C d.κ * d.c^2 * d.c.derivative,0,(d.c*d.b).derivative,
    d.h.derivative,d.a.derivative,d.a₂.derivative] ⟨i,Nat.lt_succ_of_le hi⟩ :=
  ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hi)

end Pencil

end
end MultiplicationBudget.AResultant
