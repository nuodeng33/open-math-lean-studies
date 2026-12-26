module

public import ABCCommon.Model

/-! PAIR-CHARTS §1, equations (1)–(5). Orders in Base are d,e,u,v,h,ω₁,ω₂,ω₃. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

abbrev Base := Fin 8 → ℝ

def L (p : Base) := quart (p 0) (p 1)
def Lp (p : Base) := L p + C (p 2)*X^2 + C (p 3)*X
def H (p : Base) := L p * Lp p + C (p 4)*X^3
def Ω (p : Base) := C (p 5)*(L p*X^2) + C (p 6)*(L p*X) + C (p 7)*X^3
def T (p : Base) := H p * L p - Ω p
def U (p : Base) := addRow E (H p)
def V (p : Base) := addRow (U p) (T p)

def operand (p : Base) (x : Fin 4 → ℝ) :=
  C (x 0)*H p + C (x 1)*L p + C (x 2)*X^2 + C (x 3)*X

def basisRows (p : Base) (z : Fin 6 → ℝ) : ℝ[X] :=
  C (z 0)*H p^2 + C (z 1)*(H p*X^2) + C (z 2)*(H p*X) +
  C (z 3)*(L p*X^2) + C (z 4)*(L p*X) + C (z 5)*X^3

def q (p : Base) (x : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![x 0^2, 2*x 0*x 2, 2*x 0*x 3,
    2*x 1*x 2-p 2*x 1^2+2*x 0*x 1*p 5,
    2*x 1*x 3-p 3*x 1^2+2*x 0*x 1*p 6,
    2*x 2*x 3-p 4*x 1^2+2*x 0*x 1*p 7]

def ρ (p : Base) := p 4*p 5 - (p 0+p 2)*p 7
def Z (p : Base) : Fin 6 → ℝ := ![1,-p 5,-p 6,0,ρ p,-p 0*ρ p]

def remainderRows (p : Base) (c f r s : ℝ) (N : Fin 6 → ℝ) :=
  T p * (C c * X^2 + C f * X) + C r * (H p * X^3) + C s * X^7 + basisRows p N

end
end MultiplicationBudget.ABCCommon
