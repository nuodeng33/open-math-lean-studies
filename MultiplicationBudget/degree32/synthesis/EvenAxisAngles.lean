import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MF25.EvenAxisAngles
open Polynomial

/-- Every polynomial over a square-zero step admits the exact first-order
difference used for the derivative check over Z/29². -/
theorem first_order {R : Type*} [CommRing R] (p : R[X]) (x h : R) (hh : h^2=0) :
    p.eval (x+h)=p.eval x+h*p.derivative.eval x := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [eval_add, derivative_add, ha, hb]; ring
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc]
    generalize C a * X ^ n = f at ih ⊢
    simp only [eval_mul,eval_X,derivative_mul,derivative_X,mul_one,eval_add]
    rw [ih]
    linear_combination (derivative f).eval x * hh

abbrev F := ZMod 29
abbrev M := Matrix (Fin 5) (Fin 5) F
def j₁ : M := !![22,21,25,22,5;22,10,5,22,8;22,7,1,10,9;8,9,15,19,4;10,19,2,12,13]
def j₂ : M := !![16,3,9,3,10;21,19,5,14,12;24,13,1,8,27;0,23,28,19,24;7,7,13,7,0]
def inv₁ : M := !![7,3,11,4,0;21,23,27,6,13;20,27,26,18,28;8,9,8,14,15;7,23,21,26,12]
def inv₂ : M := !![24,13,2,3,3;8,12,5,8,28;2,17,11,23,2;14,18,14,25,11;20,10,16,11,2]

theorem regular₁ : inv₁*j₁=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide
theorem regular₂ : inv₂*j₂=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

#print axioms first_order
#print axioms regular₁
#print axioms regular₂
end MF25.EvenAxisAngles
