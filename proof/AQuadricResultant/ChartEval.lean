module

public import AQuadricResultant.Eval
public import Mathlib.Tactic.FieldSimp

/-! Algebraic Laurent chart. No differentiation of an arbitrary rational function is assumed. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricResultant
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

def du (p : AResultant.Pencil K) (l u w : K) :=
  p.a₁.eval l + p.axis*u^2 + 2*p.mixed*u*w + 2*p.a₂.eval l*u + p.J.eval l*w

def dw (p : AResultant.Pencil K) (l u w : K) :=
  p.b.eval l + p.κ*w^2 + p.mixed*u^2 + p.J.eval l*u

def dl (p : AResultant.Pencil K) (l u w : K) :=
  p.a₀.derivative.eval l + p.a₁.derivative.eval l*u +
  p.a₂.derivative.eval l*u^2 + p.b.derivative.eval l*w +
  p.J.derivative.eval l*u*w

theorem eval_f_chart (p : AResultant.Pencil K) (l u : K) (hu : u ≠ 0) :
    (p.f.eval (C u)).eval l =
      u^4*(du p l u (p.c.eval l/u) -
        dw p l u (p.c.eval l/u)*(p.c.eval l/u)/u) := by
  rw [eval_f]
  simp only [AResultant.Pencil.a, eval_add, eval_mul, eval_C, du, dw]
  field_simp
  ring

theorem eval_g_chart (p : AResultant.Pencil K) (l u : K) (hu : u ≠ 0) :
    (p.g.eval (C u)).eval l =
      u^3*(dl p l u (p.c.eval l/u) +
        dw p l u (p.c.eval l/u)*p.c.derivative.eval l/u) := by
  rw [eval_g]
  simp only [AResultant.Pencil.a, AResultant.Pencil.h, derivative_add, derivative_mul,
    derivative_C, zero_mul, zero_add, eval_add, eval_mul, eval_C, dl, dw]
  field_simp
  ring

theorem eval_ofFn_scalar {n : ℕ} (a : Fin n → K) (l : K) :
    (Polynomial.ofFn n a).eval l = ∑ i : Fin n, a i * l ^ i.val := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial]
  change evalRingHom l (∑ i : Fin n, monomial i (a i)) = _
  simp only [map_sum, coe_evalRingHom, eval_monomial]

theorem eval_derivative_ofFn_scalar {n : ℕ} (a : Fin n → K) (l : K) :
    (Polynomial.ofFn n a).derivative.eval l =
      ∑ i : Fin n, a i * (i.val : K) * l ^ (i.val - 1) := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial, derivative_sum]
  change evalRingHom l (∑ i : Fin n, (monomial i (a i)).derivative) = _
  simp only [map_sum, coe_evalRingHom, derivative_monomial, eval_monomial]

end
end MultiplicationBudget.AQuadricResultant
