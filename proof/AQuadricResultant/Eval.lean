module

public import AResultant.Count
public import Mathlib.Tactic.Ring

/-! Evaluation of the two eliminant equations in their scalar coordinates. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricResultant
open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

theorem eval_ofFn_eval {n : ℕ} (a : Fin n → K[X]) (l u : K) :
    ((Polynomial.ofFn n a).eval (C u)).eval l =
      ∑ i : Fin n, (a i).eval l * u ^ i.val := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial]
  change evalRingHom l (evalRingHom (C u) (∑ i : Fin n, monomial i (a i))) = _
  simp only [map_sum, coe_evalRingHom, eval_monomial, eval_mul, eval_pow, eval_C]

theorem eval_f (p : AResultant.Pencil K) (l u : K) :
    (p.f.eval (C u)).eval l =
      -p.κ * (p.c.eval l)^3 - p.c.eval l * p.b.eval l * u^2 +
      p.a.eval l * u^4 + 2 * p.a₂.eval l * u^5 + p.axis * u^6 := by
  classical
  rw [AResultant.Pencil.f, eval_ofFn_eval]
  simp [Fin.sum_univ_succ, eval_mul, eval_pow]; ring

theorem eval_g (p : AResultant.Pencil K) (l u : K) :
    (p.g.eval (C u)).eval l =
      p.κ * (p.c.eval l)^2 * p.c.derivative.eval l +
      (p.c * p.b).derivative.eval l * u^2 +
      p.h.derivative.eval l * u^3 +
      p.a.derivative.eval l * u^4 + p.a₂.derivative.eval l * u^5 := by
  classical
  rw [AResultant.Pencil.g, eval_ofFn_eval]
  simp [Fin.sum_univ_succ, eval_mul, eval_pow]; ring

end
end MultiplicationBudget.AQuadricResultant
