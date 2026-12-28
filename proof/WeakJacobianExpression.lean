module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Rat.Cast.Defs

@[expose] public section

namespace Chapter10.WeakJacobian

/-- Rational arithmetic expression for a coefficient of a fixed circuit.
No divisions by a variable occur in the weak polynomial chart. -/
inductive Expr (n : ℕ)
  | c (q : ℚ)
  | v (i : Fin n)
  | add (a b : Expr n)
  | mul (a b : Expr n)
  | neg (a : Expr n)

variable {n : ℕ}

def Expr.eval {K : Type*} [DivisionRing K] (e : Expr n) (z : Fin n → K) : K :=
  match e with
  | .c q => q
  | .v i => z i
  | .add a b => a.eval z + b.eval z
  | .mul a b => a.eval z * b.eval z
  | .neg a => -a.eval z

def Expr.jet {K : Type*} [DivisionRing K] (e : Expr n) (z w : Fin n → K) : K :=
  match e with
  | .c _ => 0
  | .v i => w i
  | .add a b => a.jet z w + b.jet z w
  | .mul a b => a.jet z w * b.eval z + a.eval z * b.jet z w
  | .neg a => -a.jet z w

/-- Formal differentiability with the exact syntactic dual-number derivative:
the rational certificate can later be replayed on this expression. -/
theorem Expr.hasDerivAt_real (e : Expr n) (z w : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => e.eval (fun i => z i + t*w i))
      (e.jet z w) 0 := by
  induction e with
  | c q => exact hasDerivAt_const 0 (q : ℝ)
  | v i =>
    simpa [Expr.eval, Expr.jet] using
      (HasDerivAt.const_add (z i) ((hasDerivAt_id' (0 : ℝ)).mul_const (w i)))
  | add a b ha hb =>
    simpa only [Expr.eval, Expr.jet] using HasDerivAt.fun_add ha hb
  | mul a b ha hb =>
    simpa only [Expr.eval, Expr.jet, zero_mul, add_zero] using HasDerivAt.fun_mul ha hb
  | neg a ha => simpa only [Expr.eval, Expr.jet] using HasDerivAt.fun_neg ha

/-- Evaluation and the coefficient jet commute with the canonical rational
embedding. This is the characteristic-zero bridge for an exact arithmetic
Jacobian, before any reduction modulo a prime. -/
theorem Expr.eval_ratCast (e : Expr n) (z : Fin n → ℚ) :
    e.eval (fun i => (z i : ℝ)) = (↑(e.eval (K := ℚ) z) : ℝ) := by
  induction e <;> simp [Expr.eval, *]

theorem Expr.jet_ratCast (e : Expr n) (z w : Fin n → ℚ) :
    e.jet (fun i => (z i : ℝ)) (fun i => (w i : ℝ)) = (↑(e.jet (K := ℚ) z w) : ℝ) := by
  induction e with
  | c q => simp [Expr.jet]
  | v i => rfl
  | add a b ha hb => simp [Expr.jet, ha, hb]
  | mul a b ha hb => simp [Expr.jet, ha, hb, Expr.eval_ratCast]
  | neg a ha => simp [Expr.jet, ha]

#print axioms Expr.hasDerivAt_real
#print axioms Expr.eval_ratCast
#print axioms Expr.jet_ratCast

end Chapter10.WeakJacobian
