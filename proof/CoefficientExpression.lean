module

public import WeakJacobianExpression
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace Chapter10.WeakJacobian
open Polynomial
open scoped Polynomial

variable {n : ℕ}

def Expr.smartAdd (a b : Expr n) : Expr n :=
  match a,b with
  | .c x,.c y => .c (x+y)
  | .c x,b => if x = 0 then b else .add (.c x) b
  | a,.c y => if y = 0 then a else .add a (.c y)
  | a,b => .add a b

def Expr.smartMul (a b : Expr n) : Expr n :=
  match a,b with
  | .c x,.c y => .c (x*y)
  | .c x,b => if x = 0 then .c 0 else if x = 1 then b else .mul (.c x) b
  | a,.c y => if y = 0 then .c 0 else if y = 1 then a else .mul a (.c y)
  | a,b => .mul a b

variable {K : Type*} [Field K] [CharZero K]
set_option linter.unusedSectionVars false
theorem Expr.eval_smartAdd (a b : Expr n) (z : Fin n → K) :
    (a.smartAdd b).eval z = a.eval z + b.eval z := by
  cases a <;> cases b <;> simp [Expr.smartAdd, Expr.eval] <;> split <;> simp_all (config := {failIfUnchanged := false}) [Expr.eval]

theorem Expr.eval_smartMul (a b : Expr n) (z : Fin n → K) :
    (a.smartMul b).eval z = a.eval z * b.eval z := by
  cases a <;> cases b <;> simp [Expr.smartMul, Expr.eval] <;>
    split <;> simp_all (config := {failIfUnchanged := false}) [Expr.eval] <;> split <;> simp_all (config := {failIfUnchanged := false}) [Expr.eval]

/-- Lazy coefficient expressions, computed only for the degrees requested. -/
abbrev EPoly (n : ℕ) := ℕ → Expr n

def EP_monomial (k : ℕ) (a : Expr n) : EPoly n :=
  fun j => if j = k then a else .c 0

def EP_add (p q : EPoly n) : EPoly n := fun k => (p k).smartAdd (q k)

def EP_sum (f : ℕ → Expr n) : ℕ → Expr n
  | 0 => .c 0
  | k+1 => (EP_sum f k).smartAdd (f k)

theorem EP_sum_eval (f : ℕ → Expr n) (l : ℕ) (z : Fin n → K) :
    (EP_sum f l).eval z = ∑ k ∈ Finset.range l, (f k).eval z := by
  induction l with
  | zero => simp [EP_sum, Expr.eval]
  | succ l ih => rw [EP_sum, Expr.eval_smartAdd, ih, Finset.sum_range_succ]

def EP_mul (p q : EPoly n) : EPoly n :=
  fun k => EP_sum (fun j => (p j).smartMul (q (k-j))) (k+1)

def EP_denotes (e : EPoly n) (z : Fin n → K) (p : K[X]) : Prop :=
  ∀ k, (e k).eval z = p.coeff k

theorem EP_monomial_denotes (k : ℕ) (a : Expr n) (z : Fin n → K) :
    EP_denotes (EP_monomial k a) z (monomial k (a.eval z)) := by
  intro j
  by_cases h : j = k
  · subst j; simp [EP_monomial]
  · simp [EP_monomial, h, Expr.eval]

theorem EP_add_denotes {a b : EPoly n} {z : Fin n → K} {p q : K[X]}
    (ha : EP_denotes a z p) (hb : EP_denotes b z q) :
    EP_denotes (EP_add a b) z (p + q) := by
  intro i
  rw [EP_add, Expr.eval_smartAdd, ha, hb, coeff_add]

theorem EP_mul_denotes {a b : EPoly n} {z : Fin n → K} {p q : K[X]}
    (ha : EP_denotes a z p) (hb : EP_denotes b z q) :
    EP_denotes (EP_mul a b) z (p * q) := by
  intro i
  rw [EP_mul, EP_sum_eval, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => p.coeff x * q.coeff y) i]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Expr.eval_smartMul, ha, hb]

#print axioms EP_monomial_denotes
#print axioms EP_add_denotes
#print axioms EP_mul_denotes
end Chapter10.WeakJacobian
