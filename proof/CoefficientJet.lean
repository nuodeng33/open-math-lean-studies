module

public import CoefficientExpression

@[expose] public section

namespace Chapter10.WeakJacobian
open Polynomial
open scoped Polynomial
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]
set_option linter.unusedSectionVars false

theorem Expr.jet_smartAdd (a b : Expr n) (z w : Fin n → K) :
    (a.smartAdd b).jet z w = a.jet z w + b.jet z w := by
  cases a <;> cases b <;> simp [Expr.smartAdd, Expr.jet] <;> split <;>
    simp_all (config := {failIfUnchanged := false}) [Expr.jet]

theorem Expr.jet_smartMul (a b : Expr n) (z w : Fin n → K) :
    (a.smartMul b).jet z w = a.jet z w * b.eval z + a.eval z * b.jet z w := by
  cases a <;> cases b <;> simp [Expr.smartMul, Expr.eval, Expr.jet] <;>
    split <;> simp_all (config := {failIfUnchanged := false}) [Expr.jet] <;>
    split <;> simp_all (config := {failIfUnchanged := false}) [Expr.eval, Expr.jet]

theorem EP_sum_jet (f : ℕ → Expr n) (l : ℕ) (z w : Fin n → K) :
    (EP_sum f l).jet z w = ∑ k ∈ Finset.range l, (f k).jet z w := by
  induction l with
  | zero => simp [EP_sum, Expr.jet]
  | succ l ih => rw [EP_sum, Expr.jet_smartAdd, ih, Finset.sum_range_succ]

def EP_jetDenotes (e : EPoly n) (z w : Fin n → K) (p : K[X]) : Prop :=
  ∀ k, (e k).jet z w = p.coeff k

theorem EP_monomial_jetDenotes (k : ℕ) (a : Expr n) (z w : Fin n → K) :
    EP_jetDenotes (EP_monomial k a) z w (monomial k (a.jet z w)) := by
  intro j
  by_cases h : j = k
  · subst j; simp [EP_monomial]
  · simp [EP_monomial, h, Expr.jet]

theorem EP_add_jetDenotes {a b : EPoly n} {z w : Fin n → K} {p q : K[X]}
    (ha : EP_jetDenotes a z w p) (hb : EP_jetDenotes b z w q) :
    EP_jetDenotes (EP_add a b) z w (p + q) := by
  intro i
  rw [EP_add, Expr.jet_smartAdd, ha, hb, coeff_add]

theorem EP_mul_jetDenotes {a b : EPoly n} {z w : Fin n → K} {p q dp dq : K[X]}
    (ha : EP_denotes a z p) (hb : EP_denotes b z q)
    (hda : EP_jetDenotes a z w dp) (hdb : EP_jetDenotes b z w dq) :
    EP_jetDenotes (EP_mul a b) z w (dp * q + p * dq) := by
  intro i
  rw [EP_mul, EP_sum_jet, coeff_add, coeff_mul, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => dp.coeff x * q.coeff y) i,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => p.coeff x * dq.coeff y) i,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Expr.jet_smartMul, ha, hb, hda, hdb]

#print axioms EP_mul_jetDenotes
#print axioms EP_add_jetDenotes

end Chapter10.WeakJacobian
