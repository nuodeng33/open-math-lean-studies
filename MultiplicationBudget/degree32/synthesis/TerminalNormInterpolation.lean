import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace MF25.TerminalNormInterpolation
open Polynomial

/-- Any listed good fibres suffice. We never need a claim about fibres at
points where either expression has a pole. -/
theorem cross_eq_of_samples {K : Type*} [Field K] (P Q A B : K[X])
    (samples : Finset K) (bound : ℕ)
    (hb₁ : P.natDegree+B.natDegree ≤ bound)
    (hb₂ : A.natDegree+Q.natDegree ≤ bound)
    (hcount : bound < samples.card)
    (same : ∀ x ∈ samples, P.eval x * B.eval x = A.eval x * Q.eval x) :
    P*B=A*Q := by
  classical
  by_contra h
  have hn : P*B-A*Q ≠ 0 := sub_ne_zero.mpr h
  have small : (P*B-A*Q).natDegree ≤ bound :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans hb₁) (natDegree_mul_le.trans hb₂))
  have roots : samples.val ⊆ (P*B-A*Q).roots := by
    intro x hx
    apply (Polynomial.mem_roots hn).2
    simpa [Polynomial.IsRoot,sub_eq_zero] using same x hx
  exact (Nat.not_lt_of_ge ((Polynomial.card_le_degree_of_subset_roots roots).trans small)) hcount

theorem sample_budget : max (5163+1525) (5348+1577) < 6926 := by decide
#print axioms cross_eq_of_samples
/-- Thirty-seven evaluations determine each coefficient of the elliptic
coordinate readout of degrees at most 36 and 34. -/
theorem elliptic_samples {K : Type*} [Field K] (P Q : K[X])
    (samples : Finset K) (hp : P.natDegree ≤ 36) (hq : Q.natDegree ≤ 36)
    (hsize : 37 ≤ samples.card) (h : ∀ x ∈ samples, P.eval x=Q.eval x) : P=Q := by
  have test := cross_eq_of_samples P 1 Q 1 samples 36
    (by simpa using hp) (by simpa using hq) (by omega) (by simpa using h)
  simpa using test

#print axioms elliptic_samples
#print axioms sample_budget
end MF25.TerminalNormInterpolation
