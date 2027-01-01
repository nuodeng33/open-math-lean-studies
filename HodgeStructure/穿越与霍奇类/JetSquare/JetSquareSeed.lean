import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace JetSquare

open Polynomial

def Root (l : ℕ) (p : ℚ[X]) : Prop :=
  p.natDegree ≤ l ∧ p.coeff 0 = 1 ∧ X^(l+1) ∣ 1 + X - p^2

theorem seed : Root 0 1 := by
  unfold Root
  simp

noncomputable def step (l : ℕ) (p a : ℚ[X]) := p + X^(l+1)*C (a.coeff 0 / 2)

theorem step_zero (l : ℕ) {p : ℚ[X]} (a : ℚ[X]) (h : p.coeff 0 = 1) :
    (step l p a).coeff 0 = 1 := by
  unfold step
  rw [coeff_add,h, (X_dvd_iff.mp (dvd_mul_of_dvd_left
    (dvd_pow_self X (Nat.succ_ne_zero l)) (C (a.coeff 0/2)))),add_zero]

end JetSquare
