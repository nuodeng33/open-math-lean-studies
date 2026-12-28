module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! A four-class condition for coefficient rings. It applies unchanged to
ordinary parameters and to the two-parameter degeneration. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 900000

structure Grade (R : Type) [CommRing R] where
  pure : ℕ → R → Prop
  zero (j : ℕ) : pure j 0
  one : pure 0 1
  add {j : ℕ} {x y : R} : pure j x → pure j y → pure j (x+y)
  neg {j : ℕ} {x : R} : pure j x → pure j (-x)
  mul {i j : ℕ} {x y : R} : pure i x → pure j y → pure (i+j) (x*y)
  period {i j : ℕ} {x : R} : i % 4 = j % 4 → pure i x → pure j x

namespace Grade
variable {R : Type} [CommRing R] (g : Grade R) {p q : R[X]}

def Good (p : R[X]) := ∀ i, g.pure i (p.coeff i)

lemma sum {α : Type} (i : ℕ) (s : Finset α) (f : α → R)
    (h : ∀ j ∈ s, g.pure i (f j)) : g.pure i (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact g.zero i
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact g.add (h a (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma good_add (hp : g.Good p) (hq : g.Good q) : g.Good (p+q) := by
  intro i
  rw [coeff_add]
  exact g.add (hp i) (hq i)

lemma good_mul (hp : g.Good p) (hq : g.Good q) : g.Good (p*q) := by
  intro i
  rw [coeff_mul]
  refine g.sum i _ _ ?_
  intro j hj
  have he : j.1+j.2 = i := Finset.mem_antidiagonal.mp hj
  exact he ▸ g.mul (hp j.1) (hq j.2)

lemma mono {i : ℕ} {a : R} (ha : g.pure i a) : g.Good (C a*X^i) := by
  intro j
  rw [coeff_C_mul,coeff_X_pow]
  by_cases he : j = i
  · subst j; rw [ite_eq_left rfl,mul_one];exact ha
  rw [ite_eq_right he,mul_zero]
  exact g.zero j

lemma constant {a : R} (ha : g.pure 0 a) : g.Good (C a) := by
  simpa using g.mono ha

lemma high {i : ℕ} (hi : i % 4 = 0) : g.Good (X^i) := by
  simpa using g.mono (g.period (i:=0) (j:=i) hi.symm g.one)

end Grade
end
end MultiplicationBudget.StagesB
