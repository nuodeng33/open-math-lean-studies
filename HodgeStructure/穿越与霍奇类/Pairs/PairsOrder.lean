import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

noncomputable section
namespace RootBudget
open Polynomial
variable {K : Type} [Field K]
variable {n m : ℕ} {a b c : K[X]}

def Contact (n : ℕ) (a b : K[X]) : Prop :=
    X^n ∣ a^2 - (1+X)*b^2

def SameRoot (n : ℕ) (a b : K[X]) : Prop :=
    a.eval 0 = b.eval 0 ∧ b.eval 0 ≠ 0 ∧ Contact n a b

def Both (n : ℕ) (a b c : K[X]) : Prop :=
    SameRoot n a b ∧ SameRoot n b c ∧ X^n ∣ a - (1+X)*c

theorem polyDegree : ((1+X) : K[X]).natDegree = 1 := by
  simpa only [add_comm, map_one] using natDegree_X_add_C (1:K)

theorem oneX : (1+X:K[X]) ≠ 0 := by
  intro h
  have e := polyDegree (K := K)
  rw [h,natDegree_zero] at e
  omega

theorem noSquare (hb : b ≠ 0) : a^2 - (1+X)*b^2 ≠ 0 := by
  intro h
  have hd := congrArg natDegree (sub_eq_zero.mp h)
  rw [natDegree_pow,natDegree_mul oneX (pow_ne_zero 2 hb),
    polyDegree,natDegree_pow] at hd
  omega

theorem degree_of_contact (hb : b ≠ 0) (h : Contact n a b) :
    n ≤ max (2*a.natDegree) (1+2*b.natDegree) := by
  have hi := natDegree_le_of_dvd h (noSquare hb)
  rw [natDegree_X_pow] at hi
  apply hi.trans
  have hu := natDegree_sub_le (a^2) ((1+X)*b^2)
  rw [natDegree_pow,natDegree_mul oneX (pow_ne_zero 2 hb),polyDegree,natDegree_pow] at hu
  exact hu

theorem oneLimit (h : SameRoot n a b) (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) :
    n ≤ 2*m+1 := by
  have he : b ≠ 0 := fun e => h.2.1 (by rw [e,eval_zero])
  have hl := degree_of_contact he h.2.2
  omega


end RootBudget
