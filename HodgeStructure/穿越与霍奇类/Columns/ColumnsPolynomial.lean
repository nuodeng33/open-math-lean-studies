import ColumnsBounds
import Mathlib.Algebra.Polynomial.Coeff

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

variable {s : Finset R} {Cs : List (Col R)}

noncomputable def chart (w : ℕ → ℤ) (u : List ℕ) : Polynomial ℤ :=
  (u.map (fun x => Polynomial.C (w x) + Polynomial.X)).prod

theorem readout (w : ℕ → ℤ) (u : List ℕ) (j : ℕ) :
    (chart w u).coeff j = coeff w u j := by
  induction u generalizing j with
  | nil => simp [chart,coeff,Polynomial.coeff_one]
  | cons q u ih =>
    change ((Polynomial.C (w q) + Polynomial.X) * chart w u).coeff j = _
    rw [add_mul,Polynomial.coeff_add,Polynomial.coeff_C_mul,ih]
    cases j with
    | zero => rw [Polynomial.coeff_X_mul_zero,add_zero,coeff]
    | succ j => rw [Polynomial.coeff_X_mul,ih,coeff]

theorem sheet (w : ℕ → ℤ) (u : List ℕ) (j : ℕ) :
    paid w u j = (j.factorial:ℤ) * (chart w u).coeff j := by
  rw [paid,readout]

end Columns
