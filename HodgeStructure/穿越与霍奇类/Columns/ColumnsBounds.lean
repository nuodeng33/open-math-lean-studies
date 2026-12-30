import ColumnsMatch

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

variable {s : Finset R} {Cs : List (Col R)}

theorem paid_step (w : ℕ → ℤ) (q j : ℕ) (u : List ℕ) :
    paid w (q::u) j = w q * paid w u j + j * paid w u (j-1) := by
  cases j with
  | zero => simp [paid,coeff]
  | succ j =>
    simp only [paid,coeff,Nat.factorial_succ,Nat.succ_sub_one,Nat.cast_mul]
    ring

theorem paid_nil (w : ℕ → ℤ) (j : ℕ) : paid w [] j = p [] j := by
  cases j <;> simp [paid,p,coeff]

theorem lower (g : valid m u) (s : j ≤ m) :
    paid (fun x => (x:ℤ)-m) u j ≤ p u j := by
  induction u generalizing j with
  | nil => exact le_of_eq (paid_nil _ _)
  | cons q u ih =>
    obtain ⟨l,r⟩ := intro_head g
    rw [paid_step,recurrence]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ih r (by omega)) (by omega))
    exact le_trans (mul_le_mul_of_nonneg_left (ih r s) (by omega : 0 ≤ (q:ℤ)-m))
      (mul_le_mul_of_nonneg_right (by omega) (pos r s))

theorem upper (g : valid m u) (s : j ≤ m) : p u j ≤ paid Nat.cast u j := by
  induction u generalizing j with
  | nil => exact le_of_eq (paid_nil _ _).symm
  | cons q u ih =>
    obtain ⟨l,r⟩ := intro_head g
    rw [paid_step,recurrence]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ih r (by omega)) (by omega))
    exact mul_le_mul (by omega) (ih r s) (pos r s) (by omega)

end Columns
