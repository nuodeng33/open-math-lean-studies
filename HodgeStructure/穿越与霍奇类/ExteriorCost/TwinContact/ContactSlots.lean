import ContactStep

namespace TwinContact
variable {R : Type*} [CommRing R]
abbrev Big (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) (Cell R)

def slots (n : ℕ) (A : ℕ → Cell R) : Big R n :=
  Matrix.diagonal fun i => A i.val

def down (n : ℕ) (P : ℕ → Cell R) : Big R n :=
  Matrix.of fun i j => if i.val = j.val+1 then P j.val else 0

def up (n : ℕ) (Q : ℕ → Cell R) : Big R n :=
  Matrix.of fun i j => if j.val = i.val+1 then Q i.val else 0

variable {n : ℕ}
theorem down_right (P : ℕ → Cell R) (M : Big R n) (i j : Fin n) :
    (M*down n P) i j =
    if h : j.val+1<n then M i ⟨_,h⟩ * P j.val else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j.val+1<n
  · let t : Fin n := ⟨_,h⟩
    rw [dite_eq_left h,Finset.sum_eq_single t]
    · simp [down,t]
    · intro a _ ne
      rw [down,Matrix.of_apply,ite_eq_right,mul_zero]
      exact fun e => ne (Fin.ext e)
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    rw [down,Matrix.of_apply,ite_eq_right,mul_zero]
    omega

theorem down_left (P : ℕ → Cell R) (M : Big R n) (i j : Fin n) :
    (down n P * M) i j =
    if 0<i.val then P (i.val-1) * M ⟨i.val-1,by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : 0<i.val
  · let t : Fin n := ⟨i.val-1,by omega⟩
    rw [ite_eq_left h,Finset.sum_eq_single t]
    · simp [down,t,Nat.sub_add_cancel h]
    · intro a _ ne
      rw [down,Matrix.of_apply,ite_eq_right,zero_mul]
      intro e
      exact ne (Fin.ext (show a.val=i.val-1 by omega))
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    rw [down,Matrix.of_apply,ite_eq_right,zero_mul]
    omega

theorem slot_mul (A : ℕ → Cell R) (M : Big R n) (i j : Fin n) :
    (slots n A * M) i j = A i.val * M i j :=
  Matrix.diagonal_mul ..

theorem mul_slot (A : ℕ → Cell R) (M : Big R n) (i j : Fin n) :
    (M * slots n A) i j = M i j * A j.val :=
  Matrix.mul_diagonal ..

theorem at_slot (A : ℕ → Cell R) (i j : Fin n) :
    slots n A i j = if i=j then A i.val else 0 :=
  Matrix.diagonal_apply ..

end TwinContact
