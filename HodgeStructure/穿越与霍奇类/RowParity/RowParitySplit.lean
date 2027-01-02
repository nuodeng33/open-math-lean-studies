import RowParityCells

namespace RowParity

open Finset
open scoped Classical

variable {ι κ B : Type*} {f : ι → κ → B} {u : Finset ι} {s : Finset κ}


theorem even_second {a b c : ℕ} (h : a + b = c) (hc : Even c) :
    Even b ↔ Even a := by
  rw [Nat.even_iff] at hc
  rw [Nat.even_iff,Nat.even_iff]
  omega

theorem split_good {j : κ} (hj : j ∉ s) (h : Good f u (insert j s)) (b : B) :
    Good f (u.filter fun x => f x j = b) s ∧ Good f (u.filter fun x => f x j ≠ b) s := by
  have h1 : Good f (u.filter fun x => f x j = b) s := by
    intro a
    rw [one_filter hj]
    exact h _
  refine ⟨h1,fun a => ?_⟩
  exact (even_second (row_partition (f := f) (s := s) (u := u) (fun x => f x j = b) a)
    (good_subset h (subset_insert _ _) a)).mpr (h1 a)

end RowParity
