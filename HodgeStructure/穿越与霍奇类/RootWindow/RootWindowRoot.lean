import RootWindowSolve

namespace RootWindow

open Finset
open scoped Classical

variable {k : Type*} [Field k]
theorem solve_all {s t : k} (h : s ≠ 0 ∨ t ≠ 0) (c : k) :
    ∃ m n, root s t m n = c ∧
      ∀ u, delta (prod3 s t (m-u*s) (n-u*t)) = c^2 := by
  obtain ⟨m,n,e⟩ := solve h c
  exact ⟨m,n,e,fun u => by rw [factor,correction,e]⟩

theorem reverse_factor (s t m n : k) :
    delta (prod3 m n s t) = (root s t m n)^2 := by
  rw [factor,reverse,neg_sq]

end RootWindow
