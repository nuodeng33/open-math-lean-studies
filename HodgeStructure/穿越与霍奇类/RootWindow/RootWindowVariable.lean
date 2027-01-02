import RootWindowLinear

namespace RootWindow

open Finset
open scoped Classical

variable {k : Type*} [Field k]
theorem product_rule {a b s t : k} (h : s*a + t*b = 0) (m n da db u : k) :
    ((m-u*s)*a+(n-u*t)*b)*(s*da+t*db) = -root s t m n*(a*db-b*da) := by
  rw [first_jet h,correction]

theorem lift_one {a b s t : k} (h : s*a + t*b = 0) (hn : s ≠ 0 ∨ t ≠ 0)
    (c : k) : ∃ m n : k, ∀ u da db : k,
      root s t (m-u*s) (n-u*t) = c ∧
      delta (prod3 s t (m-u*s) (n-u*t)) = c^2 ∧
      ((m-u*s)*a+(n-u*t)*b)*(s*da+t*db) = -c*(a*db-b*da) := by
  obtain ⟨m,n,e,q⟩ := solve_all hn c
  exact ⟨m,n,fun u da db => ⟨(correction _ _ _ _ _).trans e, q u,
      by rw [product_rule h,e]⟩⟩

end RootWindow
