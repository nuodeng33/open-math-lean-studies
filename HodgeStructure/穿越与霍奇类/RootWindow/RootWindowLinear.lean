import RootWindowRoot

namespace RootWindow

open Finset
open scoped Classical

variable {R : Type*} [CommRing R]
theorem root_kernel (s t m n u : R) :
    prod3 s t (m-u*s) (n-u*t) = prod3 s t m n - u • prod3 s t s t := by
  ext <;> simp [prod3] <;> ring

theorem first_jet {a b s t : R} (h : s*a + t*b = 0) (m n da db : R) :
    (m*a+n*b)*(s*da+t*db) = -root s t m n*(a*db-b*da) := by
  unfold root
  linear_combination (m*da+n*db)*h

end RootWindow
