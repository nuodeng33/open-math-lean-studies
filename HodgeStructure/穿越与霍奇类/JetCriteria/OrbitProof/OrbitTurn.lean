import Mathlib.Algebra.Module.LinearMap.Basic

import Mathlib.Tactic.Abel
namespace OrbitTurn

variable {M : Type*} [AddCommGroup M]
  (s r : M →+ M) (x : M)

theorem twist (fix : s x=x) (dihedral : ∀ a, s (r a)=r (r (s a))) :
    r x - s (r x) = r x - r (r x) := by
  rw [dihedral,fix]

theorem read (rot : r (r (r x))=x) (tr : x+r x+r (r x)=0) :
    r (r (r x - r (r x))) - r (r x - r (r x))=x+x+x := by
  simp only [map_sub,rot]
  have h : r (r x)=-(x+r x) := (neg_eq_of_add_eq_zero_right tr).symm
  rw [h]
  abel

theorem detect (fix : s x=x) (dihedral : ∀ a, s (r a)=r (r (s a)))
    (rot : r (r (r x))=x) (tr : x+r x+r (r x)=0) (nz : x+x+x≠0) :
    r x - s (r x) ≠ 0 := by
  rw [twist s r x fix dihedral]
  intro h
  have z := read r x rot tr
  rw [h,map_zero,map_zero,sub_self] at z
  exact nz z.symm

end OrbitTurn