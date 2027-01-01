import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.Ring

namespace KSBridge

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem near_one (u : R) (hu : u ∈ maximalIdeal R) : IsUnit (1 + u) := by
  simpa using isUnit_one_sub_self_of_mem_nonunits (-u) ((maximalIdeal R).neg_mem hu)

omit [IsLocalRing R] in
theorem unit_inverse {a : R} (ha : IsUnit a) :
    ∃ b : R, IsUnit b ∧ a * b = 1 := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨↑u⁻¹, (u⁻¹).isUnit, u.val_inv⟩

theorem one_pair {u v : R} (hu : u ∈ maximalIdeal R) (hv : v ∈ maximalIdeal R)
    (t : R) :
    ∃ l r : R, IsUnit l ∧ IsUnit r ∧ l*u + r*v = u+v ∧
      l*r = (1+t*(u+v))*r^2 ∧ l-r=t*(u+v)*r := by
  have h : IsUnit (1 + t*u) := near_one _ ((maximalIdeal R).mul_mem_left t hu)
  have k : IsUnit (1 + t*(u+v)) :=
    near_one _ ((maximalIdeal R).mul_mem_left t ((maximalIdeal R).add_mem hu hv))
  obtain ⟨r, hr, e⟩ := unit_inverse h
  refine ⟨(1+t*(u+v))*r,r,k.mul hr,hr,?_,by ring,by ring⟩
  calc
    _ = ((1+t*u)*r)*(u+v) := by ring
    _ = u+v := by rw [e, one_mul]

end KSBridge
