import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-!
A two-term modification in the actual ring, without completing the ring
or extracting square roots of individual coefficients.
-/

namespace BranchNorm

variable {R : Type*} [CommRing R]

theorem near_unit {I : Ideal R} (hi : I ≤ Ring.jacobson R) {u : R}
    (hu : u - 1 ∈ I) : IsUnit u :=
  Ideal.isUnit_of_sub_one_mem_jacobson _ (hi hu)

theorem move {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {a b u : R} (ha : a ∈ I) (hb : b ∈ I) (hu : u - 1 ∈ I) (h : R) :
    ∃ x y : R, x - 1 ∈ I ∧ y - 1 ∈ I ∧
      x * a + y * b = a + b ∧ x * y * u = (u + h * (a + b)) * y ^ 2 := by
  have hv : u + h * a - 1 ∈ I := by
    rw [show u + h * a - 1 = u - 1 + h * a by ring]
    exact I.add_mem hu (I.mul_mem_left h ha)
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp (near_unit hi hv)
  refine ⟨(u + h * (a + b)) * w, u * w, ?_, ?_, ?_, ?_⟩
  · rw [← hw]
    rw [show (u + h * (a+b)) * w - (u+h*a)*w = w*h*b by ring]
    exact I.mul_mem_left _ hb
  · rw [← hw]
    rw [show u * w - (u+h*a)*w = -(w*h)*a by ring]
    exact I.mul_mem_left _ ha
  · calc
      _ = (a+b) * ((u + h*a) * w) := by ring
      _ = a+b := by rw [hw, mul_one]
  · ring

end BranchNorm
