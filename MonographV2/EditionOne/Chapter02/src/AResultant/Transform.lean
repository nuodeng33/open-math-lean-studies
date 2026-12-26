module

public import AResultant.Bounds
public import Mathlib.RingTheory.Coprime.Lemmas

/-! A-QUADRIC-INFINITY §2. The row operation and the degree of its residual polynomial. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

variable {R : Type*} [CommRing R]

def shifted (f g : R[X]) (c t : R) := C t * f + g * C c

/-- Simultaneous substitution in all five rows of the first block. -/
theorem shifted_resultant (f g : R[X]) (c t : R) (hg : g.natDegree ≤ 5) :
    resultant (shifted f g c t) g 6 5 = t^5 * resultant f g 6 5 := by
  rw [shifted,resultant_add_mul_left _ _ _ _ _ (by simp) hg,resultant_C_mul_left]

theorem divide8 [IsDomain R] (f g : R[X]) (c t : R) (hc : c ≠ 0)
    (ht : IsCoprime c t) (hg : g.natDegree ≤ 5)
    (hz : ∀ k ≤ 6, c ^ dz k ∣ (shifted f g c t).coeff k)
    (hy : ∀ k ≤ 5, c ^ ey k ∣ g.coeff k) :
    c ^ 8 ∣ resultant f g 6 5 := by
  have ha := factor8 _ g c hc hz hy
  rw [shifted_resultant _ _ _ _ hg] at ha
  exact IsCoprime.dvd_of_dvd_mul_left ht.pow ha

theorem quotient_degree [IsDomain R] (c p q : R[X]) (hc : c.natDegree = 2)
    (hp : p.natDegree ≤ 38) (he : p = c^8 * q) : q.natDegree ≤ 22 := by
  by_cases hq : q = 0
  · simp [hq]
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  rw [he,natDegree_mul (pow_ne_zero _ hc0) hq,natDegree_pow,hc] at hp
  omega

end
end MultiplicationBudget.AResultant
