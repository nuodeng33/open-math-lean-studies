import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.ALinearHead

variable {K : Type*} [Field K] [CharZero K]

def head (u r : K) :=
  4*u^3*(2*u^3 + 2*u^2*r - 4*u^2 - 3/2*u*r^2 + 12*u*r - 14*u +
    r^3/4 - 3*r^2 + 10*r - 8)

theorem factorization {u r : K} (hu : u ≠ 0) (hr : r = 3*u + 4 + 1/u) :
    head u r = (u+1)^4*(5*u^2 - 4*u + 1) := by
  unfold head
  rw [hr]
  field_simp
  ring

theorem unique_solution {u r : K} (hu : u ≠ 0) (hr : r = 3*u + 4 + 1/u)
    (hz : head u r = 0) (hn : ∀ y : K, y^2 ≠ -1) : u = -1 ∧ r = 0 := by
  rw [factorization hu hr] at hz
  have hq : 5*u^2 - 4*u + 1 ≠ 0 := by
    intro he
    apply hn (5*u-2)
    linear_combination 5*he
  have hp := (mul_eq_zero.mp hz).resolve_right hq
  have h : u = -1 := by
    have he : u+1 = 0 := Classical.byContradiction fun h => pow_ne_zero 4 h hp
    linear_combination he
  exact ⟨h, by rw [hr, h]; norm_num⟩

/-- The second remainder forces t = n, which makes v a multiple of eight. -/
theorem order_obstruction {n v t : ℤ} (ht : t = n)
    (he : 17*n = v + 8*n + t) (hv : Odd v) : False := by
  obtain ⟨k, hk⟩ := hv
  omega

/-- An even offset between t and n still forces v to be even. -/
theorem shifted_order_obstruction {n l v t : ℤ} (ht : t = n + 2*l)
    (he : 17*n = v + 8*n + t) (hv : Odd v) : False := by
  obtain ⟨k, hk⟩ := hv
  omega

theorem ninth_vanishing {A r : K} (hr : r^9 = 0)
    (he : 512*A + 969*r^8 - 408*r^7 + 182*r^6 - 88*r^5 + 48*r^4 -
      32*r^3 + 32*r^2 - 128*r = 0) : A = 0 ∧ r = 0 := by
  have hz : r = 0 := Classical.byContradiction fun h => pow_ne_zero 9 h hr
  subst r
  refine ⟨?_, rfl⟩
  linear_combination he/512

#print axioms factorization
#print axioms unique_solution
#print axioms order_obstruction
#print axioms shifted_order_obstruction
#print axioms ninth_vanishing

end MF25.ALinearHead
