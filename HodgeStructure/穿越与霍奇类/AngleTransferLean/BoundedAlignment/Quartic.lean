import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BoundedAlignment

variable {K : Type*} [Field K]

def mid (t : K) := 1+18*t-27*t^2

def discriminant (a b c : K) := a^2*b^2-4*b^3-4*a^3*c-27*c^2+18*a*b*c

theorem cubic_branch (v t : K) :
    discriminant (-1) (-v) (t*v) = v*(4*v^2+mid t*v+4*t) := by
  unfold discriminant mid
  ring

theorem collision (t : K) :
    (mid t)^2 - 64*t = (t-1)*(9*t-1)^3 := by
  unfold mid
  ring

theorem regular (t r s : K) (p : r*s=t) (q : 4*(r+s) = -mid t)
    (ht : t ≠ 1) (h9 : 9*t ≠ 1) : r ≠ s := by
  intro h
  apply mul_ne_zero (sub_ne_zero.mpr ht) (pow_ne_zero 3 (sub_ne_zero.mpr h9))
  rw [← collision, show mid t = -(4*(r+s)) by rw [q, neg_neg], h, ← p, h]
  ring

theorem ratio (t r s : K) (p : r*s=t) (q : 4*(r+s) = -mid t) :
    (r+s)^2*(16*t)=r*s*(mid t)^2 := by
  rw [show mid t = -(4*(r+s)) by rw [q, neg_neg], p]
  ring

theorem rigidity (a b : Nat) (e : a+b+18=4*(2^2+1^2)) :
    a > 0 ∨ b > 0 := by omega

theorem middle (z u r s : K) (hz : z ≠ 0) (hu : u ≠ 0) :
    z^6*(1/z)*(1/z-r)*(1/z-s)*(1/u-1/z)^2 =
      (1/u^2)*z*(1-r*z)*(1-s*z)*(z-u)^2 := by
  field_simp

theorem product_change (A k : Nat) (w r x y : K) :
    (w*r)^A*(w*(w-x)*(w-y)*(w*r-w)^2)^k =
      (w^(A+3*k)*(w-x)^k*(w-y)^k)*(r^A*(r-1)^(2*k)) := by
  rw [show w*r-w=w*(r-1) by ring]
  simp only [mul_pow, pow_add, ← pow_mul]
  ring

theorem dickson (u v : K) :
    u^3+v^3 = (u+v)^3-3*(u*v)*(u+v) := by ring

theorem abelian_surface (v s : K) (hv : v ≠ 0) :
    (v+s/v)^3-3*s*(v+s/v)-1-s^3 = (v^3-1)*(v^3-s^3)/v^3 := by
  have h := dickson v (s/v)
  rw [mul_div_cancel₀ _ hv] at h
  rw [← h]
  field_simp
  ring

end BoundedAlignment
