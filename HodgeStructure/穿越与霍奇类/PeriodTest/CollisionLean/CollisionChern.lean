import Mathlib.Tactic.Ring

/-! Integer polynomial identities used with the splitting principle. -/

namespace Collision.Chern

variable {R : Type*} [CommRing R]

def e₁ (a b c d : R) := a + b + c + d
def e₂ (a b c d : R) := a*b + a*c + a*d + b*c + b*d + c*d
def e₃ (a b c d : R) := a*b*c + a*b*d + a*c*d + b*c*d
def e₄ (a b c d : R) := a*b*c*d

theorem symmetric_cube (v w : R) :
    e₁ (3*v) (2*v+w) (v+2*w) (3*w) = 6*(v+w) ∧
    e₂ (3*v) (2*v+w) (v+2*w) (3*w) = 11*(v+w)^2 + 10*(v*w) ∧
    e₃ (3*v) (2*v+w) (v+2*w) (3*w) = 6*(v+w)^3 + 30*(v*w)*(v+w) ∧
    e₄ (3*v) (2*v+w) (v+2*w) (3*w) = 9*(v*w)*(2*(v+w)^2+v*w) := by
  simp only [e₁, e₂, e₃, e₄]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem twist (a b c d h : R) :
    e₁ (a+h) (b+h) (c+h) (d+h) = 4*h + e₁ a b c d ∧
    e₂ (a+h) (b+h) (c+h) (d+h) = 6*h^2 + 3*h*e₁ a b c d + e₂ a b c d ∧
    e₃ (a+h) (b+h) (c+h) (d+h) =
      4*h^3 + 3*h^2*e₁ a b c d + 2*h*e₂ a b c d + e₃ a b c d ∧
    e₄ (a+h) (b+h) (c+h) (d+h) =
      h^4 + h^3*e₁ a b c d + h^2*e₂ a b c d + h*e₃ a b c d + e₄ a b c d := by
  simp only [e₁, e₂, e₃, e₄]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Four Chern classes with the relations of a surface and the dual plane. -/
theorem twisted_cube (v w u h : R)
    (hs : v+w = u) (hp : v*w = u^2) (hu : u^3 = 0) (hh : h^3 = 0) :
    e₁ (3*v+h) (2*v+w+h) (v+2*w+h) (3*w+h) = 4*h+6*u ∧
    e₂ (3*v+h) (2*v+w+h) (v+2*w+h) (3*w+h) = 6*h^2+18*h*u+21*u^2 ∧
    e₃ (3*v+h) (2*v+w+h) (v+2*w+h) (3*w+h) = 18*h^2*u+42*h*u^2 ∧
    e₄ (3*v+h) (2*v+w+h) (v+2*w+h) (3*w+h) = 21*h^2*u^2 := by
  obtain ⟨t₁,t₂,t₃,t₄⟩ := twist (3*v) (2*v+w) (v+2*w) (3*w) h
  obtain ⟨s₁,s₂,s₃,s₄⟩ := symmetric_cube v w
  have h4 : h^4 = 0 := by rw [show (4:ℕ) = 3+1 by rfl, pow_succ, hh, zero_mul]
  have u4 : u^4 = 0 := by rw [show (4:ℕ) = 3+1 by rfl, pow_succ, hu, zero_mul]
  have uz : 30*(u^2)*u = 0 := by rw [mul_assoc, ← pow_succ, hu, mul_zero]
  have uz' : 9*u^2*(2*u^2+u^2) = 0 := by
    rw [show 9*u^2*(2*u^2+u^2) = 27*u^4 by ring, u4, mul_zero]
  simp only [t₁,t₂,t₃,t₄,s₁,s₂,s₃,s₄,hs,hp,hu,hh,h4,uz,uz']
  exact ⟨trivial, by ring, by ring, by ring⟩

def kernelC₃ (h k u : R) :=
  (18*h^2*u+42*h*u^2) - (h+3*k)*(6*h^2+18*h*u+21*u^2)
    + (h+3*k)^2*(4*h+6*u) - (h+3*k)^3

def prim (h k : R) := h^2 - 3*h*k + 9*k^2

theorem kernel_formula (h k u : R) :
    kernelC₃ h k u = kernelC₃ h k 0 + (6*prim h k)*u + (21*h-63*k)*u^2 := by
  unfold kernelC₃ prim
  ring

/-- In the basis (1,u,u^2) of the dual plane, the top coefficient
of the incidence product is the sum of line classes. -/
theorem line_sum (h k u : R) (hu : u^3 = 0) :
    (k+u)*kernelC₃ h k u =
    k*kernelC₃ h k 0 + (kernelC₃ h k 0 + k*(6*prim h k))*u
       + (6*h^2+3*h*k-9*k^2)*u^2 := by
  rw [kernel_formula h k u]
  calc
    _ = k*kernelC₃ h k 0 + (kernelC₃ h k 0 + k*(6*prim h k))*u
       + (6*h^2+3*h*k-9*k^2)*u^2 + (21*h-63*k)*u^3 := by unfold prim; ring
    _ = _ := by rw [hu, mul_zero, add_zero]

theorem corrected_sum (h k : R) :
    3*(6*h^2+3*h*k-9*k^2) - 21*h^2 = -3*prim h k := by
  unfold prim
  ring

theorem primitive (h k : R) (hh : h^3 = 0) (hk : k^3 = 0) :
    (h+3*k)*prim h k = 0 := by
  unfold prim
  rw [show (h+3*k)*(h^2-3*h*k+9*k^2) = h^3 + 27*k^3 by ring, hh, hk, mul_zero, add_zero]

theorem two_traces (h k : R) :
    21*(3*h)^2 = 189*h^2 ∧
    3*(6*(3*h)^2+3*(3*h)*k-9*k^2) - 189*h^2 = -27*(h^2-h*k+k^2) ∧
    3*(6*(3*k)^2+3*(3*k)*h-9*h^2) - 189*k^2 = -27*(h^2-h*k+k^2) := by
  exact ⟨by ring, by ring, by ring⟩

theorem primitive_self (h k : R) (hh : h^3 = 0) (hk : k^3 = 0) :
    (h^2-h*k+k^2)^2 = 3*h^2*k^2 := by
  rw [show (h^2-h*k+k^2)^2 = 3*h^2*k^2 + h^3*(h-2*k)+k^3*(k-2*h) by ring,
    hh,hk,zero_mul,zero_mul,add_zero,add_zero]

/-- The adjunction expansion for a surface times the plane.
Here b and c are the second and first Chern classes of the surface. -/
theorem euler_row (b c h k : R) :
    (h+3*k)*((3*b*k+3*c*k^2) - (h+3*k)*(b+3*c*k+3*k^2)
      + (h+3*k)^2*(c+3*k) - (h+3*k)^3)
    = (-h^2*b+h^3*c-h^4) + (-3*h*b+6*h^2*c-9*h^3)*k
      + (12*h*c-30*h^2)*k^2 + (9*c-45*h)*k^3 - 27*k^4 := by
  ring

theorem plane_numbers :
    (21:ℤ)*3^2 = 189 ∧ 12*3*3-30*3^2 = (-162:ℤ) ∧ 6-(-162) = (168:ℤ) ∧
    2*189-1 = (377:ℕ) ∧ (377+168-1)/168 = (3:ℕ) ∧ (189+168-1)/168 = (2:ℕ) := by
  decide

end Collision.Chern
