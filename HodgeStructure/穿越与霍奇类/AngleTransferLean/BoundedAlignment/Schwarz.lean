import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BoundedAlignment

variable {K : Type*} [Field K] [CharZero K]

def schwarz (p q r : K) : K := r/p - 3*q^2/(2*p^2)

def reference (f g h : K) : K := h/(2*f) - 5*g^2/(8*f^2)

def invariant (Q f g h : K) : K := (Q-reference f g h)/f

theorem base_change (f g h p q r : K) (hf : f ≠ 0) (hp : p ≠ 0) :
    reference (f*p^2) (g*p^3+2*f*p*q) (h*p^4+5*g*p^2*q+2*f*(q^2+p*r)) =
      reference f g h*p^2 + schwarz p q r := by
  unfold reference schwarz
  field_simp
  ring

theorem scalar_change (Q f g h p q r : K) (hf : f ≠ 0) (hp : p ≠ 0) :
    invariant (Q*p^2 + schwarz p q r) (f*p^2) (g*p^3+2*f*p*q)
      (h*p^4+5*g*p^2*q+2*f*(q^2+p*r)) = invariant Q f g h := by
  unfold invariant
  rw [base_change _ _ _ _ _ _ hf hp]
  field_simp
  ring

omit [CharZero K] in
theorem recover (u f : K) (hu : u ≠ 0) (hf : f ≠ 0) : u^2/(u^2/f) = f := by
  field_simp

theorem descend (Q f g h u p q r : K) (hf : f ≠ 0) (hu : u ≠ 0) (hp : p ≠ 0) :
    let R := invariant Q f g h
    let G := u^2/f
    ((u*p)^2/G = f*p^2) ∧
    (reference (f*p^2) (g*p^3+2*f*p*q) (h*p^4+5*g*p^2*q+2*f*(q^2+p*r)) +
      R*(f*p^2) = Q*p^2 + schwarz p q r) := by
  dsimp only
  constructor
  · rw [mul_pow, mul_div_right_comm, recover _ _ hu hf]
  · rw [← scalar_change _ _ _ _ p q r hf hp]
    unfold invariant
    rw [div_mul_cancel₀ _ (mul_ne_zero hf (pow_ne_zero 2 hp))]
    ring

theorem pole_coefficient (m : K) :
    (m*(m-1))/2 - 5*m^2/8 = (1-(1+m/2)^2)/2 := by ring

theorem branch_angle (γ e : K) :
    ((1-γ^2)/2)*e^2 + (1-e^2)/2 = (1-(e*γ)^2)/2 := by ring

end BoundedAlignment
