import Mathlib.Tactic

namespace MF25.AShiftLeading

variable {K : Type*} [Field K] [CharZero K]

theorem first_system (p q u w T g : K)
    (ht : T = 2*u*w) (hp : 2*(1-g)*u = p) (hq : 2*(1-g)*w = q)
    (he : 2*T*g + 2*p*q - 3*(p*w + q*u) + 4*u*w = 0)
    (hne : 4*T ≠ 3*p*q) :
    g = 0 ∧ 2*u = p ∧ 2*w = q ∧ p*q ≠ 0 ∧ 2*T = p*q := by
  rw [ht, ← hp, ← hq] at he hne
  have huw : u*w ≠ 0 := by
    intro hz
    apply hne
    linear_combination (8 - 12*(1-g)^2)*hz
  have hg : g = 0 := by
    by_contra hn
    apply mul_ne_zero (pow_ne_zero 2 hn) huw
    linear_combination he / 8
  rw [hg, sub_zero, mul_one] at hp hq
  refine ⟨hg, hp, hq, ?_, ?_⟩
  · rw [← hp, ← hq, mul_mul_mul_comm]
    exact mul_ne_zero (mul_ne_zero two_ne_zero two_ne_zero) huw
  · rw [ht, ← hp, ← hq]
    ring

theorem second_system (p q g u w : K) (hpq : p*q ≠ 0)
    (hu : 2*g*u + 3*p/4 - u = 0) (hw : 2*g*w + 3*q/4 - w = 0)
    (hs : 2*p*q - p*w - q*u = 0)
    (he : -4*g*p*w - 8*g*q*u + p*w + q*u = 0) : False := by
  have hc : p*w = q*u := by linear_combination 4*(w*hu - u*hw)/3
  apply hpq
  linear_combination 2*he + 4*p*hw + 8*q*hu - 4*hs - 2*hc

theorem third_system (p q g u w : K) (hpq : p*q ≠ 0)
    (hu : 2*g*u - u = 0) (hw : 2*g*w - w = 0)
    (hs : p*w + q*u = 0)
    (he : (1 - 4*g - 8*g^2)*p*w + (1 - 8*g + 8*g^2)*q*u = 0) :
    u = 0 ∧ w = 0 := by
  have hw0 : w = 0 := by
    apply (mul_eq_zero.mp (show p*w = 0 from ?_)).resolve_left (left_ne_zero_of_mul hpq)
    linear_combination (-he - hs - (4*g + 4)*p*hw + (4*g - 2)*q*hu) / 2
  rw [hw0, mul_zero, zero_add] at hs
  exact ⟨(mul_eq_zero.mp hs).resolve_left (right_ne_zero_of_mul hpq), hw0⟩

#print axioms first_system
#print axioms second_system
#print axioms third_system

end MF25.AShiftLeading
