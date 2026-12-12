import Mathlib.Tactic

namespace MF25.ReflectionOcticAlphaPole

variable {K : Type*} [Field K] [CharZero K]

theorem reciprocal (x z H h₁ h₀ : K) (hx : x*z = 1)
    (he : -H*x^2/6 + h₁*x + h₀ = 0) : x*H = 6*(h₁ + z*h₀) := by
  linear_combination -6*z*he + (6*h₁ - H*x)*hx

theorem normalized_branch (a b u f n T : K) (hu : u = 8*b)
    (hf : -8*a + u*f = 0) (hn : n = -120*a*b)
    (he : 40*a*b - n/3 + u*(2*T + 3*(a + b*f)) = 0) :
    a = b*f ∧ (b = 0 ∨ 8*b*f + T = 0) := by
  rw [hu] at hf
  have ha : a = b*f := by linear_combination -hf / 8
  rw [hn, hu, ha] at he
  have h : b * (8*b*f + T) = 0 := by linear_combination he / 16
  exact ⟨ha, mul_eq_zero.mp h⟩

theorem zero_branch (a b u f n T t P Q : K) (hu : u = 8*b)
    (hf : -8*a + u*f = 0) (hn : n = -120*a*b)
    (he : 40*a*b - n/3 + u*(2*T + 3*(a + b*f)) = 0)
    (ht : 20*b = t + 1) (hT : T = 0)
    (hq : 40*a - 2*f*(t+1) + 60*b^2*P - P/3 + Q = 0)
    (hlin : -2*f/3 + 2*T = 0) (hpq : P*Q = 0) (hc : T = 20*b^3*P + b*Q) :
    a = 0 ∧ f = 0 ∧ n = 0 ∧ P = 0 ∧ Q = 0 := by
  have hfa : f = 0 := by linear_combination 3*hT - 3*hlin / 2
  have ha := (normalized_branch a b u f n T hu hf hn he).1
  rw [hfa, mul_zero] at ha
  rw [ha, mul_zero, zero_mul] at hn
  rw [← ht, ha, hfa] at hq
  have hp : P = 0 := by
    by_contra hpn
    have hQ := (mul_eq_zero.mp hpq).resolve_left hpn
    rw [hT, hQ, mul_zero, add_zero] at hc
    have hb : b = 0 := by
      by_contra hbn
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hbn)) hpn hc.symm
    rw [hQ, hb] at hq
    apply hpn
    linear_combination -3*hq
  rw [hp] at hq
  exact ⟨ha, hfa, hn, hp, by linear_combination hq⟩

#print axioms reciprocal
#print axioms normalized_branch
#print axioms zero_branch

end MF25.ReflectionOcticAlphaPole
