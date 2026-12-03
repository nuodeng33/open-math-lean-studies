import Mathlib.Tactic
namespace MF25.QuarticSingularDeep
variable {K : Type*} [Field K] [CharZero K]

theorem principal_ratio (a b n r d : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (mixed : 2*n*d=160*a*b) (evenSlot : 16*a*b*(r^3-5)+n*d=0) :
    r=0 ∧ n*d=80*a*b := by
  have hm : n*d=80*a*b := by linear_combination (1/2:K)*mixed
  have hr : r^3=0 := by
    have h : (16*a*b)*r^3=0 := by linear_combination evenSlot-hm
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
  exact ⟨pow_eq_zero hr,hm⟩

/-- Removing a constant from the exact mean yields a purely lower
second coefficient modulo the true eight-degree output space. -/
theorem false_component {R : Type*} [CommRing R] (c d m s t : R) :
    c*(d+m)^2+s*d+t = d^2*c+d*(2*m*c+s)+(t+c*m^2) := by ring

#print axioms principal_ratio
#print axioms false_component
end MF25.QuarticSingularDeep
