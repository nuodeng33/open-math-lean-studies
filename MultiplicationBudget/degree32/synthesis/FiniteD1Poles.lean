import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two cancellations needed for the B=0 pole sum 79, and the
constant quadratic angle at the six ordinary finite poles. -/
namespace MF25.FiniteD1Poles

variable {K : Type*} [Field K] [CharZero K]

/-- On the second B=0 initial system the would-be double pole drops. -/
theorem second_chart (u t s g l n : K) (hs : s ≠ 0) (hn : n ≠ 0)
    (h₁ : u*t=s^2*n) (h₂ : 2*u*g=s*n)
    (h₃ : 2*l*u*g+l*s*n+2*g*n=0) :
    l*u*t+l*s^2*n+t*n=0 := by
  have aux : (g+l*s)*n=0 := by
    linear_combination (h₃-l*h₂)/2
  have hg : g= -(l*s) := by
    have r := (mul_eq_zero.mp aux).resolve_right hn
    linear_combination r
  rw [hg] at h₂
  have he : s*(2*l*u+n)=0 := by linear_combination -h₂
  have hu := (mul_eq_zero.mp he).resolve_left hs
  linear_combination t*hu-l*h₁

omit [CharZero K] in
/-- On the sixth B=0 initial system the third low row fixes an orientation. -/
theorem sixth_chart (u v s t g a l n F R : K)
    (hl : l ≠ 0) (hg : g ≠ 0) (hn : n ≠ 0)
    (hu : a*F+n^2*(u*g-R)=0) (hv : -2*l*F+n^2*v*g=0)
    (hc : -4*l*a*F+2*l*n^2*R=0) (ht : 4*v*t=5*s^3*l) :
    8*u*t=5*s^3*a := by
  have e : (2*l*u-a*v)*(n^2*g)=0 := by
    linear_combination 2*l*hu-a*hv+hc
  have h := (mul_eq_zero.mp e).resolve_right (mul_ne_zero (pow_ne_zero 2 hn) hg)
  have r : l*(8*u*t-5*s^3*a)=0 := by linear_combination 4*t*h+a*ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left hl)

/-- The n=0 angular quadratic has two distinct roots over an algebraic closure. -/
theorem angular_simple (s b : K) (hb : b ≠ 0)
    (h : s^2+16*b*s-96*b^2=0) : 2*s+16*b ≠ 0 := by
  intro d
  have rel : s= -8*b := by linear_combination d/2
  rw [rel] at h
  have z : b^2=0 := by linear_combination -h/160
  exact pow_ne_zero 2 hb z

#print axioms second_chart
#print axioms sixth_chart
#print axioms angular_simple
end MF25.FiniteD1Poles
