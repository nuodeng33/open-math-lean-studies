import Mathlib.Tactic

namespace MF25.QuarticSingularHead
variable {K : Type*} [Field K] [CharZero K]

theorem opposite_directions (p q u v : K) (hp : p ≠ 0) (hv : v ≠ 0)
    (h : q*u+p*v=0) : q*u-p*v ≠ 0 := by
  intro e
  apply (mul_ne_zero hp hv)
  linear_combination (1/2:K)*h-(1/2:K)*e

theorem resonance (k l a b : K) :
    let p := 2*k-a
    let q := 2*l-b
    let x := -3*p
    let y := 5*q
    let z := (b*x+a*y)/2-p*q
    z-l*x-k*y= -2*p*q := by dsimp; ring

theorem weak_axis (a m : K) (ha : a ≠ 0)
    (h6 : 4*a-m=0) (h3 : -18*a+(33/2)*m=0) : False := by
  apply ha
  linear_combination (11/32:K)*h6+(1/48:K)*h3

#print axioms opposite_directions
#print axioms resonance
#print axioms weak_axis
end MF25.QuarticSingularHead
