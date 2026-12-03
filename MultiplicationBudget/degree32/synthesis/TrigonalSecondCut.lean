import Mathlib.Tactic

namespace MF25.TrigonalSecondCut
variable {F : Type*} [Field F]

private def cubic (a b c d x : F) := a*x^3+b*x^2+c*x+d
private def quad (a b c x : F) := a*x^2+b*x+c
private def L (a b c u v w : F) := c*u^2-a*w*u-b*v*u+a*v^2
private def M (a b d u v w : F) := d*u^2-b*w*u+a*v*w

/-- The two actual common equations force a linear recovery equation even
at a vanishing leading coefficient of the quadratic. -/
theorem linear_recovery (a b c d u v w x : F)
    (hf : cubic a b c d x=0) (hg : quad u v w x=0) :
    L a b c u v w*x + M a b d u v w = 0 := by
  unfold cubic at hf
  unfold quad at hg
  unfold L M
  linear_combination u^2*hf-(a*u*x+b*u-a*v)*hg

theorem unique_coordinate (l m x y : F) (hl : l≠0) (hx : l*x+m=0) (hy : l*y+m=0) :
    x=y := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left hl
  linear_combination hx-hy

theorem projection_degrees : 198+2*9+4*36+63=423 := by decide

#print axioms linear_recovery
#print axioms unique_coordinate
#print axioms projection_degrees
end MF25.TrigonalSecondCut
