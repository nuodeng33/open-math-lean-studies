import Mathlib.Tactic.Ring

namespace PFThree

section
variable {R : Type} [CommRing R]
  (x y a b c w d : R)
  (sx : x^2=0) (sy : y^2=0) (sa : a^2=0) (sb : b^2=0) (sc : c^2=0) (sw : w^2=0)

def period := (x-a)*(c-d*y)*(b-w)
def weight := (x+d*y)+(a+d*b)+(c+d*w)
def allPoints := x*y*a*b*c*w

include sx sy sa sb sc sw in
theorem primitive : period x y a b c w d * weight x y a b c w d = 0 := by
  calc
    _ = (x^2-a^2)*(c-d*y)*(b-w) + (x-a)*(c^2-d^2*y^2)*(b-w)
       + d*(x-a)*(c-d*y)*(b^2-w^2) := by unfold period weight;ring
    _ = 0 := by rw [sx,sy,sa,sb,sc,sw];ring

include sx sy in
theorem p1 : period x y a b c w d*(x*y) = x*y*(a*(c*w)-(a*b)*c) := by
  calc
    _ = x*y*(a*(c*w)-(a*b)*c) + (b-w)*(x^2*y*(c-d*y)+x*d*a*y^2) := by
          unfold period
          ring
    _ = _ := by rw [sx,sy];ring

include sa sb in
theorem p2 : period x y a b c w d*(a*b) = a*b*(d*(x*y)*w-x*(c*w)) := by
  calc
    _ = a*b*(d*(x*y)*w-x*(c*w))+(c-d*y)*(x*a*b^2-a^2*b*(b-w)) := by
      unfold period
      ring
    _ = _ := by rw [sa,sb];ring

include sc sw in
theorem p3 : period x y a b c w d*(c*w) = d*c*w*(y*(a*b)-(x*y)*b) := by
  calc
    _ = d*c*w*(y*(a*b)-(x*y)*b) +
      (x-a)*(c^2*w*(b-w)+d*y*c*w^2) := by unfold period;ring
    _ = _ := by rw [sc,sw];ring

include sx sy sa sb sc sw in
theorem sixMixed :
    let u := period x y a b c w d
    let r := d*allPoints x y a b c w
    u*(x*y)*(a+d*b)=r ∧ u*(x*y)*(c+d*w)= -r ∧
    u*(a*b)*(x+d*y)= -r ∧ u*(a*b)*(c+d*w)=r ∧
    u*(c*w)*(x+d*y)=r ∧ u*(c*w)*(a+d*b)= -r := by
  dsimp only
  rw [p1 x y a b c w d sx sy,p2 x y a b c w d sa sb,p3 x y a b c w d sc sw]
  unfold allPoints
  repeat' constructor
  all_goals ring_nf
  all_goals simp [sx,sy,sa,sb,sc,sw]

include sx sy sa sb sc sw in
theorem oddReadout :
    period x y a b c w d *
      (x*y*(b+w)+a*b*(y+w)+c*w*(y+b)) = -allPoints x y a b c w := by
  rw [mul_add,mul_add,←mul_assoc _ (x*y),←mul_assoc _ (a*b),←mul_assoc _ (c*w)]
  rw [p1 x y a b c w d sx sy,p2 x y a b c w d sa sb,p3 x y a b c w d sc sw]
  unfold allPoints
  ring_nf
  simp [sy,sb,sw]

end
end PFThree
