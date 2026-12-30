/-! Polynomial identities in the sharp compact-group maximum. -/
namespace QuarticSpecial
variable {R : Type} [Lean.Grind.CommRing R]

theorem chord (a b s t : R) (hs : a^2+s^2=1) (ht : b^2+t^2=1) :
    4-(a+b)^2-(s+t)^2=(a-b)^2+(s-t)^2 := by grind

theorem product (a b : R) :
    (2+a+b)^2-4*(1+a)*(1+b)=(a-b)^2 := by grind

def quotient (x : R) := 599+1068*x+945*x^2+432*x^3+81*x^4

theorem maximum (x : R) :
    3125-729*(1+x)^4*(1-x^2)=(3*x-2)^2*quotient x := by
  unfold quotient
  grind

theorem equality (x : R) (h : 3*x=2) :
    729*(1+x)^4*(1-x^2)=3125 := by
  have h0 := maximum x
  rw [h] at h0
  grind

theorem chord_center (a b c s t w : R)
    (hs : a^2+s^2=1) (ht : b^2+t^2=1) (h : a+b=2*c) (he : s+t=2*w) :
    4*(1-c^2-w^2)=(a-b)^2+(s-t)^2 := by
  have h0 := chord a b s t hs ht
  rw [h,he] at h0
  grind

theorem product_center (a b c : R) (h : a+b=2*c) :
    4*((1+c)^2-(1+a)*(1+b))=(a-b)^2 := by
  have h0 := product a b
  rw [Lean.Grind.Semiring.add_assoc, h] at h0
  grind

end QuarticSpecial
