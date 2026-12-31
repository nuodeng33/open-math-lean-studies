import Mathlib.Tactic.NoncommRing

namespace QuaternionReturn

variable {R : Type*} [Ring R]

theorem coeff_square {x : R} (hx : x*x=0) :
    (1+x)^2 = 1 + 2*x := by noncomm_ring [hx]

theorem crossing {x y : R} (hx : x*x=0) (hy : y*y=0)
    (hs : (x+y)*(x+y)=0) : y*x = -(x*y) := by
  rw [add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero] at hs
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hs)

theorem palindrome {x y : R} (hx : x*x=0) (hy : y*y=0)
    (hs : (x+y)*(x+y)=0) :
    (1-x)*(1+(x+y))^2*(1-x)=1+2*y := by
  have hp := crossing hx hy hs
  have ht : x*(x*y)=0 := by rw [← mul_assoc,hx,zero_mul]
  rw [coeff_square hs, two_mul, two_mul]
  noncomm_ring [hx,hp,ht]

theorem extract {x y g k : R} (hx : x*x=0) (hy : y*y=0)
    (h : g*k=1) (h' : k*g=1) (he : g*x*k=x+y) :
    (1-x)*(g*(1+x)^2*k)*(1-x)=1+2*y := by
  have hs : (x+y)*(x+y)=0 := by
    rw [← he,mul_assoc,← mul_assoc k,← mul_assoc k,h',one_mul,
        mul_assoc,← mul_assoc x,hx,zero_mul,mul_zero]
  have hg : g*(1+x)^2*k=(1+(x+y))^2 := by
    rw [coeff_square hx,coeff_square hs,two_mul,two_mul,mul_add,mul_one,
        add_mul,h,mul_add,add_mul,he]
  rw [hg]
  exact palindrome hx hy hs

theorem bracket {x y : R} (hx : x*x=0) (hy : y*y=0)
    (hxy : x*(y*x)=0) (hyx : y*(x*y)=0) :
    (1+x)*(1+y)*(1-x)*(1-y)=1+(x*y-y*x) := by
  noncomm_ring [hx,hy,hxy,hyx]

end QuaternionReturn
