import Mathlib.Algebra.Ring.Basic

namespace BannerDeck
variable {R : Type*} [Ring R]

theorem remove (p h d : R)
    (sign : p*h= -p)
    (invariant : h*d=d)
    (faithful : ∀ x : R, x+x=0 → x=0) :
    p*d=0 := by
  have e : p*d= -(p*d) := by
    calc
      _ = p*(h*d) := by rw [invariant]
      _ = -(p*d) := by rw [←mul_assoc,sign,neg_mul]
  exact faithful _ (eq_neg_iff_add_eq_zero.mp e)

theorem full (p h d q b : R)
    (sign : p*h= -p)
    (invariant : h*d=d)
    (faithful : ∀ x : R, x+x=0 → x=0)
    (error : q*b = 1+d)
    (idem : p*p=p) :
    p*q*b*p=p := by
  have z := remove p h d sign invariant faithful
  rw [mul_assoc p q b,error,mul_add,mul_one,z,add_zero,idem]

theorem route (p h d q b e f g : R)
    (sign : p*h= -p)
    (invariant : h*d=d)
    (faithful : ∀ x : R, x+x=0 → x=0)
    (error : q*b = 1+d)
    (idem : p*p=p)
    (left : p*q*e=p*q)
    (right : e*(b*p)=b*p)
    (pairing : e*g*f*e=e) :
    (p*q*g)*(f*(b*p))=p := by
  calc
    _ = p*q*(g*f)*(b*p) := by simp only [mul_assoc]
    _ = (p*q*e)*(g*f)*(e*(b*p)) := by rw [left,right]
    _ = p*q*(e*g*f*e)*(b*p) := by simp only [mul_assoc]
    _ = p := by
      rw [pairing,left,←mul_assoc]
      exact full p h d q b sign invariant faithful error idem

end BannerDeck