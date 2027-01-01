import NodeJoint

namespace NodalTransfer

variable {R : Type*} [Ring R]

theorem turn (a b k p q : R) (ab : a*b=0) (ba : b*a=0)
    (adj : p*q=k) (sc : a*k=k*a) :
    (a*p)*(q*b)=0 ∧ (q*b)*(a*p)=0 := by
  constructor
  · rw [mul_assoc,←mul_assoc p,adj,←mul_assoc,sc,mul_assoc,ab,mul_zero]
  · rw [mul_assoc,←mul_assoc b,ba,zero_mul,mul_zero]

theorem fill (a b k p q d m : R) (ab : a*b=0) (ba : b*a=0)
    (adj : p*q=k) (sc : a*k=k*a)
    (ann : d*(q*b)=0) (ann' : (q*b)*d=0) :
    let x := a*p+d*m*d
    let y := q*b
    let X := xval x+xval y
    let Y := yval x+revY y
    X*Y=Y*X ∧ Y^2=X*Y-X^3 := by
  obtain ⟨l,r⟩ := turn a b k p q ab ba adj sc
  apply join
  · rw [add_mul,l,mul_assoc (d*m),ann,mul_zero,add_zero]
  · rw [mul_add,r,←mul_assoc,←mul_assoc,ann',zero_mul,zero_mul,add_zero]

end NodalTransfer
