import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Module.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

namespace QuadricSplit

variable {R : Type*} [Ring R]

def Anti (x y : R) := x * y = -(y * x)

def Plane (x y : R) : Prop := x*x = 1 ∧ y*y = 1 ∧ Anti x y

structure ScalarI (ι : R) : Prop where
  sq : ι*ι = -1
  central : ∀ x, Commute ι x

variable {ι x y z : R}

theorem flip_anti (a : Anti x y) : Anti y x := by
  unfold Anti at *
  rw [a,neg_neg]

theorem anti_mul (a : Anti x y) (b : Anti x z) : Commute x (y*z) := by
  unfold Anti at *
  show x*(y*z)=(y*z)*x
  rw [←mul_assoc,a,neg_mul,mul_assoc,b,mul_neg,neg_neg,mul_assoc]

theorem anti_left (a : Commute x y) (b : Anti x z) : Anti x (y*z) := by
  unfold Anti at *
  rw [←mul_assoc,a.eq,mul_assoc,b,mul_neg,mul_assoc]

theorem anti_right (a : Anti x y) (b : Commute x z) : Anti x (y*z) := by
  unfold Anti at *
  rw [←mul_assoc,a,neg_mul,mul_assoc,b.eq,mul_assoc]

theorem plane_square (hi : ScalarI ι) (h : Plane x y) :
    (ι*(x*y))*(ι*(x*y)) = 1 := by
  have hh : x*y*(x*y) = -1 := by
    rw [←mul_assoc,mul_assoc x y x,show y*x = -(x*y) from flip_anti h.2.2,
      mul_neg,neg_mul,←mul_assoc,h.1,one_mul,h.2.1]
  rw [←mul_assoc,mul_assoc ι (x*y) ι,(hi.central _).symm.eq,
      ←mul_assoc ι ι,hi.sq,mul_assoc,hh,neg_mul_neg,one_mul]

theorem plane_both (hi : ScalarI ι) (h : Plane x y) :
    Anti x (ι*(x*y)) ∧ Anti y (ι*(x*y)) := by
  exact ⟨anti_left (hi.central x).symm (anti_left (Commute.refl x) h.2.2),
    anti_left (hi.central y).symm (anti_right (flip_anti h.2.2) (Commute.refl y))⟩

theorem plane_commute (hi : ScalarI ι) (a : Anti z x) (b : Anti z y) :
    Commute z (ι*(x*y)) :=
  (hi.central z).symm.mul_right (anti_mul a b)

end QuadricSplit
