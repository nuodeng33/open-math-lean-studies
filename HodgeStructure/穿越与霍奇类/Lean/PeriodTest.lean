import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! The period calculation with the common skew matrix removed.
X is Gamma(q), Y is Gamma(u), H is h times the identity. -/
namespace SpecialForm
set_option autoImplicit false

variable {R : Type} [Ring R]

theorem period_identity (X Y H : R) (h : H * X = X * H) :
    (1+X)*(Y-H)*(1+X) - (Y+H)*(1-X^2) =
      (X*Y + Y*X - 2*H)*(1+X) := by
  have e : (H*X-X*H)*(1+X) = 0 := by rw [h,sub_self,zero_mul]
  rw [← add_zero ((X*Y + Y*X - 2*H)*(1+X)), ← e, two_mul]
  noncomm_ring

theorem period_iff (X Y H : R) (h : H * X = X * H) (u : IsUnit (1+X)) :
    (1+X)*(Y-H)*(1+X) = (Y+H)*(1-X^2) ↔ X*Y+Y*X = 2*H := by
  rw [← sub_eq_zero,period_identity X Y H h,u.mul_left_eq_zero,sub_eq_zero]

theorem relative_square (J Y H : R) (j : J*J = -1)
    (jy : J*Y=Y*J) (jh : J*H=H*J) (yh : Y*H=H*Y) :
    -(J*(Y+H)) * (J*(Y-H)) = Y^2-H^2 ∧
    -(J*(Y-H)) * (J*(Y+H)) = Y^2-H^2 := by
  have hp : (Y+H)*J=J*(Y+H) := by rw [add_mul,mul_add,jy,jh]
  have hm : (Y-H)*J=J*(Y-H) := by rw [sub_mul,mul_sub,jy,jh]
  constructor
  · rw [neg_mul, ← mul_assoc, mul_assoc J (Y+H) J, hp,
        ← mul_assoc J J, j, neg_one_mul, neg_mul, neg_neg,
        add_mul, mul_sub, mul_sub, yh]
    noncomm_ring
  · rw [neg_mul, ← mul_assoc, mul_assoc J (Y-H) J, hm,
        ← mul_assoc J J, j, neg_one_mul, neg_mul, neg_neg,
        sub_mul, mul_add, mul_add, yh]
    noncomm_ring

theorem surface_period {K : Type} [Field K] (a b x y D u v : K)
    (hd : 1-D ≠ 0) (ht : (2:K) ≠ 0) :
    (a+b)/2*((1+D)/(1-D))+u*(2*x/(1-D))+v*(2*y/(1-D))=(a-b)/2 ↔
      a*D+b+2*u*x+2*v*y=0 := by
  have e : ((a+b)/2*((1+D)/(1-D))+u*(2*x/(1-D))+v*(2*y/(1-D))-(a-b)/2) *
      (1-D) = a*D+b+2*u*x+2*v*y := by
    field_simp
    ring
  rw [← sub_eq_zero, ← e,mul_eq_zero_iff_right hd]

end SpecialForm
