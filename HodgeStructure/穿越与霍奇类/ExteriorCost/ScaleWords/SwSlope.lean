import SwSample

namespace ScaleWords

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {P Q F : Submodule K A} {x y z : A} {n : ℕ}

def slope (x y : A) : ℕ → K → A
  | 0, _ => 0
  | n+1, t => slope x y n t * (y + t • x) + y^n*x

theorem slope_diff (x y : A) (n : ℕ) (t : K) :
    t • slope x y n t = (y+t • x)^n-y^n := by
  induction n with
  | zero => rw [slope,smul_zero,pow_zero,pow_zero,sub_self]
  | succ n ih =>
    rw [slope,smul_add,← smul_mul_assoc,ih,sub_mul,pow_succ,pow_succ,
      mul_add (y^n),mul_smul_comm]
    abel

theorem slope_poly (x y : A) (n : ℕ) : Poly n (slope x y n : K → A) := by
  induction n with
  | zero => exact poly_const 0 0
  | succ n ih =>
    have p := poly_more (poly_map ih (LinearMap.mulRight K y))
    have q := poly_next (poly_map ih (LinearMap.mulRight K x))
    have r := poly_add (poly_add p q) (poly_const (y^n*x) (n+1))
    convert r using 1
    funext t
    change slope x y (n+1) t = slope x y n t * y + t • (slope x y n t * x) + y^n*x
    rw [slope,mul_add,mul_smul_comm]

end ScaleWords
