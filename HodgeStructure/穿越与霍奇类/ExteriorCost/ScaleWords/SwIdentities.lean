import SwPureSpan

namespace ScaleWords

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {P Q F : Submodule K A} {x y z : A} {n : ℕ}

theorem poly_zero (x y : A) (n : ℕ) :
    slope x y (n+1) (0:K) = slope x y n (0:K)*y + y^n*x := by
  rw [slope,zero_smul,add_zero]

theorem swap_power (x y : A) (n : ℕ) :
    slope (y*x-x*y) y n (0:K) = y^n*x-x*y^n := by
  induction n with
  | zero => rw [slope,pow_zero,mul_one,one_mul,sub_self]
  | succ n ih =>
    rw [poly_zero,ih,pow_succ]
    noncomm_ring

theorem correction (x y : A) (n : ℕ) :
    (↑(n+1+1:ℕ):K) • (y^(n+1)*x)-slope x y (n+1+1) (0:K) =
      ((↑(n+1:ℕ):K) • (y^n*x)-slope x y (n+1) (0:K))*y +
      (↑(n+1:ℕ):K) • (y^n*(y*x-x*y)) := by
  rw [Nat.cast_add_one,add_smul,one_smul,poly_zero x y (n+1),sub_mul,
    smul_mul_assoc,mul_sub,smul_sub,pow_succ,← mul_assoc (y^n),← mul_assoc (y^n)]
  abel

end ScaleWords
