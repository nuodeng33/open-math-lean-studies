import FixedGapOdd

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem polarized {G X Y : Matrix ι ι K} (hx : Xᵀ * G = G * Y) (hy : Yᵀ * G = G * X) :
    (X-Y)ᵀ * G = -(G * (X-Y)) := by
  rw [transpose_sub,Matrix.sub_mul,hx,hy,Matrix.mul_sub,neg_sub]

theorem identity (X Y : Matrix ι ι K) :
    (X-Y)*(X-Y) = (X+Y)*(X+Y) - ((X*Y+Y*X)+(X*Y+Y*X)) := by
  noncomm_ring

theorem power {X Y : Matrix ι ι K} {r l : K}
    (sum : X+Y = (2*r-l) • (1 : Matrix ι ι K))
    (prod : X*Y = r^2 • (1 : Matrix ι ι K))
    (back : Y*X = r^2 • (1 : Matrix ι ι K)) :
    (X-Y)*(X-Y) = (-(l*(4*r-l))) • (1 : Matrix ι ι K) := by
  rw [identity,sum,prod,back,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,
    ← add_smul,← add_smul,← sub_smul]
  congr 1
  ring

end FixedGap
