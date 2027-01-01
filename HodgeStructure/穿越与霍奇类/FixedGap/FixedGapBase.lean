import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem diagonal {A : Matrix ι ι K} (h : Aᵀ = -A) (i : ι) : A i i = 0 := by
  have e : A i i = -A i i := congrArg (fun M => M i i) h
  apply (mul_eq_zero.mp <| show (2 : K) * A i i = 0 by
    rw [two_mul,← sub_neg_eq_add,← e,sub_self]).resolve_left
  exact two_ne_zero

omit [CharZero K] in
theorem inverse_skew {A : Matrix ι ι K} [Invertible A] (h : Aᵀ = -A) :
    (⅟A)ᵀ = -⅟A := by
  have k := congrArg Matrix.transpose (invOf_mul_self A)
  rw [transpose_mul,h,neg_mul,transpose_one] at k
  calc
    (⅟A)ᵀ = ⅟A * (A * (⅟A)ᵀ) := by rw [← Matrix.mul_assoc,invOf_mul_self,one_mul]
    _ = -⅟A := by rw [neg_eq_iff_eq_neg.mp k,mul_neg,mul_one]

end FixedGap
