import MotionBin

noncomputable section
namespace PeriodMotion
open Matrix Finset

theorem signedProduct (p z q t x y : Point) :
    (signed p z * signed q t) x y =
    if y=x+z+t then shade (pairing p x)*shade (pairing q (x+z)) else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (x+z)]
  · rw [signed_apply,signed_apply,ite_eq_left rfl]
    split <;> simp
  · intro i _ h
    rw [signed_apply,ite_eq_right h,zero_mul]
  · simp

theorem signedSquare (p z : Point) :
    signed p z * signed p z = shade (pairing p z) • (1 : Matrix Point Point ℚ) := by
  ext x y
  rw [signedProduct,shiftCancel,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    addPairing,shadeAdd,←mul_assoc,shadeSquare,one_mul]
  by_cases e : x=y
  · simp [e]
  · simp [e,Ne.symm e]

theorem signedAnti (p z q t : Point) (h : pairing q z + pairing p t = 1) :
    signed p z * signed q t = -(signed q t * signed p z) := by
  ext x y
  rw [signedProduct,Matrix.neg_apply,signedProduct,add_right_comm x t z,addPairing,
    addPairing,shadeAdd,shadeAdd,shadeFlip h]
  split <;> ring

theorem signedTranspose (p z : Point) :
    (signed p z)ᵀ = shade (pairing p z) • signed p z := by
  ext x y
  rw [Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,signed_apply,signed_apply]
  by_cases h : y=x+z
  · subst y
    rw [shiftCancel, ite_eq_left rfl, ite_eq_left rfl,addPairing,shadeAdd,mul_comm]
  · rw [ite_eq_right h,mul_zero,ite_eq_right]
    intro hx
    apply h
    rw [hx,shiftCancel]

end PeriodMotion
