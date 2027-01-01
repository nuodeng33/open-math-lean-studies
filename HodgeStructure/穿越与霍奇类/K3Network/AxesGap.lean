import AxesPf
import Mathlib.Tactic.FieldSimp

namespace KSAxes
open Matrix
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

def gap (F : Matrix I I K) : K :=
  det (1 - F) * det (-1 - F)

theorem gapByInverse (F G : Matrix I I K) (hf : F.det = 1) (hg : G * F = 1) :
    gap F = det (F - G) := by
  have h : (1 - F) * (-1 - F) = (F - G) * F := by
    rw [Matrix.sub_mul F G F, hg, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_neg, Matrix.mul_one]
    abel
  rw [gap, ← Matrix.det_mul, h, Matrix.det_mul, hf, mul_one]

theorem adjSkew (Q F G : Matrix I I K) (hq : Qᵀ = Q)
    (hg : F * G = 1) (hf : Fᵀ * Q * F = Q) :
    (Q * (F - G))ᵀ = -(Q * (F - G)) := by
  have h : Fᵀ * Q = Q * G := by
    have z := congrArg (fun M => M * G) hf
    simpa only [Matrix.mul_assoc (Fᵀ * Q), hg, Matrix.mul_one] using z
  have h' : Gᵀ * Q = Q * F := by
    have z := congrArg (fun M => Gᵀ * M) hf
    simpa only [← Matrix.mul_assoc, ← Matrix.transpose_mul, hg, transpose_one, Matrix.one_mul] using z.symm
  rw [transpose_mul, transpose_sub, hq, Matrix.sub_mul, h, h', Matrix.mul_sub, neg_sub]

theorem gapSquare [CharZero K] (Q F : Matrix I I K) (hq : Qᵀ = Q)
    (ho : Fᵀ * Q * F = Q) (hf : F.det = 1) :
    ∃ x : K, Q.det * gap F = x ^ 2 := by
  have unit : IsUnit F.det := by rw [hf]; exact isUnit_one
  rw [gapByInverse F F⁻¹ hf (F.nonsing_inv_mul unit), ← Matrix.det_mul]
  exact detSquareAux _ I rfl _ (adjSkew Q F F⁻¹ hq (F.mul_nonsing_inv unit) ho)

end KSAxes
