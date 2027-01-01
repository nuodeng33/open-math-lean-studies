import AxesClass
import AxesBorder

namespace KSAxes
open Matrix
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

theorem unitDet (Q F : Matrix I I K) (hq : Q.det ≠ 0) (ho : Fᵀ * Q * F = Q) :
    IsUnit F.det := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply hq
  have e := congrArg Matrix.det ho
  rw [Matrix.det_mul, h, mul_zero] at e
  exact e.symm

theorem special (Q F : Matrix I I K) (hq : Q.det ≠ 0) (ho : Fᵀ * Q * F = Q)
    (h : (1 + F).det ≠ 0) : F.det = 1 := by
  have e : (1 + F)ᵀ * Q * F = Q * (1 + F) := by
    rw [transpose_add, transpose_one, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul, ho,
      Matrix.mul_add, Matrix.mul_one, add_comm]
  have a := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, det_transpose, Matrix.det_mul,
    mul_comm Q.det (1 + F).det] at a
  exact mul_left_cancel₀ (mul_ne_zero h hq) (a.trans (mul_one _).symm)

/-- One scalar equation separates all vectors fixed by the square. -/
def Detect (F : Matrix I I K) (U : Matrix Unit I K) : Prop :=
  ∀ v, F *ᵥ (F *ᵥ v) = v → U *ᵥ v = 0 → v = 0

theorem regularGap [CharZero K] (Q F : Matrix I I K) (U : Matrix Unit I K)
    (he : Even (Fintype.card I)) (hs : Qᵀ = Q) (hq : Q.det ≠ 0)
    (ho : Fᵀ * Q * F = Q) (hu : Detect F U) : gap F ≠ 0 ∧ F.det = 1 := by
  have hf := unitDet Q F hq ho
  have dn : (Q * (F - F⁻¹)).det ≠ 0 := by
    apply evenDet _ U (adjSkew Q F F⁻¹ hs (F.mul_nonsing_inv hf) ho) he
    intro v h hv
    rw [← mulVec_mulVec] at h
    have a := Matrix.eq_zero_of_mulVec_eq_zero hq h
    rw [Matrix.sub_mulVec, sub_eq_zero] at a
    apply hu v _ hv
    rw [a, mulVec_mulVec, F.mul_nonsing_inv hf, one_mulVec]
  have hg : gap F ≠ 0 := by
    rw [Matrix.det_mul] at dn
    have m := (mul_ne_zero_iff.mp dn).2
    have e : (1 - F) * (-1 - F) = (F - F⁻¹) * F := by
      rw [Matrix.sub_mul F F⁻¹ F, F.nonsing_inv_mul hf, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one]
      abel
    rw [gap, ← Matrix.det_mul, e, Matrix.det_mul]
    exact mul_ne_zero m hf.ne_zero
  refine ⟨hg, special Q F hq ho ?_⟩
  intro h
  apply hg
  have e : (-1 - F) = -(1 + F) := by abel
  rw [gap, e, Matrix.det_neg, h, mul_zero, mul_zero]

end KSAxes
