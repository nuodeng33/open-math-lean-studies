import AxesSpan

namespace KSAxes
open Matrix
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem chartUnit (Q F : Matrix I I K) (L : Matrix I J K) (A : Matrix J J K)
    (hq : Q.det ≠ 0) (hf : Fᵀ * Q * F = Q) (hi : Function.Injective L.mulVec)
    (h : F * L = L * A) : A.det ≠ 0 := by
  intro z
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  have h0 : F *ᵥ L *ᵥ x = 0 := by
    rw [mulVec_mulVec,h,← mulVec_mulVec,he,Matrix.mulVec_zero]
  have h1 := Matrix.eq_zero_of_mulVec_eq_zero (unitDet Q F hq hf).ne_zero h0
  exact hx (hi (h1.trans (Matrix.mulVec_zero _).symm))

theorem perp (Q F : Matrix I I K) (L : Matrix I J K)
    (hq : Q.det ≠ 0) (hf : Fᵀ * Q * F = Q) (hi : Function.Injective L.mulVec)
    (h : Preserves F L) : Stable F (LinearMap.ker (Lᵀ * Q).mulVecLin) := by
  obtain ⟨A,ha⟩ := h
  have e : Aᵀ * (Lᵀ * Q) * F = Lᵀ * Q := by
    rw [← Matrix.mul_assoc Aᵀ, ← transpose_mul, ← ha, transpose_mul,
      Matrix.mul_assoc Lᵀ, Matrix.mul_assoc Lᵀ, hf]
  intro v hv
  change (Lᵀ * Q) *ᵥ v = 0 at hv
  change (Lᵀ * Q) *ᵥ F *ᵥ v = 0
  have hh : Aᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact chartUnit Q F L A hq hf hi ha
  apply Matrix.eq_zero_of_mulVec_eq_zero hh
  rw [mulVec_mulVec (F *ᵥ v), mulVec_mulVec, e, hv]

end KSAxes
