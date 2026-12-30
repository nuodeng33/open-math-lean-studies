import KSFinalMarkedUpper

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def allAxes := (system one_ne_zero).proj (tr ℚ KSFull.C)
def line (d : ℚ) : Module.End ℚ QMat :=
  ((d * (32:ℚ))⁻¹ • ((tr ℚ KSFull.C).comp
    (LinearMap.mulLeft ℚ (pos d).transpose))) |>.smulRight (pos d).transpose

theorem anchor {d : ℚ} (hd : d ≠ 0) :
    axisLine (system hd) 0 = line d := by
  have h : tr ℚ KSFull.C 1 = 32 := by
    change Matrix.trace (1 : QMat) = _
    rw [Matrix.trace_one]
    norm_num [KSFull.C]
  rw [axisLine,h]
  rfl

theorem full_apply {d : ℚ} (hd : d ≠ 0) (x : QMat) :
    (system hd).proj (tr ℚ KSFull.C) x = (decoded x.transpose).transpose := by
  rw [plane_val hd,line_val hd]
  change (KSFull.pairing (pos d) x.transpose / d) • (pos d).transpose +
    (omitPos d x.transpose).transpose = _
  rw [← Matrix.transpose_smul,← Matrix.transpose_add,omitPosApply,add_sub_cancel]

theorem split_anchor {d : ℚ} (hd : d ≠ 0) : line d + wanted d = allAxes := by
  apply LinearMap.ext
  intro x
  rw [← anchor hd,LinearMap.add_apply,← plane_val hd,full_apply hd,
    allAxes,full_apply one_ne_zero]

theorem full_orthogonal : (Energy.frobenius ℚ KSFull.C).orthogonal allAxes :=
  (system one_ne_zero).orthogonal_all χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible one_ne_zero i))
    (by decide) (by decide) _ actual_adapted

/-- The known line restores a unitary error even when the reduced
    projection is oblique in the original coordinates. -/
def compensated (d : ℚ) : Module.End ℚ QMat := (2:ℚ)⁻¹ • 1 - line d

theorem compensation_error {d : ℚ} (hd : d ≠ 0) (x : QMat) :
    (Energy.frobenius ℚ KSFull.C).sq (compensated d x - wanted d x) =
      (Energy.frobenius ℚ KSFull.C).sq x / 4 := by
  rw [compensated,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_sub,
    ← LinearMap.add_apply,split_anchor hd]
  exact Energy.midpoint_error _ _ full_orthogonal x

variable (L : Type*) [Field L] [CharZero L]

theorem compensation_background {d : ℚ} (hd : d ≠ 0) :
    compensated d ∈ background L d := by
  rw [background_eq L hd,compensated,← anchor hd]
  let A := (system hd).zeroReads χ skew 0
  exact A.sub_mem (A.smul_mem A.one_mem _) ((system hd).line_background χ skew _)

theorem ordinary_threshold {d : ℚ} (hd : d ≠ 0) (e : ℚ) (he : 0 ≤ e) :
    (∃ A ∈ background L d, (Energy.frobenius ℚ KSFull.C).within A (wanted d) e) ↔
      (2:ℚ)⁻¹ ≤ e := by
  constructor
  · rintro ⟨A,hA,ha⟩
    exact (uniform_lower L hd A hA).1 e he ha
  · intro h
    refine ⟨compensated d,compensation_background L hd,?_⟩
    intro x
    rw [compensation_error hd]
    have hh : (1:ℚ)/4 ≤ e^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hh ((Energy.frobenius ℚ KSFull.C).nonneg x)]

end Actual

end
end KSFinal
