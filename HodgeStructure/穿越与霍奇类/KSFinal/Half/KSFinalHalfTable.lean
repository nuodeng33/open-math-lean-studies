import KSFinalTableAdjoint

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



variable (L : Type*) [Field L] [CharZero L]

theorem rational_metric {d : ℚ} (hd : d ≠ 0) :
    ∃ G : Energy ℚ QMat,
      (system hd).Adapted (adjoint χ skew) G ∧
      ∀ e : ℚ, 0 ≤ e →
        ((∃ A ∈ background L d, G.within A (wanted d) e) ↔ (2:ℚ)⁻¹ ≤ e) := by
  obtain ⟨G,hg,h⟩ := (system hd).joint_half χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible hd i)) (by decide) (by decide)
  rw [background_eq L hd,← target hd]
  exact ⟨G,hg,h 0⟩

theorem frobenius_threshold (e : ℚ) (he : 0 ≤ e) :
    (∃ A ∈ background L 1, (Energy.frobenius ℚ KSFull.C).within A (wanted 1) e) ↔
      (2:ℚ)⁻¹ ≤ e := by
  rw [background_eq L one_ne_zero,← target one_ne_zero]
  exact (system one_ne_zero).exact_half χ skew
    (fun i => (adjoint_fixed χ skew _).mpr (compatible one_ne_zero i))
    (by decide) (by decide) _ actual_adapted 0 e he

theorem frobenius_flip (X : QMat) :
    (Energy.frobenius ℚ KSFull.C).sq X.transpose = (Energy.frobenius ℚ KSFull.C).sq X := by
  rw [Energy.sq,Energy.sq,Energy.frobenius_val,Energy.frobenius_val,
    Matrix.transpose_transpose,Matrix.trace_mul_comm]

def originalError (A : Module.End ℚ QMat) (e : ℚ) : Prop :=
  ∀ X : QMat, (∑ i, ∑ j, ((A X.transpose).transpose i j - omitPos 1 X i j)^2) ≤
    e^2 * ∑ i, ∑ j, (X i j)^2

theorem error_iff (A : Module.End ℚ QMat) (e : ℚ) :
    originalError A e ↔ (Energy.frobenius ℚ KSFull.C).within A (wanted 1) e := by
  have h (X : QMat) : (∑ i, ∑ j, ((A X.transpose).transpose i j - omitPos 1 X i j)^2) =
      (Energy.frobenius ℚ KSFull.C).sq (A X.transpose - wanted 1 X.transpose) := by
    rw [← frobenius_flip (A X.transpose - wanted 1 X.transpose),Matrix.transpose_sub]
    have h' : (wanted 1 X.transpose).transpose = omitPos 1 X := by
      change (omitPos 1 X.transpose.transpose).transpose.transpose = _
      rw [Matrix.transpose_transpose,Matrix.transpose_transpose]
    rw [h',Energy.frobenius_sq]
    rfl
  constructor
  · intro he X
    have h1 := he X.transpose
    rw [h,Matrix.transpose_transpose,← Energy.frobenius_sq,frobenius_flip] at h1
    exact h1
  · intro he X
    rw [h,← Energy.frobenius_sq,← frobenius_flip X]
    exact he X.transpose

/-- A single target and the original coordinates. No renorming at d=1. -/
theorem half_or_one (e : ℚ) (he : 0 ≤ e) :
    ((∃ A ∈ background L 1, originalError A e) ↔ (2:ℚ)⁻¹ ≤ e) ∧
    (∃ B : TraceFrame multiplicity (tr ℚ KSFull.C) 4, ∀ X : QMat,
      ordinary B (pos 1) 1 1 observedQ X = omitPos 1 X) := by
  obtain ⟨B⟩ := dual_exists
  refine ⟨?_,B,ordinary_original B one_ne_zero⟩
  simp only [error_iff]
  exact frobenius_threshold L e he

end Actual

end
end KSFinal
