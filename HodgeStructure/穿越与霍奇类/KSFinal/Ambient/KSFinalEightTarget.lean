import KSFinalReadout

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


def wanted (d : ℚ) : Module.End ℚ QMat where
  toFun x := (omitPos d x.transpose).transpose
  map_add' x y := by rw [Matrix.transpose_add,map_add,Matrix.transpose_add]
  map_smul' c x := by rw [Matrix.transpose_smul,map_smul,Matrix.transpose_smul,RingHom.id_apply]

theorem line_val {d : ℚ} (hd : d ≠ 0) (x : QMat) (i : Axis) :
    axisLine (system hd) i x =
      (KSFull.pairing (axes d i) x.transpose / weight d i) • (axes d i).transpose := by
  rw [axisLine_apply]
  have h1 : tr ℚ KSFull.C 1 = 32 := by
    change Matrix.trace (1 : QMat) = _
    rw [Matrix.trace_one]
    norm_num [KSFull.C]
  rw [h1]
  change ((weight d i * 32)⁻¹ * Matrix.trace ((axes d i).transpose * x)) •
    (axes d i).transpose = _
  rw [← Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.trace_mul_comm,KSFull.pairing]
  congr 1
  rw [mul_inv_rev,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem plane_val {d : ℚ} (hd : d ≠ 0) (x : QMat) :
    (system hd).proj (tr ℚ KSFull.C) x =
      axisLine (system hd) 0 x + wanted d x := by
  change (∑ i : Axis, axisLine (system hd) i x) = _
  rw [Fin.sum_univ_succ]
  congr 1
  change _ = (omitPos d x.transpose).transpose
  rw [eightSplit hd,Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [line_val, Matrix.transpose_smul]
  simp only [axes,weight,Fin.cons_succ]

theorem target {d : ℚ} (hd : d ≠ 0) :
    (eraseAxis (system hd) 0).proj (tr ℚ KSFull.C) = wanted d := by
  apply LinearMap.ext
  intro x
  have h := DFunLike.congr_fun (line_restore (system hd) 0) x
  rw [LinearMap.add_apply,plane_val, add_comm (axisLine _ _ _)] at h
  exact add_right_cancel h

/-- Only the original measured tensor and the given axis pos(d) occur. -/
def source (d a : ℚ) : Fourth ℚ KSFull.C :=
  observedQ + (a-1) • covariant (pos d) d

theorem source_eq {d : ℚ} (hd : d ≠ 0) (a : ℚ) :
    weighted (system hd) χ 0 a = source d a := by
  rw [source,← packet_measured hd, ← packet_restore (system hd) χ 0,weighted]
  have h : marked (system hd) χ 0 = covariant (pos d) d := marked_eq hd 0
  rw [h,sub_smul,one_smul]
  abel

end Actual
end
end KSFinal
