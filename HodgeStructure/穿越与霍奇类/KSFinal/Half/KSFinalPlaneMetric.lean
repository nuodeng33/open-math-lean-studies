import KSFinalNullLines

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



theorem trace_direction (z x : QMat) :
    tr ℚ KSFull.C (z*x) = euclidean.B z.transpose x := by
  rw [Energy.frobenius_val,Matrix.transpose_transpose]
  rfl

theorem null_projection {d : ℚ} (hd : d ≠ 0) (x : QMat) :
    line d x = ((euclidean.B plus x + d * euclidean.B minus x)/128) • plus +
        ((d⁻¹ * euclidean.B plus x + euclidean.B minus x)/128) • minus := by
  rw [← anchor hd,axisLine_apply]
  have h1 : tr ℚ KSFull.C 1 = 32 := by
    change Matrix.trace (1 : QMat) = _
    rw [Matrix.trace_one]
    norm_num [KSFull.C]
  rw [h1,show (system hd).E 0 = (pos d).transpose by rfl,
    show (system hd).ν 0 = d by rfl,line_pos,trace_direction,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.transpose_smul,null_pair.1,null_pair.2.1,
    map_add,LinearMap.add_apply,map_smul,map_smul,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,smul_add,smul_smul,smul_smul]
  congr 2 <;> field_simp <;> ring

theorem normal_axis (i : Axis) (x : QMat) :
    euclidean.B (table.E i) (allAxes x) = euclidean.B (table.E i) x := by
  have he := table.perpendicular_all χ skew
    (fun k => (adjoint_fixed χ skew _).mpr (compatible one_ne_zero k))
    (by decide) (by decide) _ actual_adapted i x
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

theorem null_model {d : ℚ} (hd : d ≠ 0) :
    euclidean.Oblique plus minus (wanted d) (line d) d := by
  have hp : wanted d + line d = allAxes := (add_comm _ _).trans (split_anchor hd)
  refine ⟨hd,null_metric.1,null_metric.2.1,null_metric.2.2,?_,?_,?_,null_projection hd⟩
  · rw [hp]
    exact full_orthogonal
  · intro x
    rw [hp,plus,north,south,map_add,LinearMap.add_apply,LinearMap.add_apply,
       normal_axis,normal_axis]
  · intro x
    rw [hp,minus,north,south,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,
       normal_axis,normal_axis]

end Actual

end
end KSFinal
