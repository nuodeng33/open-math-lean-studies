module

public import StructureCompetition.BinaryForms.MissingArcs

/-! A uniform small-angle inequality for the exterior cap and the logarithmic scale of the missing arcs. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d r l : ℕ} {b μ δ : ℝ}

def missingAngle (d r : ℕ) : ℝ := π*r/(2*d)

theorem small_tangent (hμ : 1<μ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤π/2 ∧ ∀ x∈Ioo (0:ℝ) δ, tan x≤μ*x := by
  have hv := hasDerivAt_tan (show cos 0≠0 by rw [cos_zero]; norm_num)
  rw [cos_zero,one_pow,div_one] at hv
  have he := (hv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds hμ)
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨min δ (π/2),lt_min hδ (by positivity),min_le_right _ _,fun x hx => ?_⟩
  have ht : slope tan 0 x<μ := hh ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  rw [slope_def_field,tan_zero,sub_zero,sub_zero] at ht
  exact ((div_lt_iff₀ hx.1).mp ht).le

theorem angle_square (hd : 0<d) (hr : r≤2*l)
    (he : (l:ℝ)≤b*Real.sqrt (d*log d)) :
    d*(missingAngle d r)^2≤(π*b)^2*log d := by
  have hl : (r:ℝ)≤2*l := by exact_mod_cast hr
  have hp : (r:ℝ)≤2*(b*Real.sqrt (d*log d)) := by linarith only [hl,he]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg r) hp 2
  have hz : 0≤log d := Real.log_nonneg (by exact_mod_cast hd)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hh
  rw [missingAngle,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)*π^2)]

theorem angle_small (hd : 0<d) (hδ : 0<δ)
    (he : d*(missingAngle d r)^2≤(π*b)^2*log d)
    (hh : 2*(π*b)^2/δ^2<Real.sqrt d) :
    missingAngle d r<δ := by
  rw [div_lt_iff₀ (by positivity)] at hh
  have ht := mul_lt_mul_of_pos_right hh (by positivity : 0<Real.sqrt d)
  rw [mul_right_comm (Real.sqrt d),←sq,Real.sq_sqrt (by positivity)] at ht
  have hg := mul_le_mul_of_nonneg_left (log_le_twice_sqrt hd) (sq_nonneg (π*b))
  by_contra! hn
  linarith only [he,hg,ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hn 2)
    (Nat.cast_nonneg d : 0≤(d:ℝ))]

theorem angle_estimate (hd : 0<d) (hr : 0<r)
    (he : d*(missingAngle d r)^2≤(π*b)^2*log d)
    (hμ : 1<μ) (ht : tan (missingAngle d r)≤μ*missingAngle d r) :
    exteriorCap d r≤μ*(π*b)^2*log d := by
  have hh : π*r/2=d*missingAngle d r := by unfold missingAngle;field_simp
  rw [exteriorCap,hh,←missingAngle]
  have hp : 0<missingAngle d r := by unfold missingAngle;positivity
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0≤(d:ℝ)*missingAngle d r),
    mul_le_mul_of_nonneg_left he (by linarith only [hμ] : 0≤μ)]

end
end StructureCompetition.BinaryForms
