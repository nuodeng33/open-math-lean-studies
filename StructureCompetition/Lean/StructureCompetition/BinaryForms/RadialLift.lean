module

public import StructureCompetition.BinaryForms.RadialSlope

/-! A locally matched angular solution enters the disk along the inward normal, and the normalized potential has a one-sided slope. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {q : ℂ} {B : ℂ → ℂ} {k : ℝ}

theorem radial_inside (hk : 0<k) (he : ‖inverseTrace B q‖=1)
    (hd : HasDerivAt (fun r => log ‖inverseTrace B (radiusPoint q r)‖) k 1) :
    ∀ᶠ r in 𝓝[<] (1:ℝ), inverseTrace B (radiusPoint q r)∈unitDisk := by
  have hl := (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).eventually
    (lt_mem_nhds hk)
  filter_upwards [hl,self_mem_nhdsWithin] with r hr hi
  rw [slope_def_field,radius_one,he,Real.log_one,sub_zero] at hr
  have hh : log ‖inverseTrace B (radiusPoint q r)‖<0 :=
    lt_of_not_ge (fun hv => hr.not_ge (div_nonpos_of_nonneg_of_nonpos hv (sub_neg.mpr hi).le))
  exact mem_disk.mpr (lt_of_not_ge (fun hv => hh.not_ge (Real.log_nonneg hv)))

theorem radial_potential (hc : ContinuousAt B q) (hq : ‖q‖=1) (he : ‖inverseTrace B q‖=1)
    (hd : HasDerivAt (fun r => log ‖inverseTrace B (radiusPoint q r)‖) k 1) :
    Tendsto (fun r => potential B (radiusPoint q r)/(1-r)) (𝓝[<] 1) (𝓝 (k-1)) := by
  have hl := (hasDerivAt_id' (1:ℝ)).log one_ne_zero
  rw [div_one] at hl
  have ht := (hd.sub hl).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)
  have hb : ∀ᶠ r in 𝓝[<] (1:ℝ), ‖B (radiusPoint q r)‖≠0 := by
    have hv := he
    rw [inverseTrace,norm_mul,hq,one_mul] at hv
    exact (hc.norm.continuousWithinAt.tendsto.comp (radius_limit hq)).eventually_ne
      (hv.trans_ne one_ne_zero)
  apply ht.congr'
  filter_upwards [hb,Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr hs
  rw [slope_def_field,Pi.sub_apply,Pi.sub_apply,radius_one,he,Real.log_one,
    sub_self,sub_zero]
  rw [inverseTrace,norm_mul,radius_norm _ hq hs.1]
  rw [Real.log_mul hs.1.ne' hr,add_sub_cancel_left,potential,neg_div,
    ←div_neg_eq_neg_div,neg_sub]

end
end StructureCompetition.BinaryForms
