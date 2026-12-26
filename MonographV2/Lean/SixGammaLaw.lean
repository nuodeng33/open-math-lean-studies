import VolumeCDF
open Set MeasureTheory
open scoped ENNReal
namespace ChapterSixVolume
noncomputable section

/-- Exactly the push-forward of the original signed uniform coefficient
to t=50 |gamma|, including the normalizing factor 1/50. -/
theorem gammaLaw_map :
    Measure.map (fun g : ℝ => 50*|g|) unitLaw =
      (1/50:ℝ≥0∞) • volume.restrict (Icc (0:ℝ) 50) := by
  have hf : Measurable (fun g : ℝ => 50*|g|) := by fun_prop
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hf measurableSet_Iic,smul_apply,Measure.restrict_apply measurableSet_Iic]
  by_cases ht : 0≤t
  · have he : (fun g : ℝ => 50*|g|) ⁻¹' Iic t = test 0 (t/50) := by
      ext g
      simp only [mem_preimage, mem_Iic,test,mem_ofPred_eq,add_zero]
      constructor <;> intro h <;> linarith
    have hs : Iic t ∩ Icc (0:ℝ) 50 = Icc 0 (min t 50) := by
      ext x; simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]; tauto
    rw [he,unitLaw_centered _ (div_nonneg ht (by norm_num)),hs,Real.volume_Icc,sub_zero,smul_eq_mul]
    have hmin : min t 50 / 50 = min 1 (t/50) := by
      rcases le_total t 50 with h|h
      · rw [min_eq_left h,min_eq_right (by linarith)]
      · rw [min_eq_right h,min_eq_left (by linarith)]; norm_num
    rw [←hmin, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [div_eq_mul_inv,mul_comm]
  · have he : (fun g : ℝ => 50*|g|) ⁻¹' Iic t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro g hg
      change 50*|g|≤t at hg
      linarith [abs_nonneg g]
    have hs : Iic t ∩ Icc (0:ℝ) 50 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ht (le_trans hx.2.1 hx.1)
    rw [he,hs,measure_empty,smul_eq_mul,measure_empty,mul_zero]

#print axioms gammaLaw_map
end
end ChapterSixVolume
