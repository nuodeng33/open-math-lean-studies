import SevenAnchorChartImage
import VolumeCDF
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000

private theorem openUnit_scale :
    volume.restrict (Ioo (-1:ℝ) 1)=(2:ℝ≥0∞) • unitLaw := by
  rw [restrict_Ioo_eq_restrict_Icc,unitLaw,smul_smul,one_div]
  rw [show (2:ℝ≥0∞)*(2:ℝ≥0∞)⁻¹=1 by
    rw [mul_comm]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp),one_smul]

/-- A product of open coefficient intervals differs from the exact
independent probability law by precisely its volume 2^n. -/
theorem openUnitProduct_scale (n:ℕ) :
    Measure.pi (fun _ : Fin n=>volume.restrict (Ioo (-1:ℝ) 1)) =
      ((2:ℝ≥0∞)^n) • cubeLaw (Fin n) := by
  apply Measure.pi_eq
  intro s hs
  rw [smul_apply,cubeLaw,Measure.pi_pi]
  simp_rw [openUnit_scale,smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  simp

/-- The exact original sign-specific unique-anchor chart law, with its
radial moment, expressed using the normalized probability of an arbitrary
measurable direction. The factor 2^n is the literal original cube volume. -/
theorem anchorRegion_direction_moment {n:ℕ} (w:Fin (n+1)→ℕ) (σ:ℝ)
    (hσ:|σ|=1) (hw:0<w 0) (m:ℕ)
    (f:(Fin n→ℝ)→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ y in anchorChartRegion w σ,
        ENNReal.ofReal ((anchorRadius w y)^m)*f (normalizedTail w y)) =
      ENNReal.ofReal ((w 0:ℝ)/((∑ i,w i)+m:ℕ)) *
        ((2:ℝ≥0∞)^n) * (∫⁻ z, f z ∂cubeLaw (Fin n)) := by
  rw [←anchorChart_image_exact w σ hσ hw]
  have hS : ∀ i:Fin (n+1), MeasurableSet (anchorChartRanges n i) := by
    intro i
    unfold anchorChartRanges
    split
    · exact measurableSet_Ioc
    · exact measurableSet_Ioo
  have hz:anchorChartRanges n 0=Ioc 0 1:=by simp [anchorChartRanges]
  rw [weightedChart_direction_moment w σ 1 hσ hw (by norm_num) (anchorChartRanges n) hS hz m f hf]
  have he : (fun i:Fin n=>volume.restrict (anchorChartRanges n i.succ)) =
      (fun _ : Fin n=>volume.restrict (Ioo (-1:ℝ) 1)) := by
    funext i
    simp [anchorChartRanges,Fin.succ_ne_zero]
  rw [he,openUnitProduct_scale,lintegral_smul_measure]
  simp only [one_pow,mul_one,smul_eq_mul,mul_assoc]

#print axioms openUnitProduct_scale
#print axioms anchorRegion_direction_moment
end
end ChapterSixVolume
