import SevenAnchorMomentOriginal
import SevenTKBadIntegral
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1700000

/-- Correct normalization of the two original high coordinates: the
probability distribution is one quarter of the physical square measure. -/
theorem sevenHighCube_eq : cubeLaw (Fin 2)= (4:ℝ≥0∞)⁻¹ •
    (volume:Measure (Fin 2→ℝ)).restrict (univ.pi (fun _=>Icc (-1:ℝ) 1)) := by
  rw [sevenCube_restrict_eq_scale,smul_smul]
  rw [show (2:ℝ≥0∞)^2=4 by norm_num,ENNReal.inv_mul_cancel (by norm_num) (by simp),one_smul]

/-- The literal bad high-coordinate mass in the probability cube is
bounded by the four original physical charts, with exactly 1/4 of
Lebesgue measure and Jacobian 2 R^8 t². -/
theorem sevenHighBad_probability_upper (R c:ℝ) (hR:0<R) (f:(Fin 2→ℝ)→ℝ≥0∞) :
    (∫⁻ y in sevenTKBad R c,f y ∂cubeLaw (Fin 2)) ≤
      (4:ℝ≥0∞)⁻¹ * ∑ i:Fin 2,∑ j:Fin 2,∫⁻ x in sevenTKOuterDomain,
        ENNReal.ofReal (2*R^8*(x 0)^2)*f (sevenTKChart R c (sevenSign i) (sevenSign j) x) := by
  rw [sevenHighCube_eq,Measure.restrict_smul,lintegral_smul_measure]
  rw [smul_eq_mul]
  exact mul_le_mul_right ((lintegral_mono' (Measure.restrict_mono_measure Measure.restrict_le_self _) le_rfl).trans (sevenTKBad_lintegral_upper R c hR f)) _

/-- Exact sign-specific physical anchor radial factor. The 37 and 36
powers arise from the actual normalized whole and direction cubes. -/
theorem originalAnchor_prefactor_exact (w:ℕ) :
    ((2:ℝ≥0∞)^37)⁻¹ * (ENNReal.ofReal ((w:ℝ)/820) * (2:ℝ≥0∞)^36) =
      ENNReal.ofReal ((w:ℝ)/1640) := by
  have ha : ((2:ℝ≥0∞)^37)⁻¹=ENNReal.ofReal (((2:ℝ)^37)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ)<2^37),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
    simp
  have hb : (2:ℝ≥0∞)^36=ENNReal.ofReal ((2:ℝ)^36) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
    simp
  rw [ha,hb,←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤(w:ℝ)/820),
    ←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤((2:ℝ)^37)⁻¹)]
  congr 1
  ring

#print axioms sevenHighCube_eq
#print axioms sevenHighBad_probability_upper
#print axioms originalAnchor_prefactor_exact
end
end ChapterSixVolume
