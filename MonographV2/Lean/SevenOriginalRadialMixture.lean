import SevenOriginalNormalizedDirection
import SevenAnchorPartitionLaw
import SevenHighProbabilityBound
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2200000

/-- The normalized direction law after both real signs of the same
original maximizing coordinate are averaged. -/
theorem originalAnchor_direction_integral (a:Fin 37) (f:(Fin 37→ℝ)→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ z,f z ∂Measure.pi (originalAnchorLaw a)) =
      (1/2:ℝ≥0∞)*((∫⁻ z,f (originalSignedDirection a 1 z) ∂cubeLaw (Fin 36))+
        ∫⁻ z,f (originalSignedDirection a (-1) z) ∂cubeLaw (Fin 36)) := by
  have hp:MeasurePreserving (sevenAnchorPermutation a ∘ originalJoin)
      (signLaw.prod (cubeLaw (Fin 36))) (Measure.pi (originalAnchorLaw a)) :=
    (originalAnchorPermutation_law a).comp originalJoin_law
  rw [←hp.lintegral_comp hf]
  change (∫⁻ p : ℝ×(Fin 36→ℝ), f (originalSignedDirection a p.1 p.2) ∂signLaw.prod (cubeLaw (Fin 36))) = _
  have hh : Measurable (fun p:ℝ×(Fin 36→ℝ)=>f (originalSignedDirection a p.1 p.2)) := hf.comp hp.measurable
  rw [lintegral_prod _ hh.aemeasurable]
  unfold signLaw
  rw [lintegral_smul_measure,lintegral_add_measure,lintegral_dirac,lintegral_dirac,smul_eq_mul]

/-- Weighted radial eighth moment summed over the two actual physical
anchor signs. The exact coefficient is w_a/820, and the direction is
under the actual mixed product measure, with no independence premise. -/
theorem actualOriginalAnchor_radial_mixture (a:Fin 37) (f:(Fin 37→ℝ)→ℝ≥0∞) (hf:Measurable f) :
    (∑ b:Bool, ∫⁻ y in actualAnchorPartitionSet (a,b),
      ENNReal.ofReal ((anchorRadius (reindexedSevenWeight a) (sevenAnchorPermutation a y))^8)*
      f (originalSignedDirection a (actualAnchorSign b)
        (normalizedTail (reindexedSevenWeight a) (sevenAnchorPermutation a y))) ∂cubeLaw (Fin 37)) =
      ENNReal.ofReal ((originalSevenWeight a:ℝ)/820)*
        (∫⁻ z,f z ∂Measure.pi (originalAnchorLaw a)) := by
  have he:∀ b:Bool,(∫⁻ y in actualAnchorPartitionSet (a,b),
      ENNReal.ofReal ((anchorRadius (reindexedSevenWeight a) (sevenAnchorPermutation a y))^8)*
      f (originalSignedDirection a (actualAnchorSign b)
        (normalizedTail (reindexedSevenWeight a) (sevenAnchorPermutation a y))) ∂cubeLaw (Fin 37)) =
      ENNReal.ofReal ((originalSevenWeight a:ℝ)/1640)*
       (∫⁻ z,f (originalSignedDirection a (actualAnchorSign b) z) ∂cubeLaw (Fin 36)) := by
    intro b
    have hs:|actualAnchorSign b|=1:=by cases b <;> norm_num [actualAnchorSign]
    have hm:=originalAnchor_probability_moment a (actualAnchorSign b) hs 8
      (fun z=>f (originalSignedDirection a (actualAnchorSign b) z))
      (hf.comp (originalSignedDirection_measurable a (actualAnchorSign b)))
    change (∫⁻ y in originalAnchorRegion originalSevenWeight a (actualAnchorSign b),_
      ∂cubeLaw (Fin 37))=_
    rw [hm]
    change ((2:ℝ≥0∞)^37)⁻¹ *
      (ENNReal.ofReal ((originalSevenWeight a:ℝ)/820)*(2:ℝ≥0∞)^36*
        (∫⁻ z,f (originalSignedDirection a (actualAnchorSign b) z) ∂cubeLaw (Fin 36))) = _
    rw [←mul_assoc,originalAnchor_prefactor_exact]
  simp_rw [he]
  rw [Fintype.sum_bool,originalAnchor_direction_integral a f hf]
  simp only [actualAnchorSign,ite_true,Bool.false_eq_true,ite_false]
  have hhalf : (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hfac:ENNReal.ofReal ((originalSevenWeight a:ℝ)/1640) =
      ENNReal.ofReal ((originalSevenWeight a:ℝ)/820)*(1/2:ℝ≥0∞) := by
    rw [hhalf,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hfac,←mul_add,mul_assoc]

#print axioms originalAnchor_direction_integral
#print axioms actualOriginalAnchor_radial_mixture
end
end ChapterSixVolume
