import SevenOriginalAnchorFailureAverage
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1700000

/-- The actual weighted mixture of original measurable failure events
also holds in nonnegative extended real arithmetic, so it can be used
directly in the exact physical Tonelli and radial integrations. -/
theorem originalAnchorFailure_weighted_ennreal (n k:ℕ) (γ Δ:ℝ) :
    (∑ a:Fin 37,ENNReal.ofReal (originalSevenWeight a:ℝ)*
       ((Measure.pi (originalAnchorLaw a)) (originalPrefixBad37 n k γ Δ))) =
      (1/2:ℝ≥0∞)*(ENNReal.ofReal (812-actualQMixture n k 1 γ Δ)+
        ENNReal.ofReal (812-actualQMixture n k (-1) γ Δ)) := by
  have he:∀ a:Fin 37, ((Measure.pi (originalAnchorLaw a)) (originalPrefixBad37 n k γ Δ)) =
      ENNReal.ofReal (((Measure.pi (originalAnchorLaw a)) (originalPrefixBad37 n k γ Δ)).toReal) := by
    intro a
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hs : ∀ a:Fin 37,ENNReal.ofReal (originalSevenWeight a:ℝ)*
       ((Measure.pi (originalAnchorLaw a)) (originalPrefixBad37 n k γ Δ)) =
       ENNReal.ofReal ((originalSevenWeight a:ℝ)*
         ((Measure.pi (originalAnchorLaw a)) (originalPrefixBad37 n k γ Δ)).toReal) := by
    intro a
    calc
      _ = ENNReal.ofReal (originalSevenWeight a:ℝ)*ENNReal.ofReal
        (((Measure.pi (originalAnchorLaw a)) (originalPrefixBad37 n k γ Δ)).toReal) :=
          congrArg (fun x=>ENNReal.ofReal (originalSevenWeight a:ℝ)*x) (he a)
      _ = _ := (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
  simp_rw [hs]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun a _=>mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
    originalAnchorFailure_weighted_average]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
    ENNReal.ofReal_add (sub_nonneg.mpr (actualQMixture_range n k 1 γ Δ).2)
      (sub_nonneg.mpr (actualQMixture_range n k (-1) γ Δ).2)]
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num

#print axioms originalAnchorFailure_weighted_ennreal
end
end ChapterSixVolume
