import SevenActualAnchorProduct
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

def actualSuccessMass (n k:ℕ) (c γ Δ:ℝ) (anchor:Option ℕ) : ℝ :=
  (descPrefixLaw (descMixedLaw anchor) 36
    (descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36)).toReal

private theorem actualMixedUniv (a:Option ℕ) (i:ℕ) : descMixedLaw a i univ=1 := by
  unfold descMixedLaw
  split
  · unfold signLaw
    rw [smul_apply,add_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),Measure.dirac_apply_of_mem (mem_univ _)]
    rw [show (1+1:ℝ≥0∞)=2 by norm_num,one_div]
    exact ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by simp : (2:ℝ≥0∞)≠⊤)
  · exact unitLaw_univ

private theorem actualSuccessFinite (n k:ℕ) (c γ Δ:ℝ) (anchor:Option ℕ) :
    descPrefixLaw (descMixedLaw anchor) 36
      (descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36)≠⊤ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (subset_univ _))
  rw [descPrefixLaw_univ _ (actualMixedUniv anchor)]
  exact ENNReal.one_lt_top

private theorem actualSuccess_ofReal (n k:ℕ) (c γ Δ:ℝ) (anchor:Option ℕ) (r:ℝ)
    (h:ENNReal.ofReal r≤descPrefixLaw (descMixedLaw anchor) 36
       (descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36)) :
    r≤actualSuccessMass n k c γ Δ anchor := by
  by_cases hr:0≤r
  · have ht := ENNReal.toReal_mono (actualSuccessFinite n k c γ Δ anchor) h
    rw [ENNReal.toReal_ofReal hr] at ht
    exact ht
  · exact (le_of_lt (lt_of_not_ge hr)).trans ENNReal.toReal_nonneg

/-- The original integer pair gives lower bounds for the actual ordinary
measure and the original weighted sum of single-anchor measures. -/
theorem cellRaw_actualSuccessMass (n m k:ℕ) (c γ Δ b t κ:ℝ)
    (hc:|c|≤b) (hγ:|γ|=t^2) (hΔ:|Δ|=t*κ)
    (hb0:0≤b) (hb:b≤(m:ℝ)/qd) (ht0:0≤t) (ht:t≤(A:ℝ)*n/B)
    (hk0:0≤κ) (hk:κ≤((k:ℝ)+1)/2880) :
    belowPair (cellRaw n m k)
      (actualSuccessMass n k c γ Δ none,
       ∑ a∈Finset.range 36, ((44-(slots.map (rowData n m))[a]!.1:ℕ):ℝ)
         *actualSuccessMass n k c γ Δ (some a)) := by
  have hp := cellRaw_singleAnchor_lower n m k
  constructor
  · apply hp.1.trans
    apply actualSuccess_ofReal
    rw [←mixedOrdProduct_exact]
    exact actualCell_prefix_lower n m k c γ Δ b t κ none hc hγ hΔ hb0 hb ht0 ht hk0 hk
  · apply hp.2.trans
    rw [weightedSingleAnchor_index,List.length_map,sevenSlots_length]
    dsimp only
    apply Finset.sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply actualSuccess_ofReal
    rw [←mixedAnchorProduct_exact]
    exact actualCell_prefix_lower n m k c γ Δ b t κ (some a) hc hγ hΔ hb0 hb ht0 ht hk0 hk

#print axioms cellRaw_actualSuccessMass
end
end ChapterSixVolume
