import SevenPrefixPiLaw
import SevenActualQBin
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

/-- Actual prefix event, on the original ordered physical normalized
coordinates, including the original two extra tests. -/
def actualFinPrefixGood (n k:ℕ) (c γ Δ:ℝ) : Set (Fin 36→ℝ) :=
  if extra n k then (descEquiv 36).symm ⁻¹'
    descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36 else ∅

theorem actualFinPrefixGood_measurable (n k:ℕ) (c γ Δ:ℝ) :
    MeasurableSet (actualFinPrefixGood n k c γ Δ) := by
  unfold actualFinPrefixGood
  split
  · exact (descPrefixGood_measurable _ _ (actualPrefixShift_measurable c γ Δ) 36).preimage
      (descEquiv 36).symm.measurable
  · exact MeasurableSet.empty

private theorem mixedUniv (a:Option ℕ) (i:ℕ) : descMixedLaw a i univ=1 := by
  unfold descMixedLaw
  split
  · unfold signLaw
    rw [smul_apply,add_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),Measure.dirac_apply_of_mem (mem_univ _)]
    rw [show (1+1:ℝ≥0∞)=2 by norm_num,one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  · exact unitLaw_univ

theorem actualPhysicalPrefix_good_mass (n k:ℕ) (c γ Δ:ℝ) (a:Option ℕ) :
    (Measure.pi (fun i:Fin 36=>descMixedLaw a i.val)) (actualFinPrefixGood n k c γ Δ) =
    ENNReal.ofReal (actualCellMass n k c γ Δ a) := by
  have hp := descEquiv_measurePreserving (descMixedLaw a) (mixedUniv a) 36
  have hpi := MeasurePreserving.symm (descEquiv 36) hp
  unfold actualFinPrefixGood actualCellMass
  split
  · let G:=descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36
    have hG : MeasurableSet G:=descPrefixGood_measurable _ _ (actualPrefixShift_measurable c γ Δ) 36
    have he : (Measure.pi fun i:Fin 36=>descMixedLaw a i.val) ((descEquiv 36).symm ⁻¹' G)=
      descPrefixLaw (descMixedLaw a) 36 G := by
      rw [←hpi.map_eq,Measure.map_apply (descEquiv 36).symm.measurable hG]
    rw [he]
    unfold actualSuccessMass
    have hfin : descPrefixLaw (descMixedLaw a) 36 G ≠ ⊤ := by
      apply ne_of_lt
      apply lt_of_le_of_lt (measure_mono (subset_univ G))
      rw [descPrefixLaw_univ _ (mixedUniv a)]
      exact ENNReal.one_lt_top
    exact (ENNReal.ofReal_toReal hfin).symm
  · simp

/-- The actual probability of failing the checked original prefix tests,
not merely an abstract numerical success bound. -/
theorem actualPhysicalPrefix_bad_mass (n k:ℕ) (c γ Δ:ℝ) (a:Option ℕ) :
    (Measure.pi (fun i:Fin 36=>descMixedLaw a i.val)) (actualFinPrefixGood n k c γ Δ)ᶜ =
    ENNReal.ofReal (1-actualCellMass n k c γ Δ a) := by
  let μ:=Measure.pi (fun i:Fin 36=>descMixedLaw a i.val)
  have hu:μ univ=1 := by
    unfold μ
    rw [Measure.pi_univ]
    simp only [mixedUniv,Finset.prod_const_one]
  have hg:μ (actualFinPrefixGood n k c γ Δ)≠⊤:=by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (subset_univ _))
    rw [hu]
    exact ENNReal.one_lt_top
  change μ (actualFinPrefixGood n k c γ Δ)ᶜ = _
  rw [measure_compl (actualFinPrefixGood_measurable n k c γ Δ) hg,hu]
  change 1-(Measure.pi fun i:Fin 36=>descMixedLaw a i.val) (actualFinPrefixGood n k c γ Δ)=_
  rw [actualPhysicalPrefix_good_mass,ENNReal.ofReal_sub _ (actualCellMass_range n k c γ Δ a).1]
  simp

#print axioms actualFinPrefixGood_measurable
#print axioms actualPhysicalPrefix_good_mass
#print axioms actualPhysicalPrefix_bad_mass
end
end ChapterSixVolume
