import SevenPhysicalPrefixEvent
import SevenQMixtureMeasurable
import SevenQSignLaw
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000
attribute [local irreducible] actualCellMass actualQWeighted actualAnchorWeight

/-- Actual failure of the prefix in the original ordered physical
coordinates, weighted by the exact 36 non-row42 anchor weights. -/
def actualOrdWeightedFailure (n k:ℕ) (c γ Δ:ℝ) : ℝ :=
  ∑ i∈Finset.range 36, actualAnchorWeight i *
    ((Measure.pi (fun j:Fin 36=>descMixedLaw (some i) j.val))
      (actualFinPrefixGood n k c γ Δ)ᶜ).toReal

def actualRow42Failure (n k:ℕ) (c γ Δ:ℝ) : ℝ :=
  ((Measure.pi (fun j:Fin 36=>descMixedLaw none j.val))
      (actualFinPrefixGood n k c γ Δ)ᶜ).toReal

private theorem actualWeightTotal : (∑ i∈Finset.range 36,actualAnchorWeight i)=810 := by
  have h:=originalSevenWeight_sum
  rw [Fin.sum_univ_succ,originalSevenWeight_zero] at h
  have h' : (∑ i:Fin 36,originalSevenWeight i.succ)=810 := by omega
  rw [←Fin.sum_univ_eq_sum_range]
  have he : (∑ i:Fin 36,actualAnchorWeight i.val) =
      (∑ i:Fin 36,(originalSevenWeight i.succ:ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [originalSevenWeight_succ]
    unfold actualAnchorWeight
    rfl
  rw [he]
  exact_mod_cast h'

theorem actualOrdWeightedFailure_eq (n k:ℕ) (c γ Δ:ℝ) :
    actualOrdWeightedFailure n k c γ Δ=810-actualQWeighted n k c γ Δ := by
  unfold actualOrdWeightedFailure actualQWeighted
  have hh : ∀ i:ℕ, ((Measure.pi (fun j:Fin 36=>descMixedLaw (some i) j.val))
      (actualFinPrefixGood n k c γ Δ)ᶜ).toReal = 1-actualCellMass n k c γ Δ (some i) := by
    intro i
    rw [actualPhysicalPrefix_bad_mass,ENNReal.toReal_ofReal (sub_nonneg.mpr
      (actualCellMass_range n k c γ Δ (some i)).2)]
  simp_rw [hh,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,actualWeightTotal]

theorem actualRow42Failure_eq (n k:ℕ) (c γ Δ:ℝ) :
    actualRow42Failure n k c γ Δ=1-actualCellMass n k c γ Δ none := by
  unfold actualRow42Failure
  rw [actualPhysicalPrefix_bad_mass,ENNReal.toReal_ofReal
    (sub_nonneg.mpr (actualCellMass_range n k c γ Δ none).2)]

/-- The actual conditional weighted failures after q averaging and the
row42 maximizing atom equal EXACTLY the 812-success mass used in the
verified original t/k arithmetic. No loss or sign is substituted. -/
theorem actualPhysicalWeightedFailure_eq (n k:ℕ) (σ γ Δ:ℝ) :
    (∫ q in (0:ℝ)..1,actualOrdWeightedFailure n k (σ*q/22) γ Δ) +
      2*actualRow42Failure n k (σ/22) γ Δ = 812-actualQMixture n k σ γ Δ := by
  simp_rw [actualOrdWeightedFailure_eq,actualRow42Failure_eq]
  unfold actualQMixture
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (actualQWeighted_integrable n k σ γ Δ 0 1 (by norm_num)),intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
  ring

#print axioms actualOrdWeightedFailure_eq
#print axioms actualRow42Failure_eq
#print axioms actualPhysicalWeightedFailure_eq
end
end ChapterSixVolume
