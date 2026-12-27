import SevenOriginalAnchorJointFailure
import SevenPhysicalWeightedFailure
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000
attribute [local irreducible] actualCellMass actualOrdWeightedFailure actualAnchorWeight actualQMixture

private theorem cellFailure_integrable (n k:ℕ) (γ Δ σ:ℝ) (a:Option ℕ) (l u:ℝ) (hlu:l≤u) :
    IntervalIntegrable (fun q=>1-actualCellMass n k (σ*q/22) γ Δ a) volume l u := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlu]
  have hp:Measurable (fun q:ℝ=>(σ*q/22,γ,Δ)) := by fun_prop
  have hh : Measurable (fun q:ℝ=>actualCellMass n k (σ*q/22) γ Δ a) :=
    (actualCellMass_joint n k a).comp hp
  have hf:Measurable (fun q:ℝ=>1-actualCellMass n k (σ*q/22) γ Δ a):=
    measurable_const.sub hh
  apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    hf.aestronglyMeasurable 1
  filter_upwards with q
  have h:=actualCellMass_range n k (σ*q/22) γ Δ a
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.2)]
  exact sub_le_self _ h.1

private def cellFailureIntegral (n k:ℕ) (γ Δ σ:ℝ) (i:ℕ) :=
  ∫ q in (0:ℝ)..1,1-actualCellMass n k (σ*q/22) γ Δ (some i)

private theorem ordinaryFailure_signed (n k:ℕ) (γ Δ:ℝ) (i:Fin 36) :
    ((Measure.pi (originalAnchorLaw i.succ)) (originalPrefixBad37 n k γ Δ)).toReal =
      (1/2:ℝ)*(cellFailureIntegral n k γ Δ 1 i.val+cellFailureIntegral n k γ Δ (-1) i.val) := by
  rw [originalPrefixBad37_non42]
  have h := seven_unit_signed_integral (fun q=>1-actualCellMass n k (q/22) γ Δ (some i.val))
     (by simpa only [one_mul] using cellFailure_integrable n k γ Δ 1 (some i.val) (-1) 0 (by norm_num))
     (by simpa only [one_mul] using cellFailure_integrable n k γ Δ 1 (some i.val) 0 1 (by norm_num))
  simpa only [cellFailureIntegral,one_mul,neg_one_mul] using h

private theorem integralOrdWeightedFailure (n k:ℕ) (γ Δ σ:ℝ) :
    (∑ i:Fin 36,(originalSevenWeight i.succ:ℝ)*cellFailureIntegral n k γ Δ σ i.val) =
      ∫ q in (0:ℝ)..1,actualOrdWeightedFailure n k (σ*q/22) γ Δ := by
  have he:∀ i:Fin 36,(originalSevenWeight i.succ:ℝ)=actualAnchorWeight i.val := by
    intro i
    rw [originalSevenWeight_succ]
    unfold actualAnchorWeight
    rfl
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>actualAnchorWeight i*cellFailureIntegral n k γ Δ σ i)]
  unfold cellFailureIntegral
  simp_rw [←intervalIntegral.integral_const_mul]
  rw [←intervalIntegral.integral_finsetSum (fun i _=>
    (cellFailure_integrable n k γ Δ σ (some i) 0 1 (by norm_num)).const_mul (actualAnchorWeight i))]
  apply intervalIntegral.integral_congr
  intro q _
  unfold actualOrdWeightedFailure
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPhysicalPrefix_bad_mass,ENNReal.toReal_ofReal (sub_nonneg.mpr (actualCellMass_range n k (σ*q/22) γ Δ (some i)).2)]

/-- Exact original weight mixture of all 37 maximizing anchors and
both row42 signs. This is the physical distribution on the normalized
prefix event, not an independent abstract estimate. -/
theorem originalAnchorFailure_weighted_average (n k:ℕ) (γ Δ:ℝ) :
    (∑ a:Fin 37,(originalSevenWeight a:ℝ)*
       ((Measure.pi (originalAnchorLaw a)) (originalPrefixBad37 n k γ Δ)).toReal) =
      (1/2:ℝ)*((812-actualQMixture n k 1 γ Δ)+(812-actualQMixture n k (-1) γ Δ)) := by
  rw [Fin.sum_univ_succ,originalSevenWeight_zero,originalPrefixBad37_row42]
  rw [seven_anchor_signed_integral]
  simp_rw [ordinaryFailure_signed]
  have hs : (∑ i:Fin 36,(originalSevenWeight i.succ:ℝ)*
      ((1/2:ℝ)*(cellFailureIntegral n k γ Δ 1 i.val+cellFailureIntegral n k γ Δ (-1) i.val))) =
      (1/2:ℝ)*((∑ i:Fin 36,(originalSevenWeight i.succ:ℝ)*cellFailureIntegral n k γ Δ 1 i.val)+
        ∑ i:Fin 36,(originalSevenWeight i.succ:ℝ)*cellFailureIntegral n k γ Δ (-1) i.val) := by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs,integralOrdWeightedFailure,integralOrdWeightedFailure]
  have h1:=actualPhysicalWeightedFailure_eq n k 1 γ Δ
  have h2:=actualPhysicalWeightedFailure_eq n k (-1) γ Δ
  rw [actualRow42Failure_eq] at h1 h2
  simp only [Nat.cast_ofNat,one_mul,neg_one_mul] at h1 h2 ⊢
  linarith only [h1,h2]

#print axioms originalAnchorFailure_weighted_average
end
end ChapterSixVolume
