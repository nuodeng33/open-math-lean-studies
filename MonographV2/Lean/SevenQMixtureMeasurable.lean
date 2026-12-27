import SevenActualQFull
import SevenAnchorWeights
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set
open scoped BigOperators ENNReal Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

attribute [local irreducible] actualSuccessMass extra actualAnchorWeight

theorem actualCellMass_joint (n k:ℕ) (a:Option ℕ) :
    Measurable (fun p:ℝ×ℝ×ℝ=>actualCellMass n k p.1 p.2.1 p.2.2 a) := by
  by_cases h:extra n k=true
  · simpa only [actualCellMass,h,ite_true] using actualSuccessMass_measurable n k a
  · have h':extra n k=false := Bool.eq_false_of_not_eq_true h
    simp only [actualCellMass,h',Bool.false_eq_true,ite_false]
    exact measurable_const

theorem actualQWeighted_joint (n k:ℕ) :
    Measurable (fun p:ℝ×ℝ×ℝ=>actualQWeighted n k p.1 p.2.1 p.2.2) := by
  unfold actualQWeighted
  apply Finset.measurable_sum
  intro i _
  exact (actualCellMass_joint n k (some i)).const_mul _

/-- Actual q-averaging is jointly measurable in its sign and both
continuous high-coordinate parameters, including q=1 anchor42. -/
theorem actualQMixture_joint (n k:ℕ) :
    Measurable (fun p:ℝ×ℝ×ℝ=>actualQMixture n k p.1 p.2.1 p.2.2) := by
  unfold actualQMixture
  simp only [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
  have hp : Measurable (fun p:(ℝ×ℝ×ℝ)×ℝ =>
      (p.1.1*p.2/22,p.1.2.1,p.1.2.2)) := by fun_prop
  have h := (actualQWeighted_joint n k).comp hp
  have hm : Measurable (fun p : (ℝ×ℝ×ℝ)×ℝ =>
      actualQWeighted n k (p.1.1*p.2/22) p.1.2.1 p.1.2.2) := h
  have hh := hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) 1))
  have hp' : Measurable (fun p:ℝ×ℝ×ℝ=>(p.1/22,p.2.1,p.2.2)) := by fun_prop
  have ha := (actualCellMass_joint n k none).comp hp'
  exact hh.measurable.add (ha.const_mul 2)

private theorem anchorWeight_sum : (∑ i∈Finset.range 36,actualAnchorWeight i)=810 := by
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

theorem actualQWeighted_range_exact (n k:ℕ) (c γ Δ:ℝ) :
    0≤actualQWeighted n k c γ Δ ∧ actualQWeighted n k c γ Δ≤810 := by
  unfold actualQWeighted
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by unfold actualAnchorWeight; positivity) (actualCellMass_range n k c γ Δ _).1
  · rw [←anchorWeight_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (actualCellMass_range n k c γ Δ (some i)).2 (by unfold actualAnchorWeight; positivity)

/-- The true unnormalized success numerator is in [0,812].
This gives bounded integrability of the remaining parameter averages. -/
theorem actualQMixture_range (n k:ℕ) (σ γ Δ:ℝ) :
    0≤actualQMixture n k σ γ Δ ∧ actualQMixture n k σ γ Δ≤812 := by
  unfold actualQMixture
  have hI := actualQWeighted_integrable n k σ γ Δ 0 1 (by norm_num)
  have h0 : (0:ℝ)≤∫ q in (0:ℝ)..1,actualQWeighted n k (σ*q/22) γ Δ := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro q _
    exact (actualQWeighted_range_exact n k (σ*q/22) γ Δ).1
  have h1 : (∫ q in (0:ℝ)..1,actualQWeighted n k (σ*q/22) γ Δ) ≤ 810 := by
    have hb := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1) hI
      (intervalIntegrable_const (c:=(810:ℝ))) (fun q _=>(actualQWeighted_range_exact n k (σ*q/22) γ Δ).2)
    rw [intervalIntegral.integral_const] at hb
    simpa using hb
  have ha:=actualCellMass_range n k (σ/22) γ Δ none
  constructor <;> linarith only [h0,h1,ha.1,ha.2]

#print axioms actualQMixture_joint
#print axioms actualQMixture_range
end
end ChapterSixVolume
