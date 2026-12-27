import SevenSuccessMeasurable
import SevenActualCellMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open Set MeasureTheory
open scoped BigOperators ENNReal Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

def actualAnchorWeight (i:ℕ) : ℝ := ((44-sevenSlotAt i:ℕ):ℝ)
def actualQWeighted (n k:ℕ) (c γ Δ:ℝ) : ℝ :=
  ∑ i∈Finset.range 36, actualAnchorWeight i * actualCellMass n k c γ Δ (some i)

private theorem qMixedUniv (a:Option ℕ) (i:ℕ) : descMixedLaw a i univ=1 := by
  unfold descMixedLaw
  split
  · unfold signLaw
    rw [smul_apply,add_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),Measure.dirac_apply_of_mem (mem_univ _)]
    rw [show (1+1:ℝ≥0∞)=2 by norm_num,one_div]
    exact ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by simp : (2:ℝ≥0∞)≠⊤)
  · exact unitLaw_univ

theorem actualCellMass_range (n k:ℕ) (c γ Δ:ℝ) (a:Option ℕ) :
    0≤actualCellMass n k c γ Δ a ∧ actualCellMass n k c γ Δ a≤1 := by
  unfold actualCellMass
  split
  · unfold actualSuccessMass
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    have h := measure_mono (μ:=descPrefixLaw (descMixedLaw a) 36)
      (subset_univ (descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36))
    rw [descPrefixLaw_univ _ (qMixedUniv a)] at h
    simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) h
  · norm_num

attribute [local irreducible] actualSuccessMass extra actualAnchorWeight

private theorem actualQWeighted_measurable (n k:ℕ) (σ γ Δ:ℝ) :
    Measurable (fun q:ℝ=>actualQWeighted n k (σ*q/22) γ Δ) := by
  unfold actualQWeighted
  apply Finset.measurable_sum
  intro i _
  have hcell : Measurable (fun q:ℝ=>actualCellMass n k (σ*q/22) γ Δ (some i)) := by
    by_cases he:extra n k=true
    · have hpar : Measurable (fun q:ℝ=>(σ*q/22,γ,Δ)) := by fun_prop
      have hh := (actualSuccessMass_measurable n k (some i)).comp hpar
      change Measurable (fun q:ℝ=>actualSuccessMass n k (σ*q/22) γ Δ (some i)) at hh
      simpa only [actualCellMass,he,ite_true] using hh
    · have hf:extra n k=false := Bool.eq_false_of_not_eq_true he
      simp only [actualCellMass,hf,Bool.false_eq_true,ite_false]
      exact measurable_const
  exact hcell.const_mul _

private theorem actualQWeighted_range (n k:ℕ) (c γ Δ:ℝ) :
    0≤actualQWeighted n k c γ Δ ∧ actualQWeighted n k c γ Δ≤
      ∑ i∈Finset.range 36, actualAnchorWeight i := by
  unfold actualQWeighted
  constructor
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by unfold actualAnchorWeight; positivity) (actualCellMass_range n k c γ Δ _).1
  · apply Finset.sum_le_sum
    intro i _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (actualCellMass_range n k c γ Δ (some i)).2 (by unfold actualAnchorWeight; positivity)

theorem actualQWeighted_integrable (n k:ℕ) (σ γ Δ l u:ℝ) (hlu:l≤u) :
    IntervalIntegrable (fun q=>actualQWeighted n k (σ*q/22) γ Δ) volume l u := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlu]
  have hf := actualQWeighted_measurable n k σ γ Δ
  apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    hf.aestronglyMeasurable (∑ i∈Finset.range 36, actualAnchorWeight i)
  filter_upwards with q
  rw [Real.norm_eq_abs,abs_of_nonneg (actualQWeighted_range n k (σ*q/22) γ Δ).1]
  exact (actualQWeighted_range n k (σ*q/22) γ Δ).2

private theorem rowWeight_eq (n m i:ℕ) (hi:i<36) :
    ((44-(slots.map (rowData n m))[i]!.1:ℕ):ℝ)=actualAnchorWeight i := by
  have hs:i<slots.length := by simpa only [sevenSlots_length] using hi
  have hm:i<(slots.map (rowData n m)).length := by simpa only [List.length_map] using hs
  rw [getElem!_pos (slots.map (rowData n m)) i hm,List.getElem_map]
  simp [rowData,actualAnchorWeight,sevenSlotAt,hs]

/-- A genuine q-bin integral, for either original sign, contains the
conservative weighted single-anchor success times the exact length 1/24.
The integrability has been proved from the actual joint success law. -/
theorem actualQBin_lower (n m k:ℕ) (σ γ Δ t κ:ℝ)
    (hm:1≤m) (hσ:|σ|=1) (hγ:|γ|=t^2) (hΔ:|Δ|=t*κ)
    (ht0:0≤t) (ht:t≤(A:ℝ)*n/B)
    (hk0:0≤κ) (hk:κ≤((k:ℝ)+1)/2880) :
    scaleNat U (cell n m k).2/24 ≤
      ∫ q in (((m:ℝ)-1)/24)..((m:ℝ)/24), actualQWeighted n k (σ*q/22) γ Δ := by
  have hlu : (((m:ℝ)-1)/24)≤(m:ℝ)/24 := by linarith
  have hm' : (1:ℝ)≤m := by exact_mod_cast hm
  have hI := actualQWeighted_integrable n k σ γ Δ _ _ hlu
  have hb := intervalIntegral.integral_mono_on (μ:=volume) hlu
    (intervalIntegrable_const (c:=scaleNat U (cell n m k).2)) hI
    (by
      intro q hq
      have hq0:0≤q := by linarith only [hm',hq.1]
      have hc:|σ*q/22|≤q/22 := by rw [abs_div,abs_mul,hσ,abs_of_nonneg hq0,one_mul,abs_of_nonneg (by norm_num : 0≤(22:ℝ))]
      have hh := (cell_actualMass n m k (σ*q/22) γ Δ q t κ hq0 hc hq.2 hγ hΔ ht0 ht hk0 hk).2
      apply hh.trans_eq
      unfold actualQWeighted
      dsimp only
      apply Finset.sum_congr rfl
      intro i hi
      rw [rowWeight_eq n m i (Finset.mem_range.mp hi)])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  convert hb using 1
  ring

/-- Ordinary row 42 is the maximizing coordinate with weight 2, so
q=1 and the ordinary product uses the final q-bin. -/
theorem actualQAnchor42_lower (n k:ℕ) (σ γ Δ t κ:ℝ)
    (hσ:|σ|=1) (hγ:|γ|=t^2) (hΔ:|Δ|=t*κ)
    (ht0:0≤t) (ht:t≤(A:ℝ)*n/B)
    (hk0:0≤κ) (hk:κ≤((k:ℝ)+1)/2880) :
    2*scaleNat U (cell n 24 k).1≤2*actualCellMass n k (σ/22) γ Δ none := by
  have hc:|σ/22|≤(1:ℝ)/22 := by rw [abs_div,hσ,abs_of_nonneg (by norm_num : 0≤(22:ℝ))]
  have h := (cell_actualMass n 24 k (σ/22) γ Δ 1 t κ (by norm_num) hc (by norm_num)
       hγ hΔ ht0 ht hk0 hk).1
  exact mul_le_mul_of_nonneg_left h (by norm_num)

#print axioms actualQBin_lower
#print axioms actualQAnchor42_lower
end
end ChapterSixVolume
