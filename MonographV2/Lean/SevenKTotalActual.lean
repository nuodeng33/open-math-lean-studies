import SevenKBinActual
import SevenLossFiniteSum
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set
open scoped BigOperators ENNReal Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- Full integral over the original 288 k bins, conditional on the
literal t bin and the signs, as a finite sum of genuine real failures. -/
def actualKTotal (n:ℕ) (σ sγ sΔ t:ℝ) : ℝ :=
  ∑ k∈Finset.range 288,
    ∫ κ in sevenKGrid k..sevenKGrid (k+1),812-actualParamMixture n k σ sγ sΔ t κ

private theorem kGrid_mono (k:ℕ) : sevenKGrid k≤sevenKGrid (k+1) := by
  unfold sevenKGrid
  push_cast
  linarith

private theorem kGrid_width (k:ℕ) : sevenKGrid (k+1)-sevenKGrid k=1/2880 := by
  unfold sevenKGrid
  push_cast
  ring

theorem actualKTotal_measurable (n:ℕ) (σ sγ sΔ:ℝ) :
    Measurable (fun t=>actualKTotal n σ sγ sΔ t) := by
  unfold actualKTotal
  apply Finset.measurable_sum
  intro k _
  simp only [intervalIntegral.integral_of_le (kGrid_mono k)]
  have h : Measurable (fun p:ℝ×ℝ=>812-actualParamMixture n k σ sγ sΔ p.1 p.2) :=
    measurable_const.sub (actualParamMixture_joint n k σ sγ sΔ)
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioc (sevenKGrid k) (sevenKGrid (k+1))))).measurable

/-- Boundedness of the actual k-integral, so no extra integrability
hypothesis is needed for the outer t integral. -/
theorem actualKTotal_range (n:ℕ) (σ sγ sΔ t:ℝ) :
    0≤actualKTotal n σ sγ sΔ t ∧ actualKTotal n σ sγ sΔ t≤812/10 := by
  unfold actualKTotal
  constructor
  · apply Finset.sum_nonneg
    intro k _
    apply intervalIntegral.integral_nonneg (kGrid_mono k)
    intro κ _
    exact sub_nonneg.mpr (actualQMixture_range n k σ (sγ*t^2) (sΔ*t*κ)).2
  · have hbin : ∀ k∈Finset.range 288,
        (∫ κ in sevenKGrid k..sevenKGrid (k+1),812-actualParamMixture n k σ sγ sΔ t κ)≤812/2880 := by
      intro k _
      have hI := (intervalIntegrable_const (c:=(812:ℝ))).sub
        (actualParamMixture_integrable n k σ sγ sΔ t _ _ (kGrid_mono k))
      have h:=intervalIntegral.integral_mono_on (μ:=volume) (kGrid_mono k) hI
        (intervalIntegrable_const (c:=(812:ℝ))) (fun κ _=>
          sub_le_self _ (actualQMixture_range n k σ (sγ*t^2) (sΔ*t*κ)).1)
      rw [intervalIntegral.integral_const,smul_eq_mul,kGrid_width] at h
      convert h using 1
      ring
    have hs:=Finset.sum_le_sum hbin
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
    apply hs.trans
    norm_num

private theorem loss_cell_scaled (n k:ℕ) :
    (812-actualCellLowerMass n k)/2880 =
      (812*24*(U:ℝ)-((∑ m∈Finset.range 24,((cell n (m+1) k).2:ℝ))+
        48*((cell n 24 k).1:ℝ)))/(24*(U:ℝ)*2880) := by
  unfold actualCellLowerMass scaleNat
  rw [←Finset.sum_div]
  have hU:(U:ℝ)≠0:=by norm_num [U]
  field_simp
  ring

/-- The exact original finite loss numerator bounds the real conditional
k-failure integral after actual q averaging. No hypothesis about the
numerical certificate is left: its exact natural-to-real formula is used. -/
theorem actualKTotal_bound (n:ℕ) (σ sγ sΔ t:ℝ)
    (hn:1≤n) (hn':n≤24)
    (hσ:|σ| = 1) (hγ:|sγ| = 1) (hΔ:|sΔ| = 1)
    (ht0:0≤t) (ht:t≤(A:ℝ)*n/B) :
    actualKTotal n σ sγ sΔ t≤(losses n:ℝ)/(24*(U:ℝ)*2880) := by
  unfold actualKTotal
  have hbound:=Finset.sum_le_sum
    (fun k (_:k∈Finset.range 288)=>actualKBin_failure_upper n k σ sγ sΔ t hσ hγ hΔ ht0 ht)
  refine hbound.trans_eq ?_
  simp_rw [loss_cell_scaled]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    actualLoss_finite_real n hn hn']
  push_cast
  ring

#print axioms actualKTotal_measurable
#print axioms actualKTotal_range
#print axioms actualKTotal_bound
end
end ChapterSixVolume
