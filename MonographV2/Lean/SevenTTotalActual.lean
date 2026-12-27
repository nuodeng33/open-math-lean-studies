import SevenKTotalActual
import SevenGridNumericalConsumer
open MeasureTheory Set
open scoped BigOperators ENNReal Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000
attribute [local irreducible] losses actualKTotal

/-- Actual original conditional uncovered upper integral for each choice
of the three fair signs. The factor 2/820 is the original t/k Jacobian
and the radial eighth moment after the anchor weights are summed. -/
def actualSevenFailureUpper (σ sγ sΔ:ℝ) : ℝ :=
  (2/820:ℝ)*∑ n∈Finset.range 24,
    ∫ t in sevenTGrid n..sevenTGrid (n+1),
      t^2*actualKTotal (n+1) σ sγ sΔ t

private theorem actualGrid_endpoint (n:ℕ) : sevenTGrid n=(A:ℝ)*n/B := by
  norm_num [sevenTGrid,A,B]
  ring

private theorem actualTCell_integrable (n:ℕ) (hn:n<24) (σ sγ sΔ:ℝ) :
    IntervalIntegrable (fun t=>t^2*actualKTotal (n+1) σ sγ sΔ t) volume
      (sevenTGrid n) (sevenTGrid (n+1)) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (sevenTGrid_mono n)]
  have hf : Measurable (fun t=>t^2*actualKTotal (n+1) σ sγ sΔ t) :=
    (measurable_id.pow_const _).mul (actualKTotal_measurable (n+1) σ sγ sΔ)
  apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    hf.aestronglyMeasurable 812
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  have ht0:0≤t := (show 0≤sevenTGrid n by unfold sevenTGrid;positivity).trans ht.1
  have hn' : (n:ℝ)+1≤24 := by exact_mod_cast (show n+1≤24 by omega)
  have ht1:t≤1 := by
    have he := ht.2
    unfold sevenTGrid at he
    push_cast at he
    linarith only [hn',he]
  have hsq:t^2≤1:=by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hh := actualKTotal_range (n+1) σ sγ sΔ t
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg t) hh.1)]
  have h := mul_le_mul_of_nonneg_right hsq hh.1
  linarith only [hh.2,h]

private theorem actualTCell_bound (n:ℕ) (hn:n<24) (σ sγ sΔ:ℝ)
    (hσ:|σ| = 1) (hγ:|sγ| = 1) (hΔ:|sΔ| = 1) :
    (∫ t in sevenTGrid n..sevenTGrid (n+1),t^2*actualKTotal (n+1) σ sγ sΔ t) ≤
      ((707107/1000000:ℝ)^3/(3*24^3))*(sevenGridWeight n:ℝ)*
        ((losses (n+1):ℝ)/(24*(U:ℝ)*2880)) := by
  rw [←sevenTGrid_integral_weight]
  apply intervalIntegral.integral_mono_on (sevenTGrid_mono n)
    (actualTCell_integrable n hn σ sγ sΔ)
    (((continuous_pow 2).mul continuous_const).intervalIntegrable _ _)
  intro t ht
  have ht0:0≤t := (show 0≤sevenTGrid n by unfold sevenTGrid;positivity).trans ht.1
  have ht' := ht.2
  rw [actualGrid_endpoint] at ht'
  exact mul_le_mul_of_nonneg_left
    (actualKTotal_bound (n+1) σ sγ sΔ t (by omega) (by omega) hσ hγ hΔ ht0 ht')
    (sq_nonneg t)

private theorem actualTGroup_sum (f:ℕ→ℝ) :
    (∑ n∈Finset.range 24, ((707107/1000000:ℝ)^3/(3*24^3))*(sevenGridWeight n:ℝ)*
        (f (n+1)/(24*(U:ℝ)*2880))) =
    ((707107/1000000:ℝ)^3/(3*24^3))*
      (∑ n∈Finset.range 24, (sevenGridWeight n:ℝ)*f (n+1))/(24*(U:ℝ)*2880) := by
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Genuine complete q/k/t conditional integral upper estimate of the
original seven-volume theorem, for any fixed valid sign choices. Uses
the already independently verified exact arithmetic aggregate. -/
theorem actualSevenFailureUpper_strict (σ sγ sΔ:ℝ)
    (hσ:|σ| = 1) (hγ:|sγ| = 1) (hΔ:|sΔ| = 1) :
    actualSevenFailureUpper σ sγ sΔ < 17278/1000000 := by
  unfold actualSevenFailureUpper
  have hs:=Finset.sum_le_sum (fun n hn=>actualTCell_bound n (Finset.mem_range.mp hn) σ sγ sΔ hσ hγ hΔ)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2/820))
  rw [actualTGroup_sum (fun i:ℕ=>(losses i:ℝ))]
  have ht : (∑ n∈Finset.range 24, (sevenGridWeight n:ℝ)*(losses (n+1):ℝ)) =
      ((weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses:ℕ):ℝ) := by
    exact_mod_cast sevenGrid_grouped losses
  rw [ht]
  have hq : (finalUncoveredOf (weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses):ℝ) < ((17278/1000000:ℚ):ℝ) := by
    exact_mod_cast finalUncovered_strict
  have he : (2/820:ℝ)*(((707107/1000000:ℝ)^3/(3*24^3))*
      ((weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses:ℕ):ℝ)/(24*(U:ℝ)*2880)) =
      (finalUncoveredOf (weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses):ℝ) := by
    generalize (weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses:ℕ)=z
    unfold finalUncoveredOf
    push_cast
    ring
  rw [he]
  have hcast : ((17278/1000000:ℚ):ℝ) = (17278/1000000:ℝ) := by norm_num
  rw [hcast] at hq
  exact hq

#print axioms actualSevenFailureUpper_strict
end
end ChapterSixVolume
