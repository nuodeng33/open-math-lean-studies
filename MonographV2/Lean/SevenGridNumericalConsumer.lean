import SevenGridIntegralActual
import SevenVolumeTotalSplit
open MeasureTheory Set
open scoped BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
attribute [local irreducible] losses contribution

/-- Actual t-bin weights are the original cubic differences, grouped in
four already verified arithmetic groups. This identity is abstract in f
so never evaluates the large actual loss function. -/
theorem sevenGrid_grouped (f : ℕ→ℕ) :
    (∑ n∈Finset.range 24, sevenGridWeight n*f (n+1)) =
      weightedGroup1Of f+weightedGroup2Of f+weightedGroup3Of f+weightedGroup4Of f := by
  norm_num [Finset.sum_range_succ,sevenGridWeight,weightedGroup1Of,weightedGroup2Of,weightedGroup3Of,weightedGroup4Of]
  ring

private theorem sevenUncovered_real (z : ℕ) :
    (finalUncoveredOf z:ℝ) =
      2*(707107/1000000:ℝ)^3*(1/2880)*(z:ℝ)/(3*24^3*820*24*(U:ℝ)) := by
  unfold finalUncoveredOf
  push_cast
  ring

/-- Exact analytic integration of a real conditional failure upper bound
once it is proven to be bounded on each original t-cell by the actual
unrounded losses. The missing premise is the real measure connection,
not a numerical oracle. All numbers are the original constants. -/
theorem sevenGrid_actualNumericalUpper (f : ℝ→ℝ)
    (hf : ∀ n<24, IntervalIntegrable (fun t=>t^2*f t) volume (sevenTGrid n) (sevenTGrid (n+1)))
    (hcell : ∀ n<24, ∀ t∈Ioo (sevenTGrid n) (sevenTGrid (n+1)), f t≤(losses (n+1):ℝ)) :
    (2*(1/2880:ℝ)/(820*24*(U:ℝ)))*(∫ t in (0:ℝ)..(707107/1000000:ℝ), t^2*f t) < 17278/1000000 := by
  have hgrid := sevenTGrid_integral_upper f (fun n=>(losses n:ℝ)) hf hcell
  have ht : (∑ n∈Finset.range 24, (sevenGridWeight n:ℝ)*(losses (n+1):ℝ)) =
      ((weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses:ℕ):ℝ) := by
    exact_mod_cast sevenGrid_grouped losses
  rw [ht] at hgrid
  have hpos : 0≤2*(1/2880:ℝ)/(820*24*(U:ℝ)) := by positivity
  have hbound := mul_le_mul_of_nonneg_left hgrid hpos
  apply lt_of_le_of_lt hbound
  have hq : (finalUncoveredOf (weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses):ℝ) < ((17278/1000000:ℚ):ℝ) := by
    exact_mod_cast finalUncovered_strict
  rw [sevenUncovered_real] at hq
  have he : (2*(1/2880:ℝ)/(820*24*(U:ℝ)))*
      ((707107/1000000:ℝ)^3/(3*24^3)*((weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses:ℕ):ℝ)) =
      2*(707107/1000000:ℝ)^3*(1/2880)*((weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses:ℕ):ℝ)/(3*24^3*820*24*(U:ℝ)) := by
    generalize (weightedGroup1Of losses+weightedGroup2Of losses+weightedGroup3Of losses+weightedGroup4Of losses) = z
    ring
  rw [he]
  have hcast : ((17278/1000000:ℚ):ℝ) = (17278/1000000:ℝ) := by norm_num
  rw [hcast] at hq
  exact hq

#print axioms sevenGrid_grouped
#print axioms sevenGrid_actualNumericalUpper
end
end ChapterSixVolume
