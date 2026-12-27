import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open Set MeasureTheory
open scoped BigOperators Interval
namespace ChapterSixVolume
noncomputable section

/-- Actual 24 t-bins, with the original rational upper endpoint T. -/
def sevenTGrid (n:ℕ) : ℝ := (707107/1000000:ℝ)*n/24

def sevenGridWeight (n:ℕ) : ℕ := 3*n*n+3*n+1

theorem sevenTGrid_mono (n:ℕ) : sevenTGrid n ≤ sevenTGrid (n+1) := by
  unfold sevenTGrid
  push_cast
  linarith

theorem sevenTGrid_integral_weight (n:ℕ) (z:ℝ) :
    (∫ t in sevenTGrid n..sevenTGrid (n+1), t^2*z) =
      ((707107/1000000:ℝ)^3/(3*24^3))*(sevenGridWeight n:ℝ)*z := by
  rw [intervalIntegral.integral_mul_const,integral_pow]
  unfold sevenTGrid sevenGridWeight
  push_cast
  ring

/-- The actual cellwise tail integral after averaging q and k. Endpoints
are null under Lebesgue measure; no boundary-regularity assumption is
needed for the conditional failure function. -/
theorem sevenTGrid_integral_upper (f : ℝ→ℝ) (loss : ℕ→ℝ)
    (hf : ∀ n<24, IntervalIntegrable (fun t=>t^2*f t) volume (sevenTGrid n) (sevenTGrid (n+1)))
    (hcell : ∀ n<24, ∀ t∈Ioo (sevenTGrid n) (sevenTGrid (n+1)), f t≤loss (n+1)) :
    (∫ t in (0:ℝ)..(707107/1000000:ℝ), t^2*f t) ≤
      ((707107/1000000:ℝ)^3/(3*24^3))*(∑ n∈Finset.range 24, (sevenGridWeight n:ℝ)*loss (n+1)) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a:=sevenTGrid) (n:=24)
    (f:=fun t=>t^2*f t) (μ:=volume) hf
  have hzero : sevenTGrid 0=0 := by norm_num [sevenTGrid]
  have hlast : sevenTGrid 24=(707107/1000000:ℝ) := by norm_num [sevenTGrid]
  rw [hzero,hlast] at hsum
  rw [← hsum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [← mul_assoc,← sevenTGrid_integral_weight]
  apply intervalIntegral.integral_mono_on_of_le_Ioo (sevenTGrid_mono n) (hf n (Finset.mem_range.mp hn))
    (((continuous_pow 2).mul continuous_const).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_left (hcell n (Finset.mem_range.mp hn) t ht) (sq_nonneg t)

#print axioms sevenTGrid_integral_weight
#print axioms sevenTGrid_integral_upper
end
end ChapterSixVolume
