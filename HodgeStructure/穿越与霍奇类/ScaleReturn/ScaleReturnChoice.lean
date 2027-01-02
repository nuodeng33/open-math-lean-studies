import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ScaleReturn
open MeasureTheory Set
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem missing_point {s t : Set Ω} (h : μ.real s + μ.real t < 1) :
    ∃ x, x ∉ s ∧ x ∉ t := by
  by_contra he
  have hu : univ ⊆ s ∪ t := by
    intro x _
    by_cases hx : x ∈ s
    · exact Or.inl hx
    · exact Or.inr (by_contra fun ht => he ⟨x,hx,ht⟩)
  have h₁ := measureReal_mono (μ := μ) hu
  rw [probReal_univ] at h₁
  exact (h₁.trans (measureReal_union_le _ _)).not_gt h

omit [IsProbabilityMeasure μ] in
theorem expected_lower (N : Ω → ℕ) (hint : Integrable (fun x => (N x : ℝ)) μ)
    (m : ℕ) :
    ((m : ℝ) + 1) * μ.real {x | ((m : ℝ) + 1) ≤ (N x : ℝ)} ≤
      ∫ x, (N x : ℝ) ∂μ := by
  apply mul_meas_ge_le_integral_of_nonneg _ hint
  exact Filter.Eventually.of_forall (fun x => Nat.cast_nonneg _)

end ScaleReturn
