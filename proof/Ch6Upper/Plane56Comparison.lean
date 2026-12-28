module
public import Ch6Upper.Plane56Cone
public import Hist56.PhysicalFlags

@[expose] public section

/-! Remove the exceptional degree-56 histories in the full coefficient
norm. The multiplier comes from the degree of the proper polynomial
obtained from the verified sieve. No hypothesis on the sphere errors. -/
namespace Ch6Upper.Plane56.ThinError
open Metric MultiplicationBudget.DropUnion
open MF25.ChapterSix MF25.ChapterSix.RealHistory MF25.ChapterSix.UpperComplete
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

theorem comparison :
    ∃ C : ℝ, 0 < C ∧ allError ≤ listedError ∧ listedError ≤ C * allError :=
  compare listed_nonempty (words_stable _) full_stable listed32_subset_full
    OriginalEndpoint.outside_thin

theorem listed_pointwise :
    ∃ C : ℝ, 0 < C ∧ ∀ x : AvoidEucl 57,
      infDist x (completed (wordUnion56 listed32)) ≤ ‖x‖ * (C * allError) := by
  obtain ⟨C,hC,_,he⟩ := comparison
  exact ⟨C,hC,fun x => (listed_bound x).trans (mul_le_mul_of_nonneg_left he (norm_nonneg x))⟩

theorem zero_iff : allError = 0 ↔ listedError = 0 := by
  obtain ⟨C,_,hle,hbound⟩ := comparison
  constructor
  · intro hz
    rw [hz,mul_zero] at hbound
    exact hbound.antisymm (peak_nonneg _)
  · intro hz
    rw [hz] at hle
    exact hle.antisymm (peak_nonneg _)

#print axioms comparison
#print axioms listed_pointwise
#print axioms zero_iff
end
end Ch6Upper.Plane56.ThinError
