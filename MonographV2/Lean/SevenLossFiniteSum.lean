import SevenLossFiniteSumCore
import SevenVolumeTotalNoTruncation
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000
attribute [local irreducible] actualCellContribution contribution cell cellRaw losses sum24
/-- The published loss integer is exactly the original finite sum of all
q/bin failures, with the unrounded real subtraction (not Nat clipping). -/
theorem actualLoss_finite_real (n:ℕ) (hn:1≤n) (hn':n≤24) :
    (losses n:ℝ) =
      (812*24*288*U:ℕ) -
      ∑ k∈Finset.range 288,
        ((∑ m∈Finset.range 24,((cell n (m+1) k).2:ℝ))+
          48*((cell n 24 k).1:ℝ)) := by
  have hN : sum24 (contribution n) =
      ∑ k∈Finset.range 288,
        ((∑ m∈Finset.range 24,(cell n (m+1) k).2)+48*(cell n 24 k).1) := by
    rw [sum24_actual_sum]
    simp_rw [contribution_actual_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact actualCellContribution_mix n k
  rw [actual_real_loss n hn hn',hN]
  push_cast
  rfl

#print axioms actualLoss_finite_real
end
end ChapterSixVolume
