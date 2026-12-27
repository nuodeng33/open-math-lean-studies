import QuarterRankCoreFinal
import QuarterRankPhysicalLink
namespace MultiplicationBudget.BReflection.QuarterRank
noncomputable section
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]

/-- For the original H, all ten odd labels vanish if the fifteen odd outputs
vanish and the sixteen fixed output coordinates are algebraically independent. -/
theorem original_H_normal_rank (z:Source E)
    (hi:AlgebraicIndependent ℚ (fun i=>MultiplicationBudget.StagesB.H z (fixedIndex i)))
    (hz:∀ i:Fin 15,MultiplicationBudget.StagesB.H z (oddIndex i)=0) :
    ∀ j:Fin 31,21≤j.val→z j=0 := by
  apply quarter_rank_oddOut z
  · rw [fixedOut_original];exact hi
  · rw [oddOut_original]
    exact funext hz

#print axioms original_H_normal_rank
end
end MultiplicationBudget.BReflection.QuarterRank
