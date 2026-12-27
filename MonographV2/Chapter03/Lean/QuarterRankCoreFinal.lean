import QuarterRankScale
import QuarterRankSmallTwo
import QuarterRankSmallThree
import QuarterRankOneFinal
namespace MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 1500000
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]

/-- The actual four-column normal equations have no nonzero odd kernel
over any field of characteristic zero with independent fixed-output labels. -/
theorem quarter_rank_core (z:Source E) (hi:AlgebraicIndependent ℚ (fixedOut z))
    (hz:ZeroRows z) : ∀ j:Fin 31,21≤j.val→z j=0 := by
  by_cases hm:z 23=0
  · by_cases hn:z 24=0
    · by_cases hf:z 25=0
      · exact free_odd_zero z hz hm hn hf
      · exfalso
        let t:Source E:=oddScale (z 25)⁻¹ z
        have H:AlgebraicIndependent ℚ (fixedOut t) := by dsimp [t];rw [fixedOut_oddScale];exact hi
        exact chartThree_impossible t (zeroRows_oddScale _ _ hz)
          (by simp [t,oddScale,hm]) (by simp [t,oddScale,hn]) (by simp [t,oddScale,hf]) H
    · exfalso
      let t:Source E:=oddScale (z 24)⁻¹ z
      have H:AlgebraicIndependent ℚ (fixedOut t) := by dsimp [t];rw [fixedOut_oddScale];exact hi
      exact chartTwo_impossible t (zeroRows_oddScale _ _ hz)
        (by simp [t,oddScale,hm]) (by simp [t,oddScale,hn]) H
  · exfalso
    let t:Source E:=oddScale (z 23)⁻¹ z
    have H:AlgebraicIndependent ℚ (fixedOut t) := by dsimp [t];rw [fixedOut_oddScale];exact hi
    exact chartOne_impossible t (zeroRows_oddScale _ _ hz) (by simp [t,oddScale,hm]) H

theorem quarter_rank_oddOut (z:Source E) (hi:AlgebraicIndependent ℚ (fixedOut z)) (h:oddOut z=0) :
    ∀ j:Fin 31,21≤j.val→z j=0 :=
  quarter_rank_core z hi (zeroRows_of_oddOut z h)

#print axioms quarter_rank_core
#print axioms quarter_rank_oddOut
end
end MultiplicationBudget.BReflection.QuarterRank
