import SecondPoleLinkJetRank
import SecondFiniteSwapConsumer

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
variable {E : Type} [Field E] [Algebra ℚ E]

theorem jet_mask_row_swap (A B : Bool) (z : ℕ→E) (r s : RP)
    (h : (SwapDigits.rearrange SwapDigits.original (secondChartProject B A 41 r)).Perm
      (secondChartProject A B 41 s)) :
    evalR 41 (secondChartMask B A (secondFiniteSwap z)) r=
      evalR 41 (secondChartMask A B z) s := by
  rw [←secondChartProject_eval,←secondChartProject_eval]
  refine (SwapDigits.evaluate _ _ SwapDigits.original (secondFiniteSwap_rel z)
    (secondChartProject B A 41 r)).trans ?_
  exact secondEvalR_perm 41 z h

theorem jet_mask_heads_swap (A B : Bool) (z : ℕ→E)
    (h : ConstantHeads (secondChartMask A B z)) :
    ConstantHeads (secondChartMask B A (secondFiniteSwap z)) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · exact (jet_mask_row_swap A B z chartPacked004Value0 chartPacked004Value0
      (by cases A <;> cases B <;> decide +kernel)).trans h0
  · exact (jet_mask_row_swap A B z chartPacked044Value677 chartPacked044Value678
      (by cases A <;> cases B <;> decide +kernel)).trans h2
  · exact (jet_mask_row_swap A B z chartPacked044Value678 chartPacked044Value677
      (by cases A <;> cases B <;> decide +kernel)).trans h1
  · exact (jet_mask_row_swap A B z chartPacked044Value679 chartPacked044Value679
      (by cases A <;> cases B <;> decide +kernel)).trans h3

theorem jet_mask_third_swap (z : ℕ→E) (h : JetThird (secondChartMask true false z)) :
    JetThird (secondChartMask false true (secondFiniteSwap z)) := by
  obtain ⟨hh,hH,hJ,h6,h7,h8⟩ := h
  refine ⟨jet_mask_heads_swap true false z hh,
    (secondFiniteSwap_mask_row2 true false z).trans hH,
    (secondFiniteSwap_mask_row1 true false z).trans hJ,?_,?_,?_⟩
  · exact (jet_mask_row_swap true false z chartPacked044Value680 chartPacked044Value681
      (by decide +kernel)).trans h7
  · exact (jet_mask_row_swap true false z chartPacked044Value681 chartPacked044Value680
      (by decide +kernel)).trans h6
  · exact (jet_mask_row_swap true false z chartPacked044Value682 chartPacked044Value682
      (by decide +kernel)).trans h8

theorem jet_mask_fourth_swap (z : ℕ→E) (h : JetFourth (secondChartMask true false z)) :
    JetFourth (secondChartMask false true (secondFiniteSwap z)) := by
  refine ⟨jet_mask_heads_swap true false z h.1,fun i => ?_⟩
  fin_cases i
  · exact (jet_mask_row_swap true false z (jet_tangent_rp 0) (jet_tangent_rp 0)
      (by decide +kernel)).trans (h.2 0)
  · exact (jet_mask_row_swap true false z (jet_tangent_rp 1) (jet_tangent_rp 2)
      (by decide +kernel)).trans (h.2 2)
  · exact (jet_mask_row_swap true false z (jet_tangent_rp 2) (jet_tangent_rp 1)
      (by decide +kernel)).trans (h.2 1)
  · exact (jet_mask_row_swap true false z (jet_tangent_rp 3) (jet_tangent_rp 3)
      (by decide +kernel)).trans (h.2 3)
  · exact (jet_mask_row_swap true false z (jet_tangent_rp 4) (jet_tangent_rp 5)
      (by decide +kernel)).trans (h.2 5)
  · exact (jet_mask_row_swap true false z (jet_tangent_rp 5) (jet_tangent_rp 4)
      (by decide +kernel)).trans (h.2 4)
  · exact (jet_mask_row_swap true false z (jet_tangent_rp 6) (jet_tangent_rp 6)
      (by decide +kernel)).trans (h.2 6)

def JetPriority (a f : E) := a=1 ∨ (a=0 ∧ f=1)

theorem jet_one_lost (z : ℕ→E) (hAI : AlgebraicIndependent ℚ (biScalarLabels z))
    (hp : JetPriority (z 0) (z 2))
    (h : JetFourth (secondChartMask false true z) ∨
      (z 0=0 ∧ JetThird (secondChartMask false true z))) : False := by
  rcases h with h|⟨h0,h⟩
  · rcases hp with h0|⟨h0,h2⟩
    · exact jet_rank21 z h0 hAI h
    exact jet_rank20 z h0 h2 hAI h
  exact jet_rank18 z h0 ((hp.resolve_left (by rw [h0];exact zero_ne_one)).2) hAI h

theorem jet_second_lost (z : ℕ→E) (hAI : AlgebraicIndependent ℚ (biScalarLabels z))
    (hp : JetPriority (z 1) (z 3))
    (h : JetFourth (secondChartMask true false z) ∨
      (z 1=0 ∧ JetThird (secondChartMask true false z))) : False := by
  apply jet_one_lost (secondFiniteSwap z) (secondFiniteSwap_independent z hAI) hp
  rcases h with h|⟨h0,h⟩
  · exact Or.inl (jet_mask_fourth_swap z h)
  exact Or.inr ⟨h0,jet_mask_third_swap z h⟩

#print axioms jet_mask_row_swap
#print axioms jet_mask_heads_swap
#print axioms jet_mask_third_swap
#print axioms jet_mask_fourth_swap
#print axioms JetPriority
#print axioms jet_one_lost
#print axioms jet_second_lost
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
