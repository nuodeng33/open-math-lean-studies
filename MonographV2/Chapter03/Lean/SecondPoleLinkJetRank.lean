import SecondFiniteConstantChart13
import SecondFiniteConstantChart16
import SecondFiniteConstantChart18
import SecondFiniteConstantChart20
import SecondFiniteConstantChart21
import SecondFiniteConstantNeitherBase24
import SecondPoleLinkJetThird

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
variable {E : Type} [Field E] [Algebra ℚ E]

theorem jet_rank13 (z : ℕ→E)
    (hAI : AlgebraicIndependent ℚ (biScalarLabels z)) (h : JetThird z) : False := by
  obtain ⟨⟨h0,h1,h2,h3⟩,hH,hJ,h6,h7,h8⟩ := h
  refine constantChart13_rank_excluded z ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hAI
  · rw [show chartPacked004Value2=biProjectedRow2 by decide +kernel]
    exact hH
  · rw [show chartPacked004Value1=biProjectedRow1 by decide +kernel]
    exact hJ
  · exact h6
  · exact h7
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h8

#print axioms jet_rank13

theorem jet_rank16 (z : ℕ→E)
    (hAI : AlgebraicIndependent ℚ (biScalarLabels z)) (h : JetFourth z) : False := by
  obtain ⟨⟨h0,h1,h2,h3⟩,hT⟩ := h
  refine constantChart16_rank_excluded z ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hAI
  · rw [show chartPacked046Value0=chartPacked004Value0 by decide +kernel]
    exact h0
  · rw [show chartPacked046Value677=chartPacked044Value677 by decide +kernel]
    exact h1
  · rw [show chartPacked046Value678=chartPacked044Value678 by decide +kernel]
    exact h2
  · rw [show chartPacked046Value679=chartPacked044Value679 by decide +kernel]
    exact h3
  · rw [show chartPacked046Value751=jet_tangent_rp 0 by decide +kernel]
    exact hT 0
  · rw [show chartPacked047Value752=jet_tangent_rp 1 by decide +kernel]
    exact hT 1
  · rw [show chartPacked047Value753=jet_tangent_rp 2 by decide +kernel]
    exact hT 2
  · rw [show chartPacked047Value754=jet_tangent_rp 3 by decide +kernel]
    exact hT 3
  · rw [show chartPacked047Value755=jet_tangent_rp 4 by decide +kernel]
    exact hT 4
  · rw [show chartPacked047Value756=jet_tangent_rp 5 by decide +kernel]
    exact hT 5
  · rw [show chartPacked047Value757=jet_tangent_rp 6 by decide +kernel]
    exact hT 6

#print axioms jet_rank16

theorem jet_rank18 (z : ℕ→E) (ha : z 0=0) (hf : z 2=1)
    (hAI : AlgebraicIndependent ℚ (biScalarLabels z)) (h : JetThird (secondChartMask false true z)) : False := by
  obtain ⟨⟨h0,h1,h2,h3⟩,hH,hJ,h6,h7,h8⟩ := h
  refine constantChart18_rank_excluded z ha hf ?_ ?_ ?_ ?_ ?_ ?_ ?_ hAI
  · rw [show chartPacked031Value202=secondChartProject false true 41 (chartPacked004Value0) by decide +kernel,
      secondChartProject_eval]
    exact h0
  · rw [show chart22Val798=secondChartProject false true 41 (chartPacked044Value677) by decide +kernel,
      secondChartProject_eval]
    exact h1
  · rw [show chart22Val800=secondChartProject false true 41 (chartPacked044Value680) by decide +kernel,
      secondChartProject_eval]
    exact h6
  · rw [show chartPacked054Value801=secondChartProject false true 41 (chartPacked044Value682) by decide +kernel,
      secondChartProject_eval]
    exact h8
  · rw [show chartPacked054Value799=secondChartProject false true 41 (chartPacked044Value679) by decide +kernel,
      secondChartProject_eval]
    exact h3
  · rw [show chartPacked054Value678=secondChartProject false true 41 (chartPacked044Value678) by decide +kernel,
      secondChartProject_eval]
    exact h2
  · rw [show chartPacked054Value681=secondChartProject false true 41 (chartPacked044Value681) by decide +kernel,
      secondChartProject_eval]
    exact h7

#print axioms jet_rank18

theorem jet_rank20 (z : ℕ→E) (ha : z 0=0) (hf : z 2=1)
    (hAI : AlgebraicIndependent ℚ (biScalarLabels z)) (h : JetFourth (secondChartMask false true z)) : False := by
  obtain ⟨⟨h0,h1,h2,h3⟩,hT⟩ := h
  refine constantChart20_rank_excluded z ha hf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hAI
  · rw [show chartPacked031Value202=secondChartProject false true 41 (chartPacked004Value0) by decide +kernel,
      secondChartProject_eval]
    exact h0
  · rw [show chart22Val798=secondChartProject false true 41 (chartPacked044Value677) by decide +kernel,
      secondChartProject_eval]
    exact h1
  · rw [show chartPacked054Value678=secondChartProject false true 41 (chartPacked044Value678) by decide +kernel,
      secondChartProject_eval]
    exact h2
  · rw [show chartPacked054Value799=secondChartProject false true 41 (chartPacked044Value679) by decide +kernel,
      secondChartProject_eval]
    exact h3
  · rw [show chartPacked054Value868=secondChartProject false true 41 (jet_tangent_rp 1) by decide +kernel,
      secondChartProject_eval]
    exact hT 1
  · rw [show chartPacked054Value753=secondChartProject false true 41 (jet_tangent_rp 2) by decide +kernel,
      secondChartProject_eval]
    exact hT 2
  · rw [show chartPacked054Value870=secondChartProject false true 41 (jet_tangent_rp 4) by decide +kernel,
      secondChartProject_eval]
    exact hT 4
  · rw [show chartPacked054Value756=secondChartProject false true 41 (jet_tangent_rp 5) by decide +kernel,
      secondChartProject_eval]
    exact hT 5
  · rw [show chartPacked054Value869=secondChartProject false true 41 (jet_tangent_rp 3) by decide +kernel,
      secondChartProject_eval]
    exact hT 3

#print axioms jet_rank20

theorem jet_rank21 (z : ℕ→E) (ha : z 0=1)
    (hAI : AlgebraicIndependent ℚ (biScalarLabels z)) (h : JetFourth (secondChartMask false true z)) : False := by
  obtain ⟨⟨h0,h1,h2,h3⟩,hT⟩ := h
  refine constantChart21_rank_excluded z ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hAI
  · rw [show chartPacked035Value202=secondChartProject false true 41 (chartPacked004Value0) by decide +kernel,
      secondChartProject_eval]
    exact h0
  · rw [show chartPacked054Value798=secondChartProject false true 41 (chartPacked044Value677) by decide +kernel,
      secondChartProject_eval]
    exact h1
  · rw [show chartPacked054Value678=secondChartProject false true 41 (chartPacked044Value678) by decide +kernel,
      secondChartProject_eval]
    exact h2
  · rw [show chartPacked056Value868=secondChartProject false true 41 (jet_tangent_rp 1) by decide +kernel,
      secondChartProject_eval]
    exact hT 1
  · rw [show chartPacked056Value753=secondChartProject false true 41 (jet_tangent_rp 2) by decide +kernel,
      secondChartProject_eval]
    exact hT 2
  · rw [show chartPacked056Value756=secondChartProject false true 41 (jet_tangent_rp 5) by decide +kernel,
      secondChartProject_eval]
    exact hT 5
  · rw [show chartPacked056Value867=secondChartProject false true 41 (jet_tangent_rp 0) by decide +kernel,
      secondChartProject_eval]
    exact hT 0
  · rw [show chartPacked056Value869=secondChartProject false true 41 (jet_tangent_rp 3) by decide +kernel,
      secondChartProject_eval]
    exact hT 3
  · rw [show chartPacked056Value870=secondChartProject false true 41 (jet_tangent_rp 4) by decide +kernel,
      secondChartProject_eval]
    exact hT 4
  · rw [show chartPacked054Value799=secondChartProject false true 41 (chartPacked044Value679) by decide +kernel,
      secondChartProject_eval]
    exact h3

#print axioms jet_rank21

theorem jet_rank24 (z : ℕ→E) (ha : z 0=1) (hb : z 1=1)
    (hAI : AlgebraicIndependent ℚ (biScalarLabels z)) (h : JetFourth (secondChartMask false false z)) : False := by
  obtain ⟨⟨h0,h1,h2,h3⟩,hT⟩ := h
  refine constantNeitherBase24_rank_excluded z ha hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hAI
  · rw [show chartPacked043Value469=secondChartProject false false 41 (chartPacked004Value0) by decide +kernel,
      secondChartProject_eval]
    exact h0
  · rw [show chartPacked054Value798=secondChartProject false false 41 (chartPacked044Value677) by decide +kernel,
      secondChartProject_eval]
    exact h1
  · rw [show chartPacked056Value868=secondChartProject false false 41 (jet_tangent_rp 1) by decide +kernel,
      secondChartProject_eval]
    exact hT 1
  · rw [show chartPacked061Value1060=secondChartProject false false 41 (jet_tangent_rp 2) by decide +kernel,
      secondChartProject_eval]
    exact hT 2
  · rw [show chartPacked061Value1059=secondChartProject false false 41 (jet_tangent_rp 0) by decide +kernel,
      secondChartProject_eval]
    exact hT 0
  · rw [show chartPacked061Value1061=secondChartProject false false 41 (jet_tangent_rp 3) by decide +kernel,
      secondChartProject_eval]
    exact hT 3
  · rw [show chartPacked056Value870=secondChartProject false false 41 (jet_tangent_rp 4) by decide +kernel,
      secondChartProject_eval]
    exact hT 4
  · rw [show chartPacked061Value1019=secondChartProject false false 41 (chartPacked044Value678) by decide +kernel,
      secondChartProject_eval]
    exact h2
  · rw [show chartPacked061Value1020=secondChartProject false false 41 (chartPacked044Value679) by decide +kernel,
      secondChartProject_eval]
    exact h3

#print axioms jet_rank24

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


