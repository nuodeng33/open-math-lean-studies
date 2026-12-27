import QuarterRankChartTwo
import QuarterRankFixedField
namespace MultiplicationBudget.BReflection.QuarterRank
open Set
noncomputable section
-- Generated recursive closure search deliberately has optional branches.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]

def twoSlope (z:Source E):E := -2*(z 1) - 2*(z 25) + 2*(z 4) - (z 5)
def twoConst (z:Source E):E := -6*((z 1)) ^ 3*(z 13) + 4*((z 1)) ^ 3*(z 15) - 6*((z 1)) ^ 2*(z 13)*(z 25) + 14*((z 1)) ^ 2*(z 13)*(z 4) + 6*((z 1)) ^ 2*(z 13)*(z 5) + 4*((z 1)) ^ 2*(z 15)*(z 25) - 8*((z 1)) ^ 2*(z 15)*(z 4) - 4*((z 1)) ^ 2*(z 15)*(z 5) - 2*((z 1)) ^ 2*(z 16) + 8*(z 1)*(z 13)*(z 25)*(z 4) + 12*(z 1)*(z 13)*(z 25)*(z 5) - 2*(z 1)*(z 13)*(z 3) - 10*(z 1)*(z 13)*((z 4)) ^ 2 - 12*(z 1)*(z 13)*(z 4)*(z 5) - 4*(z 1)*(z 15)*(z 25)*(z 4) - 8*(z 1)*(z 15)*(z 25)*(z 5) + 2*(z 1)*(z 15)*(z 3) + 4*(z 1)*(z 15)*((z 4)) ^ 2 + 8*(z 1)*(z 15)*(z 4)*(z 5) - 2*(z 1)*(z 16)*(z 25) + 4*(z 1)*(z 16)*(z 4) + 3*(z 13)*((z 25)) ^ 2*(z 5) - 2*(z 13)*(z 25)*(z 3) - 2*(z 13)*(z 25)*((z 4)) ^ 2 - 10*(z 13)*(z 25)*(z 4)*(z 5) + 2*(z 13)*(z 3)*(z 4) - (z 13)*(z 3)*(z 5) + 2*(z 13)*((z 4)) ^ 3 + 6*(z 13)*((z 4)) ^ 2*(z 5) - 2*(z 15)*((z 25)) ^ 2*(z 5) + 2*(z 15)*(z 25)*(z 3) + 6*(z 15)*(z 25)*(z 4)*(z 5) - 2*(z 15)*(z 3)*(z 4) + (z 15)*(z 3)*(z 5) - 4*(z 15)*((z 4)) ^ 2*(z 5) + 2*(z 16)*(z 25)*(z 4) + (z 16)*(z 25)*(z 5) - 2*(z 16)*((z 4)) ^ 2
omit [CharZero E] [Algebra ℚ E] in
lemma twoResidual_affine (z:Source E) : twoResidual2 z = twoSlope z*z 17+twoConst z := by
  unfold twoResidual2 twoSlope twoConst
  ring

omit [CharZero E] in
lemma twoSol7_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h25:z 25∈K) : twoSol7 z∈K := by
  unfold twoSol7
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma twoSol9_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h2:z 2∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h6:z 6∈K) (h25:z 25∈K) : twoSol9 z∈K := by
  unfold twoSol9
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma twoSol8_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h2:z 2∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h6:z 6∈K) (h25:z 25∈K) : twoSol8 z∈K := by
  unfold twoSol8
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma twoSol14_mem (K:IntermediateField ℚ E) (z:Source E) (h1:z 1∈K) (h4:z 4∈K) (h13:z 13∈K) (h15:z 15∈K) (h16:z 16∈K) : twoSol14 z∈K := by
  unfold twoSol14
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma twoSol18_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h4:z 4∈K) (h5:z 5∈K) (h13:z 13∈K) (h15:z 15∈K) (h16:z 16∈K) (h17:z 17∈K) (h25:z 25∈K) : twoSol18 z∈K := by
  unfold twoSol18
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma twoSol19_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h2:z 2∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h6:z 6∈K) (h13:z 13∈K) (h15:z 15∈K) (h16:z 16∈K) (h17:z 17∈K) (h25:z 25∈K) : twoSol19 z∈K := by
  unfold twoSol19
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma twoSlope_mem (K:IntermediateField ℚ E) (z:Source E) (h1:z 1∈K) (h4:z 4∈K) (h5:z 5∈K) (h25:z 25∈K) : twoSlope z∈K := by
  unfold twoSlope
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma twoConst_mem (K:IntermediateField ℚ E) (z:Source E) (h1:z 1∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h13:z 13∈K) (h15:z 15∈K) (h16:z 16∈K) (h25:z 25∈K) : twoConst z∈K := by
  unfold twoConst
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

theorem chartTwo_impossible (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1)
    (hi:AlgebraicIndependent ℚ (fixedOut z)) : False := by
  have eqR: twoSlope z*z 17+twoConst z=0 := (twoResidual_affine z).symm.trans (twoResidual2_zero z hz h23 h24)
  by_cases hn:twoSlope z=0
  · let p:Fin 15→E := ![z 0,z 1,z 2,z 3,z 4,z 6,z 10,z 11,z 12,z 13,z 15,z 16,z 17,z 20,z 25]
    let K:=IntermediateField.adjoin ℚ (range p)
    have hm0:z 0∈K := known p 0
    have hm1:z 1∈K := known p 1
    have hm2:z 2∈K := known p 2
    have hm3:z 3∈K := known p 3
    have hm4:z 4∈K := known p 4
    have hm6:z 6∈K := known p 5
    have hm10:z 10∈K := known p 6
    have hm11:z 11∈K := known p 7
    have hm12:z 12∈K := known p 8
    have hm13:z 13∈K := known p 9
    have hm15:z 15∈K := known p 10
    have hm16:z 16∈K := known p 11
    have hm17:z 17∈K := known p 12
    have hm20:z 20∈K := known p 13
    have hm25:z 25∈K := known p 14
    have he:z 5=2*z 4-2*z 1-2*z 25 := by unfold twoSlope at hn; linear_combination -hn
    have hm5:z 5∈K := by rw [he]; exact K.sub_mem (K.sub_mem (K.mul_mem (K.natCast_mem 2) hm4) (K.mul_mem (K.natCast_mem 2) hm1)) (K.mul_mem (K.natCast_mem 2) hm25)
    have hm7:z 7∈K := by rw [twoSol7_eq z hz h23 h24];exact twoSol7_mem K z hm0 hm1 hm3 hm4 hm5 hm25
    have hm9:z 9∈K := by rw [twoSol9_eq z hz h23 h24];exact twoSol9_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm25
    have hm8:z 8∈K := by rw [twoSol8_eq z hz h23 h24];exact twoSol8_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm25
    have hm14:z 14∈K := by rw [twoSol14_eq z hz h23 h24];exact twoSol14_mem K z hm1 hm4 hm13 hm15 hm16
    have hm18:z 18∈K := by rw [twoSol18_eq z hz h23 h24];exact twoSol18_mem K z hm0 hm1 hm4 hm5 hm13 hm15 hm16 hm17 hm25
    have hm19:z 19∈K := by rw [twoSol19_eq z hz h23 h24];exact twoSol19_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm13 hm15 hm16 hm17 hm25
    apply small_range_impossible z hi p
    intro i hiv
    fin_cases i <;> first | contradiction | assumption
  · let p:Fin 15→E := ![z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 10,z 11,z 12,z 13,z 15,z 16,z 20,z 25]
    let K:=IntermediateField.adjoin ℚ (range p)
    have hm0:z 0∈K := known p 0
    have hm1:z 1∈K := known p 1
    have hm2:z 2∈K := known p 2
    have hm3:z 3∈K := known p 3
    have hm4:z 4∈K := known p 4
    have hm5:z 5∈K := known p 5
    have hm6:z 6∈K := known p 6
    have hm10:z 10∈K := known p 7
    have hm11:z 11∈K := known p 8
    have hm12:z 12∈K := known p 9
    have hm13:z 13∈K := known p 10
    have hm15:z 15∈K := known p 11
    have hm16:z 16∈K := known p 12
    have hm20:z 20∈K := known p 13
    have hm25:z 25∈K := known p 14
    have hm17:z 17∈K := affine_mem K (twoSlope_mem K z hm1 hm4 hm5 hm25) (twoConst_mem K z hm1 hm3 hm4 hm5 hm13 hm15 hm16 hm25) hn eqR
    have hm7:z 7∈K := by rw [twoSol7_eq z hz h23 h24];exact twoSol7_mem K z hm0 hm1 hm3 hm4 hm5 hm25
    have hm9:z 9∈K := by rw [twoSol9_eq z hz h23 h24];exact twoSol9_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm25
    have hm8:z 8∈K := by rw [twoSol8_eq z hz h23 h24];exact twoSol8_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm25
    have hm14:z 14∈K := by rw [twoSol14_eq z hz h23 h24];exact twoSol14_mem K z hm1 hm4 hm13 hm15 hm16
    have hm18:z 18∈K := by rw [twoSol18_eq z hz h23 h24];exact twoSol18_mem K z hm0 hm1 hm4 hm5 hm13 hm15 hm16 hm17 hm25
    have hm19:z 19∈K := by rw [twoSol19_eq z hz h23 h24];exact twoSol19_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm13 hm15 hm16 hm17 hm25
    apply small_range_impossible z hi p
    intro i hiv
    fin_cases i <;> first | contradiction | assumption

#print axioms chartTwo_impossible
end
end MultiplicationBudget.BReflection.QuarterRank
