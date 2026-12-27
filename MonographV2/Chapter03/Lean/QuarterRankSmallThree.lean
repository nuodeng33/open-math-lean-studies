import QuarterRankChartThree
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

def threeSlope (z:Source E):E := -(z 7)
def threeConst (z:Source E):E := -2*(z 1)*(z 13)*(z 7) + (z 1)*(z 15)*(z 7) + (z 13)*(z 4)*(z 7) + (z 14)*(z 7)
omit [CharZero E] [Algebra ℚ E] in
lemma threeResidual_affine (z:Source E) : threeResidual1 z = threeSlope z*z 16+threeConst z := by
  unfold threeResidual1 threeSlope threeConst
  ring

omit [CharZero E] in
lemma threeSol5_mem (K:IntermediateField ℚ E) (z:Source E) : threeSol5 z∈K := by
  unfold threeSol5
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma threeSol6_mem (K:IntermediateField ℚ E) (z:Source E) (h1:z 1∈K) (h4:z 4∈K) (h7:z 7∈K) : threeSol6 z∈K := by
  unfold threeSol6
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma threeSol9_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h3:z 3∈K) (h4:z 4∈K) (h7:z 7∈K) : threeSol9 z∈K := by
  unfold threeSol9
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma threeSol18_mem (K:IntermediateField ℚ E) (z:Source E) (h7:z 7∈K) (h13:z 13∈K) (h15:z 15∈K) : threeSol18 z∈K := by
  unfold threeSol18
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma threeSol19_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h4:z 4∈K) (h7:z 7∈K) (h13:z 13∈K) (h14:z 14∈K) (h15:z 15∈K) (h17:z 17∈K) : threeSol19 z∈K := by
  unfold threeSol19
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma threeSlope_mem (K:IntermediateField ℚ E) (z:Source E) (h7:z 7∈K) : threeSlope z∈K := by
  unfold threeSlope
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma threeConst_mem (K:IntermediateField ℚ E) (z:Source E) (h1:z 1∈K) (h4:z 4∈K) (h7:z 7∈K) (h13:z 13∈K) (h14:z 14∈K) (h15:z 15∈K) : threeConst z∈K := by
  unfold threeConst
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

theorem chartThree_impossible (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=0) (h25:z 25=1)
    (hi:AlgebraicIndependent ℚ (fixedOut z)) : False := by
  have eqR: threeSlope z*z 16+threeConst z=0 := (threeResidual_affine z).symm.trans (threeResidual1_zero z hz h23 h24 h25)
  by_cases hn:threeSlope z=0
  · let p:Fin 15→E := ![z 0,z 1,z 2,z 3,z 4,z 8,z 10,z 11,z 12,z 13,z 14,z 15,z 16,z 17,z 20]
    let K:=IntermediateField.adjoin ℚ (range p)
    have hm0:z 0∈K := known p 0
    have hm1:z 1∈K := known p 1
    have hm2:z 2∈K := known p 2
    have hm3:z 3∈K := known p 3
    have hm4:z 4∈K := known p 4
    have hm8:z 8∈K := known p 5
    have hm10:z 10∈K := known p 6
    have hm11:z 11∈K := known p 7
    have hm12:z 12∈K := known p 8
    have hm13:z 13∈K := known p 9
    have hm14:z 14∈K := known p 10
    have hm15:z 15∈K := known p 11
    have hm16:z 16∈K := known p 12
    have hm17:z 17∈K := known p 13
    have hm20:z 20∈K := known p 14
    have he:z 7=0 := by unfold threeSlope at hn; linear_combination -hn
    have hm7:z 7∈K := by rw [he]; exact K.zero_mem
    have hm5:z 5∈K := by rw [threeSol5_eq z hz h23 h24 h25];exact threeSol5_mem K z 
    have hm6:z 6∈K := by rw [threeSol6_eq z hz h23 h24 h25];exact threeSol6_mem K z hm1 hm4 hm7
    have hm9:z 9∈K := by rw [threeSol9_eq z hz h23 h24 h25];exact threeSol9_mem K z hm0 hm1 hm3 hm4 hm7
    have hm18:z 18∈K := by rw [threeSol18_eq z hz h23 h24 h25];exact threeSol18_mem K z hm7 hm13 hm15
    have hm19:z 19∈K := by rw [threeSol19_eq z hz h23 h24 h25];exact threeSol19_mem K z hm0 hm1 hm4 hm7 hm13 hm14 hm15 hm17
    apply small_range_impossible z hi p
    intro i hiv
    fin_cases i <;> first | contradiction | assumption
  · let p:Fin 15→E := ![z 0,z 1,z 2,z 3,z 4,z 7,z 8,z 10,z 11,z 12,z 13,z 14,z 15,z 17,z 20]
    let K:=IntermediateField.adjoin ℚ (range p)
    have hm0:z 0∈K := known p 0
    have hm1:z 1∈K := known p 1
    have hm2:z 2∈K := known p 2
    have hm3:z 3∈K := known p 3
    have hm4:z 4∈K := known p 4
    have hm7:z 7∈K := known p 5
    have hm8:z 8∈K := known p 6
    have hm10:z 10∈K := known p 7
    have hm11:z 11∈K := known p 8
    have hm12:z 12∈K := known p 9
    have hm13:z 13∈K := known p 10
    have hm14:z 14∈K := known p 11
    have hm15:z 15∈K := known p 12
    have hm17:z 17∈K := known p 13
    have hm20:z 20∈K := known p 14
    have hm16:z 16∈K := affine_mem K (threeSlope_mem K z hm7) (threeConst_mem K z hm1 hm4 hm7 hm13 hm14 hm15) hn eqR
    have hm5:z 5∈K := by rw [threeSol5_eq z hz h23 h24 h25];exact threeSol5_mem K z 
    have hm6:z 6∈K := by rw [threeSol6_eq z hz h23 h24 h25];exact threeSol6_mem K z hm1 hm4 hm7
    have hm9:z 9∈K := by rw [threeSol9_eq z hz h23 h24 h25];exact threeSol9_mem K z hm0 hm1 hm3 hm4 hm7
    have hm18:z 18∈K := by rw [threeSol18_eq z hz h23 h24 h25];exact threeSol18_mem K z hm7 hm13 hm15
    have hm19:z 19∈K := by rw [threeSol19_eq z hz h23 h24 h25];exact threeSol19_mem K z hm0 hm1 hm4 hm7 hm13 hm14 hm15 hm17
    apply small_range_impossible z hi p
    intro i hiv
    fin_cases i <;> first | contradiction | assumption

#print axioms chartThree_impossible
end
end MultiplicationBudget.BReflection.QuarterRank
