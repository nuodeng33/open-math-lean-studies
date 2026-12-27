import QuarterRankMatrixDef
namespace MultiplicationBudget.BReflection.QuarterRank
open Matrix Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
-- Generated optional proof-search branches; all actual proof diagnostics remain errors.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]
lemma oneResidual3_matrix (z:Source E) : oneResidual3 z = (rankB (base10 z)*ᵥfirst5 z) 0 := by
  simp only [oneResidual3,rankB,base10,first5,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [map_div₀, Rat.cast_def]
  ring

lemma oneResidual1_matrix (z:Source E) : oneResidual1 z = (rankB (base10 z)*ᵥfirst5 z) 1 := by
  simp only [oneResidual1,rankB,base10,first5,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [map_div₀, Rat.cast_def]
  ring

lemma oneResidual0_matrix (z:Source E) : oneResidual0 z = (rankB (base10 z)*ᵥfirst5 z) 2 := by
  simp only [oneResidual0,rankB,base10,first5,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [map_div₀, Rat.cast_def]
  ring

theorem oneRankKernel (z:Source E) (hz:ZeroRows z) (hm:z 23=1) : rankB (base10 z)*ᵥfirst5 z=0 := by
  funext j
  fin_cases j
  · change (rankB (base10 z)*ᵥfirst5 z) 0=0
    rw [←oneResidual3_matrix,oneResidual3_zero z hz hm]
  · change (rankB (base10 z)*ᵥfirst5 z) 1=0
    rw [←oneResidual1_matrix,oneResidual1_zero z hz hm]
  · change (rankB (base10 z)*ᵥfirst5 z) 2=0
    rw [←oneResidual0_matrix,oneResidual0_zero z hz hm]


#print axioms oneRankKernel

end
end MultiplicationBudget.BReflection.QuarterRank
