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
lemma map_rankB {R S:Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (f:R→ₐ[ℚ]S) (b:Fin 10→R) : (rankB b).map f = rankB (f∘b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankB,Matrix.map_apply,Function.comp_apply,map_add,map_mul,map_sub,map_neg,map_pow,AlgHom.commutes,RingHom.map_rat_algebraMap,map_ofNat]

lemma rankB_base {E:Type} [Field E] [Algebra ℚ E] (K:IntermediateField ℚ E)
    (b:Fin 10→E) (hb:∀ j,b j∈K) : ∀ i j,rankB b i j∈K := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [rankB] <;>
    repeat' first | exact hb _ | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem |
      apply K.mul_mem | apply K.neg_mem | apply pow_mem | exact K.algebraMap_mem _ | exact K.natCast_mem _



#print axioms map_rankB
#print axioms rankB_base

end
end MultiplicationBudget.BReflection.QuarterRank
