import QuarterRankMatrix
import QuarterRankFixedField
import QuarterRankKernelFree
namespace MultiplicationBudget.BReflection.QuarterRank
open Set Matrix
noncomputable section
-- Generated recursive closure search deliberately has optional branches.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]

omit [CharZero E] in
lemma oneSol6_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h2:z 2∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h7:z 7∈K) (h24:z 24∈K) (h25:z 25∈K) : oneSol6 z∈K := by
  unfold oneSol6
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma oneSol8_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h2:z 2∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h7:z 7∈K) (h9:z 9∈K) (h24:z 24∈K) (h25:z 25∈K) : oneSol8 z∈K := by
  unfold oneSol8
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma oneSol10_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h2:z 2∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h7:z 7∈K) (h9:z 9∈K) (h24:z 24∈K) (h25:z 25∈K) : oneSol10 z∈K := by
  unfold oneSol10
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma oneSol18_mem (K:IntermediateField ℚ E) (z:Source E) (h1:z 1∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h7:z 7∈K) (h13:z 13∈K) (h14:z 14∈K) (h15:z 15∈K) (h16:z 16∈K) (h17:z 17∈K) (h24:z 24∈K) : oneSol18 z∈K := by
  unfold oneSol18
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _

omit [CharZero E] in
lemma oneSol19_mem (K:IntermediateField ℚ E) (z:Source E) (h0:z 0∈K) (h1:z 1∈K) (h2:z 2∈K) (h3:z 3∈K) (h4:z 4∈K) (h5:z 5∈K) (h7:z 7∈K) (h9:z 9∈K) (h13:z 13∈K) (h14:z 14∈K) (h15:z 15∈K) (h16:z 16∈K) (h17:z 17∈K) (h24:z 24∈K) (h25:z 25∈K) : oneSol19 z∈K := by
  unfold oneSol19
  repeat' first | assumption | exact K.zero_mem | exact K.one_mem | apply K.add_mem | apply K.sub_mem | apply K.mul_mem | apply K.div_mem | apply K.neg_mem | apply pow_mem | exact K.natCast_mem _


/-- In the actual m=1 chart, a nonzero r×r minor and the matching base
rank bound leave at most fifteen algebraically independent free parameters. -/
theorem chartOne_minor_impossible (z:Source E) (hz:ZeroRows z) (hm:z 23=1)
    (hi:AlgebraicIndependent ℚ (fixedOut z)) {r:ℕ} (hr:r≤3)
    (rows:Fin r→Fin 3) (cols:Fin r→Fin 5) (hc:Function.Injective cols)
    (hd:((rankB (base10 z)).submatrix rows cols).det≠0)
    (hb:trRank (range (base10 z))≤((7+r:ℕ):ℕ∞)) : False := by
  let p:Fin 3→E:=![z 11,z 12,z 20]
  let S:=range (base10 z)∪range p∪freeSet cols (first5 z)
  let K:=IntermediateField.adjoin ℚ S
  let M:=AlgebraicIndependent.matroid ℚ E
  have hp:(range p).encard≤(3:ℕ∞) := by
    rw [←image_univ]
    exact (encard_image_le p univ).trans (by simp [encard_univ,ENat.card_eq_coe_fintype_card])
  have hb':∀ i,base10 z i∈K := fun i=>IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨i,rfl⟩))
  have hp':∀ i,p i∈K := fun i=>IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i,rfl⟩))
  have hf:∀ j∈freeCols cols,first5 z j∈K := fun j hj=>IntermediateField.subset_adjoin _ _ (Or.inr ⟨j,hj,rfl⟩)
  have hfirst:=kernel_pivot_mem K (rankB (base10 z)) (first5 z)
      (rankB_base K (base10 z) hb') (oneRankKernel z hz hm) rows cols hc hd hf
  have hS:trRank S≤15 := by
    have H:trRank S≤trRank (range (base10 z))+(range p).encard+(freeSet cols (first5 z)).encard :=
      (M.eRk_union_le_eRk_add_encard _ _).trans (add_le_add (M.eRk_union_le_eRk_add_encard _ _) le_rfl)
    have H' := H.trans (add_le_add (add_le_add hb hp) (freeSet_card_le cols hc (first5 z)))
    have hn:7+r+3+(5-r)=15 := by omega
    exact H'.trans (by exact_mod_cast hn.le)
  have hm5:z 5∈K := hb' 0
  have hm9:z 9∈K := hb' 1
  have hm1:z 1∈K := hb' 2
  have hm0:z 0∈K := hb' 3
  have hm4:z 4∈K := hb' 4
  have hm3:z 3∈K := hb' 5
  have hm2:z 2∈K := hb' 6
  have hm7:z 7∈K := hb' 7
  have hm24:z 24∈K := hb' 8
  have hm25:z 25∈K := hb' 9
  have hm17:z 17∈K := hfirst 0
  have hm14:z 14∈K := hfirst 1
  have hm16:z 16∈K := hfirst 2
  have hm13:z 13∈K := hfirst 3
  have hm15:z 15∈K := hfirst 4
  have hm11:z 11∈K := hp' 0
  have hm12:z 12∈K := hp' 1
  have hm20:z 20∈K := hp' 2
  have hm6:z 6∈K := by rw [oneSol6_eq z hz hm];exact oneSol6_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm7 hm24 hm25
  have hm8:z 8∈K := by rw [oneSol8_eq z hz hm];exact oneSol8_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm7 hm9 hm24 hm25
  have hm10:z 10∈K := by rw [oneSol10_eq z hz hm];exact oneSol10_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm7 hm9 hm24 hm25
  have hm18:z 18∈K := by rw [oneSol18_eq z hz hm];exact oneSol18_mem K z hm1 hm3 hm4 hm5 hm7 hm13 hm14 hm15 hm16 hm17 hm24
  have hm19:z 19∈K := by rw [oneSol19_eq z hz hm];exact oneSol19_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm7 hm9 hm13 hm14 hm15 hm16 hm17 hm24 hm25

  apply fifteen_impossible z hi S hS
  intro i hiv
  fin_cases i <;> first | contradiction | assumption

#print axioms chartOne_minor_impossible
end
end MultiplicationBudget.BReflection.QuarterRank
